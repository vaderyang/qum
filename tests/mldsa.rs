//! ACVP cases from usnistgov/ACVP-Server at a7f283cdc87d2d6dd93c1bac59e5622c5f9f8324.
//! Each record carries its operation, parameter set and original tcId.

use fips204::traits::{KeyGen, SerDes, Signer, Verifier};
use qum::mldsa::{self, Error, ParameterSet};

const VECTORS: &str = include_str!("data/acvp_mldsa.txt");

fn unhex(s: &str) -> Vec<u8> {
    if s == "-" {
        return Vec::new();
    }
    assert_eq!(s.len() % 2, 0);
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

fn params(s: &str) -> ParameterSet {
    match s {
        "44" => ParameterSet::MlDsa44,
        "65" => ParameterSet::MlDsa65,
        "87" => ParameterSet::MlDsa87,
        _ => panic!("unknown parameter set {s}"),
    }
}

fn formatted(context: &[u8], message: &[u8]) -> Vec<u8> {
    let mut out = vec![0, u8::try_from(context.len()).unwrap()];
    out.extend_from_slice(context);
    out.extend_from_slice(message);
    out
}

fn assert_bytes(actual: &[u8], expected: &[u8], field: &str) {
    assert_eq!(actual.len(), expected.len(), "{field} length");
    if let Some(i) = actual.iter().zip(expected).position(|(a, b)| a != b) {
        panic!("{field}[{i}]: {:02x} != {:02x}", actual[i], expected[i]);
    }
}

#[test]
fn acvp() {
    let mut counts = [0; 5];
    for line in VECTORS.lines() {
        let f: Vec<_> = line.split(' ').collect();
        let p = params(f[1]);
        let id = format!("{} {} tcId={}", f[0], f[1], f[2]);
        match f.as_slice() {
            ["keygen", _, _, xi, pk, sk] => {
                let mut actual_pk = vec![0; p.public_key_len()];
                let mut actual_sk = vec![0; p.secret_key_len()];
                let xi = unhex(xi).try_into().unwrap();
                mldsa::keygen_internal(p, &xi, &mut actual_pk, &mut actual_sk).unwrap();
                assert_bytes(&actual_pk, &unhex(pk), &id);
                assert_bytes(&actual_sk, &unhex(sk), &id);
                counts[0] += 1;
            }
            ["sign-internal", _, _, rnd, sk, message, pk, sig] => {
                let mut actual = vec![0; p.signature_len()];
                let rnd = unhex(rnd).try_into().unwrap();
                let message = unhex(message);
                mldsa::sign_internal(p, &unhex(sk), &message, &rnd, &mut actual).unwrap();
                assert_bytes(&actual, &unhex(sig), &id);
                assert!(
                    mldsa::verify_internal(p, &unhex(pk), &message, &actual),
                    "{id}"
                );
                counts[1] += 1;
            }
            ["sign-pure", _, _, rnd, sk, context, message, pk, sig] => {
                let mut actual = vec![0; p.signature_len()];
                let rnd: [u8; 32] = unhex(rnd).try_into().unwrap();
                let (sk, context, message) = (unhex(sk), unhex(context), unhex(message));
                if rnd == [0; 32] {
                    mldsa::sign_deterministic(p, &sk, &message, &context, &mut actual).unwrap();
                } else {
                    let prime = formatted(&context, &message);
                    mldsa::sign_internal(p, &sk, &prime, &rnd, &mut actual).unwrap();
                }
                assert_bytes(&actual, &unhex(sig), &id);
                assert!(
                    mldsa::verify(p, &unhex(pk), &message, &context, &actual),
                    "{id}"
                );
                counts[2] += 1;
            }
            ["verify-internal", _, _, valid, pk, message, sig] => {
                let ok = mldsa::verify_internal(p, &unhex(pk), &unhex(message), &unhex(sig));
                assert_eq!(ok, *valid == "1", "{id}");
                counts[3] += 1;
            }
            ["verify-pure", _, _, valid, pk, context, message, sig] => {
                let ok =
                    mldsa::verify(p, &unhex(pk), &unhex(message), &unhex(context), &unhex(sig));
                assert_eq!(ok, *valid == "1", "{id}");
                counts[4] += 1;
            }
            _ => panic!("unrecognized vector {id}"),
        }
    }
    assert_eq!(counts, [6, 6, 6, 15, 6]);
}

#[test]
fn differential_fips204() {
    macro_rules! compare {
        ($set:ident, $reference:ident) => {{
            let p = ParameterSet::$set;
            let mut pk = vec![0; p.public_key_len()];
            let mut sk = vec![0; p.secret_key_len()];
            let mut sig = vec![0; p.signature_len()];
            // Boundary lengths include exact and adjacent SHAKE256 blocks
            // after absorbing the 66-byte prefix and context.
            for (message_len, context_len) in
                [(0, 0), (69, 0), (70, 0), (71, 0), (272, 255), (8192, 17)]
            {
                let (mut seed, mut rnd) = ([0; 32], [0; 32]);
                getrandom::fill(&mut seed).unwrap();
                getrandom::fill(&mut rnd).unwrap();
                let mut message = vec![0; message_len];
                let mut context = vec![0; context_len];
                getrandom::fill(&mut message).unwrap();
                getrandom::fill(&mut context).unwrap();
                let (reference_pk, reference_sk) = fips204::$reference::KG::keygen_from_seed(&seed);
                mldsa::keygen_internal(p, &seed, &mut pk, &mut sk).unwrap();
                assert_bytes(&pk, &reference_pk.clone().into_bytes(), "public key");
                assert_bytes(&sk, &reference_sk.clone().into_bytes(), "secret key");
                let prime = formatted(&context, &message);
                for randomness in [[0; 32], rnd] {
                    let expected = reference_sk
                        .try_sign_with_seed(&randomness, &message, &context)
                        .unwrap();
                    mldsa::sign_internal(p, &sk, &prime, &randomness, &mut sig).unwrap();
                    assert_bytes(&sig, &expected, "signature");
                    assert!(mldsa::verify(p, &pk, &message, &context, &expected));
                    let sig_arr = sig.as_slice().try_into().unwrap();
                    assert!(reference_pk.verify(&message, sig_arr, &context));
                }
            }
        }};
    }
    compare!(MlDsa44, ml_dsa_44);
    compare!(MlDsa65, ml_dsa_65);
    compare!(MlDsa87, ml_dsa_87);
}

#[test]
fn reject_lengths_and_noncanonical_signatures() {
    let p = ParameterSet::MlDsa65;
    let mut pk = vec![0; p.public_key_len()];
    let mut sk = vec![0; p.secret_key_len()];
    let mut sig = vec![0; p.signature_len()];
    let mut oversized = vec![0xa5; p.secret_key_len() + 1];
    assert_eq!(
        mldsa::keygen_internal(p, &[10; 32], &mut pk, &mut oversized),
        Err(Error::InvalidLength)
    );
    assert!(oversized.iter().all(|&b| b == 0xa5));
    assert!(pk.iter().all(|&b| b == 0));
    mldsa::keygen_internal(p, &[10; 32], &mut pk, &mut sk).unwrap();
    assert_eq!(
        mldsa::sign_deterministic(p, &sk[..sk.len() - 1], b"message", b"context", &mut sig),
        Err(Error::InvalidLength)
    );
    assert_eq!(
        mldsa::sign_deterministic(p, &sk, b"message", &[0; 256], &mut sig),
        Err(Error::ContextTooLong)
    );
    assert!(sig.iter().all(|&b| b == 0));
    mldsa::sign_deterministic(p, &sk, b"message", b"context", &mut sig).unwrap();

    let verifies = |sig: &[u8]| mldsa::verify(p, &pk, b"message", b"context", sig);
    assert!(verifies(&sig));
    assert!(!verifies(&sig[..sig.len() - 1]));
    assert!(!mldsa::verify(
        p,
        &pk[..pk.len() - 1],
        b"message",
        b"context",
        &sig
    ));
    assert!(!mldsa::verify(p, &pk, b"message", &[0; 256], &sig));
    assert!(!mldsa::verify(p, &pk, b"message", b"another context", &sig));
    let mut invalid = sig.clone();
    invalid.push(0);
    assert!(!verifies(&invalid));

    const C_LEN: usize = 48;
    const HINT: usize = C_LEN + 5 * 640;
    const OMEGA: usize = 55;
    invalid.clone_from(&sig);
    invalid[C_LEN..C_LEN + 2].fill(0);
    invalid[C_LEN + 2] &= 0xf0; // z[0][0] = gamma1, outside the strict bound.
    assert!(!verifies(&invalid));

    invalid.clone_from(&sig);
    invalid[HINT + OMEGA] = (OMEGA + 1) as u8;
    assert!(!verifies(&invalid));

    let mut start = 0;
    for &end in &sig[HINT + OMEGA..] {
        let end = end as usize;
        if end >= start + 2 {
            invalid.clone_from(&sig);
            invalid[HINT + start] = invalid[HINT + start + 1];
            assert!(!verifies(&invalid)); // repeated index within one row
            break;
        }
        start = end;
    }

    assert_eq!(sig[HINT + OMEGA - 1], 0);
    invalid.clone_from(&sig);
    invalid[HINT + OMEGA - 1] = 1;
    assert!(!verifies(&invalid));
}

#[cfg(feature = "rng")]
#[test]
fn randomized_api_roundtrip() {
    let p = ParameterSet::MlDsa87;
    let mut pk = vec![0; p.public_key_len()];
    let mut sk = vec![0; p.secret_key_len()];
    let mut sig = vec![0; p.signature_len()];
    mldsa::keygen(p, &mut pk, &mut sk).unwrap();
    mldsa::sign(p, &sk, b"message", b"context", &mut sig).unwrap();
    assert!(mldsa::verify(p, &pk, b"message", b"context", &sig));
}
