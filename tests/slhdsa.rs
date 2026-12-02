use qum::slhdsa::{self, Error, ParameterSet, ParameterSet::*};
use slh_dsa::signature::Keypair;

const SETS: [ParameterSet; 6] = [
    Shake128s, Shake128f, Shake192s, Shake192f, Shake256s, Shake256f,
];
const VECTORS: &str = include_str!("data/acvp_slhdsa.txt");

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
        "128s" => Shake128s,
        "128f" => Shake128f,
        "192s" => Shake192s,
        "192f" => Shake192f,
        "256s" => Shake256s,
        "256f" => Shake256f,
        _ => panic!("unknown SLH-DSA parameter set {s}"),
    }
}

fn assert_bytes(actual: &[u8], expected: &[u8], case: &str) {
    assert_eq!(actual.len(), expected.len(), "{case}: length");
    if let Some(i) = actual.iter().zip(expected).position(|(a, b)| a != b) {
        panic!("{case}: byte {i}: {:02x} != {:02x}", actual[i], expected[i]);
    }
}

#[test]
fn acvp_fips205() {
    let mut counts = [0; 5];
    for line in VECTORS.lines() {
        let fields: Vec<_> = line.split(' ').collect();
        let p = params(fields[1]);
        let case = format!("{} {:?}, tcId={}", fields[0], p, fields[2]);
        match fields.as_slice() {
            ["keygen", _, _, seed, pk, sk] => {
                let mut actual_pk = vec![0; p.public_key_len()];
                let mut actual_sk = vec![0; p.secret_key_len()];
                slhdsa::keygen_from_seed(p, &unhex(seed), &mut actual_pk, &mut actual_sk).unwrap();
                assert_bytes(&actual_pk, &unhex(pk), &case);
                assert_bytes(&actual_sk, &unhex(sk), &case);
                counts[0] += 1;
            }
            ["sign-internal", _, _, rand, sk, pk, message, sig] => {
                let mut actual = vec![0; p.signature_len()];
                let randomness = unhex(rand);
                let rand = (*rand != "-").then_some(randomness.as_slice());
                let message = unhex(message);
                slhdsa::slh_sign_internal(p, &unhex(sk), &message, rand, &mut actual).unwrap();
                assert_bytes(&actual, &unhex(sig), &case);
                assert!(
                    slhdsa::slh_verify_internal(p, &unhex(pk), &message, &actual),
                    "{case}"
                );
                counts[1] += 1;
            }
            ["sign-pure", _, _, rand, sk, pk, context, message, sig] => {
                let mut actual = vec![0; p.signature_len()];
                let (sk, message, context) = (unhex(sk), unhex(message), unhex(context));
                if *rand == "-" {
                    slhdsa::sign_deterministic(p, &sk, &message, &context, &mut actual).unwrap();
                } else {
                    slhdsa::sign_with_randomness(
                        p,
                        &sk,
                        &message,
                        &context,
                        &unhex(rand),
                        &mut actual,
                    )
                    .unwrap();
                }
                assert_bytes(&actual, &unhex(sig), &case);
                assert!(
                    slhdsa::verify(p, &unhex(pk), &message, &context, &actual),
                    "{case}"
                );
                counts[2] += 1;
            }
            ["verify-internal", _, _, verdict, pk, message, sig] => {
                let ok = slhdsa::slh_verify_internal(p, &unhex(pk), &unhex(message), &unhex(sig));
                assert_eq!(ok, *verdict == "1", "{case}");
                counts[3] += 1;
            }
            ["verify-pure", _, _, verdict, pk, context, message, sig] => {
                let ok =
                    slhdsa::verify(p, &unhex(pk), &unhex(message), &unhex(context), &unhex(sig));
                assert_eq!(ok, *verdict == "1", "{case}");
                counts[4] += 1;
            }
            _ => panic!("unknown vector record: {case}"),
        }
    }
    assert_eq!(counts, [6, 3, 3, 2, 4]);
}

#[test]
fn differential_rustcrypto() {
    macro_rules! compare {
        ($set:ident, $context_len:expr, $hedged:expr) => {{
            let p = $set;
            let n = p.randomness_len();
            let mut seed = vec![0; p.seed_len()];
            let mut rand = vec![0; n];
            let mut message = [0; 277];
            let mut context = [0; $context_len];
            for bytes in [&mut seed[..], &mut rand, &mut message, &mut context] {
                getrandom::fill(bytes).unwrap();
            }
            let ref_sk = slh_dsa::SigningKey::<slh_dsa::$set>::slh_keygen_internal(
                &seed[..n],
                &seed[n..2 * n],
                &seed[2 * n..],
            );
            let ref_pk = ref_sk.verifying_key();
            let mut pk = vec![0; p.public_key_len()];
            let mut sk = vec![0; p.secret_key_len()];
            let mut sig = vec![0; p.signature_len()];
            slhdsa::keygen_from_seed(p, &seed, &mut pk, &mut sk).unwrap();
            assert_bytes(&pk, &ref_pk.to_bytes(), "public key");
            assert_bytes(&sk, &ref_sk.to_bytes(), "private key");
            let ref_sig = ref_sk
                .try_sign_with_context(&message, &context, $hedged.then_some(&rand[..]))
                .unwrap();
            if $hedged {
                slhdsa::sign_with_randomness(p, &sk, &message, &context, &rand, &mut sig).unwrap();
            } else {
                slhdsa::sign_deterministic(p, &sk, &message, &context, &mut sig).unwrap();
            }
            let ref_bytes = ref_sig.to_bytes();
            assert_bytes(&sig, &ref_bytes, "signature");
            assert!(slhdsa::verify(p, &pk, &message, &context, &ref_bytes));
            let qum_sig = slh_dsa::Signature::<slh_dsa::$set>::try_from(&sig[..]).unwrap();
            ref_pk
                .try_verify_with_context(&message, &context, &qum_sig)
                .unwrap();
        }};
    }
    compare!(Shake128s, 0, false);
    compare!(Shake128f, 255, true);
    compare!(Shake192s, 0, true);
    compare!(Shake192f, 19, false);
    compare!(Shake256s, 37, false);
    compare!(Shake256f, 255, true);
}

#[test]
fn buffer_lengths_and_context() {
    for (p, (n, sig)) in SETS.into_iter().zip([
        (16, 7856),
        (16, 17088),
        (24, 16224),
        (24, 35664),
        (32, 29792),
        (32, 49856),
    ]) {
        assert_eq!(p.randomness_len(), n);
        assert_eq!(p.seed_len(), 3 * n);
        assert_eq!(p.public_key_len(), 2 * n);
        assert_eq!(p.secret_key_len(), 4 * n);
        assert_eq!(p.signature_len(), sig);
    }
    let p = Shake128f;
    let mut pk = [0xa5; 32];
    let mut sk = [0xa5; 64];
    let mut sig = [0xa5; 17088];
    assert_eq!(
        slhdsa::keygen_from_seed(p, &[1; 49], &mut pk, &mut sk),
        Err(Error::InvalidLength)
    );
    assert_eq!(
        slhdsa::keygen_from_seed(p, &[1; 48], &mut pk, &mut sk[..63]),
        Err(Error::InvalidLength)
    );
    assert_eq!(pk, [0xa5; 32]);
    assert_eq!(sk, [0xa5; 64]);
    slhdsa::keygen_from_seed(p, &[1; 48], &mut pk, &mut sk).unwrap();
    assert_eq!(
        slhdsa::sign_deterministic(p, &sk, b"", &[0; 256], &mut sig),
        Err(Error::ContextTooLong)
    );
    assert_eq!(
        slhdsa::sign_deterministic(p, &sk[..63], b"", b"", &mut sig),
        Err(Error::InvalidLength)
    );
    assert_eq!(
        slhdsa::sign_deterministic(p, &sk, b"", b"", &mut sig[..17087]),
        Err(Error::InvalidLength)
    );
    assert_eq!(
        slhdsa::sign_with_randomness(p, &sk, b"", b"", &[0; 15], &mut sig),
        Err(Error::InvalidLength)
    );
    assert_eq!(sig, [0xa5; 17088]);
    slhdsa::sign_deterministic(p, &sk, b"", b"", &mut sig).unwrap();
    assert!(slhdsa::verify(p, &pk, b"", b"", &sig));
    assert!(!slhdsa::slh_verify_internal(p, &pk, b"", &sig));
    assert!(!slhdsa::verify(p, &pk, b"", b"different", &sig));
    assert!(!slhdsa::verify(p, &pk, b"", &[0; 256], &sig));
    assert!(!slhdsa::verify(p, &pk[..31], b"", b"", &sig));
    assert!(!slhdsa::verify(p, &pk, b"", b"", &sig[..17087]));
}

#[cfg(feature = "rng")]
#[test]
fn system_randomness() {
    let p = Shake128f;
    let mut pk = [0; 32];
    let mut sk = [0; 64];
    let mut a = [0; 17088];
    let mut b = [0; 17088];
    slhdsa::keygen(p, &mut pk, &mut sk).unwrap();
    slhdsa::sign(p, &sk, b"message", b"context", &mut a).unwrap();
    slhdsa::sign(p, &sk, b"message", b"context", &mut b).unwrap();
    assert_ne!(&a[..16], &b[..16]);
    assert!(slhdsa::verify(p, &pk, b"message", b"context", &a));
    assert!(slhdsa::verify(p, &pk, b"message", b"context", &b));
}

#[test]
#[ignore = "release benchmark"]
fn bench_slhdsa() {
    use std::{hint::black_box, time::Instant};

    fn median_ms(mut operation: impl FnMut(), repeat: u32) -> f64 {
        let mut trials = [0.0; 5];
        for trial in &mut trials {
            let start = Instant::now();
            for _ in 0..repeat {
                operation();
            }
            *trial = start.elapsed().as_secs_f64() * 1000.0 / f64::from(repeat);
        }
        trials.sort_by(f64::total_cmp);
        trials[2]
    }

    for p in SETS {
        let mut pk = vec![0; p.public_key_len()];
        let mut sk = vec![0; p.secret_key_len()];
        let mut sig = vec![0; p.signature_len()];
        let seed = vec![37; p.seed_len()];
        let msg = [0xcc; 1024];
        let ctx = b"benchmark";
        let keygen = median_ms(
            || {
                slhdsa::keygen_from_seed(p, black_box(&seed), &mut pk, &mut sk).unwrap();
                black_box((&pk, &sk));
            },
            1,
        );
        let sign = median_ms(
            || {
                slhdsa::sign_deterministic(p, black_box(&sk), black_box(&msg), ctx, &mut sig)
                    .unwrap();
                black_box(&sig);
            },
            1,
        );
        let verify = median_ms(
            || {
                assert!(slhdsa::verify(
                    p,
                    black_box(&pk),
                    black_box(&msg),
                    ctx,
                    black_box(&sig)
                ));
            },
            10,
        );
        println!("{p:?}: keygen {keygen:.3} ms, sign {sign:.3} ms, verify {verify:.3} ms");
    }
}
