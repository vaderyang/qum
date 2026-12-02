//! Known-answer tests for ML-KEM-768, cross-checked against the independent
//! `kyber-py` reference implementation. Inputs: d = SHA3-256("d<seed>"),
//! z = SHA3-256("z<seed>"), m = SHA3-256("m<seed>"). Large outputs are compared
//! by their SHA3-256 hash.

use qum::mlkem;
use sha3::{Digest, Sha3_256};

struct Kat {
    seed: &'static [u8],
    ek: &'static str,
    dk: &'static str,
    ct: &'static str,
    ss: &'static str,
    rej: &'static str,
}

const KATS: &str = include_str!("data/mlkem_kat.txt");

fn h(prefix: &[u8], seed: &[u8]) -> [u8; 32] {
    Sha3_256::new()
        .chain_update(prefix)
        .chain_update(seed)
        .finalize()
        .into()
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

#[test]
fn matches_reference_implementation() {
    assert_eq!(KATS.lines().count(), 3);
    for line in KATS.lines() {
        let [seed, ek, dk, ct, ss, rej]: [&str; 6] =
            line.split(' ').collect::<Vec<_>>().try_into().unwrap();
        let kat = Kat {
            seed: seed.as_bytes(),
            ek,
            dk,
            ct,
            ss,
            rej,
        };
        let (ek, dk) = mlkem::keygen_internal(&h(b"d", kat.seed), &h(b"z", kat.seed));
        assert_eq!(
            hex(&Sha3_256::digest(ek)),
            kat.ek,
            "ek, seed {:?}",
            kat.seed
        );
        assert_eq!(
            hex(&Sha3_256::digest(dk)),
            kat.dk,
            "dk, seed {:?}",
            kat.seed
        );

        let (ss, ct) = mlkem::encaps_internal(&ek, &h(b"m", kat.seed)).unwrap();
        assert_eq!(
            hex(&Sha3_256::digest(ct)),
            kat.ct,
            "ct, seed {:?}",
            kat.seed
        );
        assert_eq!(hex(&ss), kat.ss, "ss, seed {:?}", kat.seed);
        assert_eq!(mlkem::decaps(&dk, &ct).unwrap(), ss);

        // Implicit rejection: a flipped bit gives a specific pseudorandom key.
        let mut bad = ct;
        bad[0] ^= 1;
        assert_eq!(
            hex(&mlkem::decaps(&dk, &bad).unwrap()),
            kat.rej,
            "rej, seed {:?}",
            kat.seed
        );
    }
}

#[test]
fn sizes() {
    assert_eq!(
        (mlkem::EK_LEN, mlkem::DK_LEN, mlkem::CT_LEN),
        (1184, 2400, 1088)
    );
}

#[cfg(feature = "rng")]
#[test]
fn random_roundtrips() {
    for _ in 0..50 {
        let (ek, dk) = mlkem::keygen().unwrap();
        let (ss, ct) = mlkem::encaps(&ek).unwrap();
        assert_eq!(mlkem::decaps(&dk, &ct).unwrap(), ss);
    }
}
