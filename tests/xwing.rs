//! Test vectors from draft-connolly-cfrg-xwing-kem-11, Appendix C.

use qum::hybrid::{self, CIPHERTEXT_LEN, SecretKey};

const VECTORS: &str = include_str!("data/xwing_draft11.txt");

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

#[test]
fn xwing_draft_vectors() {
    let mut n = 0;
    for line in VECTORS.lines() {
        let f: Vec<Vec<u8>> = line.split(' ').map(unhex).collect();
        let (seed, pk, eseed, ct, ss) = (&f[0], &f[1], &f[2], &f[3], &f[4]);

        let sk = SecretKey::from_bytes(seed).unwrap();
        assert_eq!(sk.public_key().encode().as_slice(), pk, "pk");
        #[cfg(feature = "alloc")]
        assert_eq!(&sk.public_key().to_bytes(), pk, "pk");
        let (got_ss, got_ct) =
            hybrid::encapsulate_derand(sk.public_key(), eseed[..].try_into().unwrap()).unwrap();
        assert_eq!(&got_ct[..], &ct[..], "ct");
        assert_eq!(&got_ss[..], &ss[..], "ss");
        let ct: [u8; CIPHERTEXT_LEN] = ct[..].try_into().unwrap();
        assert_eq!(
            &hybrid::decapsulate(&sk, &ct).unwrap()[..],
            &ss[..],
            "decaps"
        );
        n += 1;
    }
    assert_eq!(n, 3);
}
