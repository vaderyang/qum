//! Independent ML-KEM-1024 reference checks.
use ml_kem::{Decapsulate as _, DecapsulationKey1024, KeyExport as _};
use qum::mlkem1024;
use sha3::{Digest, Sha3_256};

#[test]
fn rustcrypto_differential() {
    for case in 0..64u8 {
        let d: [u8; 32] = Sha3_256::digest([case, b'd']).into();
        let z: [u8; 32] = Sha3_256::digest([case, b'z']).into();
        let m: [u8; 32] = Sha3_256::digest([case, b'm']).into();
        let mut seed = [0; 64];
        seed[..32].copy_from_slice(&d);
        seed[32..].copy_from_slice(&z);
        let reference_dk = DecapsulationKey1024::from_seed(seed.into());
        let reference_ek = reference_dk.encapsulation_key();

        let (ek, dk) = mlkem1024::keygen_internal(&d, &z);
        assert_eq!(reference_ek.to_bytes().as_slice(), ek, "ek, case {case}");
        #[allow(deprecated)]
        let reference_dk_bytes = ml_kem::ExpandedKeyEncoding::to_expanded_bytes(&reference_dk);
        assert_eq!(reference_dk_bytes.as_slice(), dk, "dk, case {case}");

        let (ss, ct) = mlkem1024::encaps_internal(&ek, &m).unwrap();
        let (reference_ct, reference_ss) = reference_ek.encapsulate_deterministic(&m.into());
        assert_eq!(reference_ct.as_slice(), ct, "ct, case {case}");
        assert_eq!(reference_ss.as_slice(), ss, "ss, case {case}");
        assert_eq!(
            mlkem1024::decaps(&dk, &ct).unwrap(),
            ss,
            "decaps, case {case}"
        );
        assert_eq!(reference_dk.decapsulate(&ct.into()).as_slice(), ss);

        // Exercise both ends of the comparison, including bytes beyond the
        // shorter ML-KEM-768 ciphertext.
        for i in [0, 1087, 1088, mlkem1024::CT_LEN - 1] {
            let mut modified = ct;
            modified[i] ^= 1 << (case % 8);
            let reject = mlkem1024::decaps(&dk, &modified).unwrap();
            let reference = reference_dk.decapsulate(&modified.into());
            assert_eq!(
                reference.as_slice(),
                reject,
                "reject, case {case}, byte {i}"
            );
            assert_ne!(reject, ss);
        }
    }
}

#[cfg(feature = "rng")]
#[test]
fn system_rng_roundtrip() {
    let (ek, dk) = mlkem1024::keygen().unwrap();
    let (ss, ct) = mlkem1024::encaps(&ek).unwrap();
    assert_eq!(mlkem1024::decaps(&dk, &ct).unwrap(), ss);
}
