//! Link ML-DSA signing and the key generator's Power2Round into a release ELF.
use qum::mldsa::{self, ParameterSet};
use std::hint::black_box;

fn main() {
    for set in [
        ParameterSet::MlDsa44,
        ParameterSet::MlDsa65,
        ParameterSet::MlDsa87,
    ] {
        let mut pk = vec![0; set.public_key_len()];
        let mut sk = vec![0; set.secret_key_len()];
        let mut sig = vec![0; set.signature_len()];
        mldsa::keygen_internal(set, black_box(&[1; 32]), &mut pk, &mut sk).unwrap();
        mldsa::sign_internal(
            set,
            black_box(&sk),
            b"\0\0BINSEC",
            black_box(&[2; 32]),
            &mut sig,
        )
        .unwrap();
        black_box(&sig);
    }
}
