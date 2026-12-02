//! Link the standalone ML-KEM-1024 API into a release ELF for BINSEC.
//! The CLI links the ML-KEM-768 instantiation via X-Wing.
use qum::mlkem1024;
use std::hint::black_box;

fn main() {
    let (ek, dk) = mlkem1024::keygen_internal(black_box(&[1; 32]), black_box(&[2; 32]));
    let (ss, ct) = mlkem1024::encaps_internal(black_box(&ek), black_box(&[3; 32])).unwrap();
    assert_eq!(
        mlkem1024::decaps(black_box(&dk), black_box(&ct)).unwrap(),
        ss
    );
}
