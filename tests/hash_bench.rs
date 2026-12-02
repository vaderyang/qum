//! Run with cargo test --release --test hash_bench -- --ignored --nocapture.
use qum::{SecretKey, hybrid, mlkem, mlkem1024};
use std::{hint::black_box, time::Instant};

fn measure<T>(name: &str, mut f: impl FnMut() -> T) {
    let mut samples = [0; 9];
    for sample in &mut samples {
        let start = Instant::now();
        for _ in 0..500 {
            black_box(f());
        }
        *sample = start.elapsed().as_nanos() / 500;
    }
    samples.sort_unstable();
    println!("{name} {} ns/op", samples[4]);
}

#[test]
#[ignore = "release microbenchmark"]
fn kem_timings() {
    let d = [21; 32];
    let z = [47; 32];
    let eseed = [52; 64];
    let (ek, dk) = mlkem::keygen_internal(&d, &z);
    let (_, ct) = mlkem::encaps_internal(&ek, &z).unwrap();
    let sk = SecretKey::from_seed(&d);
    let pk = sk.public_key();
    let (_, xc) = hybrid::encapsulate_derand(pk, &eseed).unwrap();
    measure("ML-KEM KeyGen", || {
        mlkem::keygen_internal(black_box(&d), &z)
    });
    measure("ML-KEM Encaps", || {
        mlkem::encaps_internal(black_box(&ek), &z).unwrap()
    });
    measure("ML-KEM Decaps", || {
        mlkem::decaps(black_box(&dk), &ct).unwrap()
    });
    measure("X-Wing expand", || SecretKey::from_seed(black_box(&d)));
    measure("X-Wing Encaps", || {
        hybrid::encapsulate_derand(black_box(pk), &eseed).unwrap()
    });
    measure("X-Wing Decaps", || {
        hybrid::decapsulate(black_box(&sk), &xc).unwrap()
    });

    let (ek, dk) = mlkem1024::keygen_internal(&d, &z);
    let (_, ct) = mlkem1024::encaps_internal(&ek, &z).unwrap();
    measure("ML-KEM-1024 KeyGen", || {
        mlkem1024::keygen_internal(black_box(&d), &z)
    });
    measure("ML-KEM-1024 Encaps", || {
        mlkem1024::encaps_internal(black_box(&ek), &z).unwrap()
    });
    measure("ML-KEM-1024 Decaps", || {
        mlkem1024::decaps(black_box(&dk), &ct).unwrap()
    });
}
