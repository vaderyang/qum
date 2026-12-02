#![cfg(feature = "std")]

//! Run with cargo test --locked --release --test stream_bench -- --ignored --nocapture.
use qum::{SecretKey, stream};
use std::{hint::black_box, time::Instant};

#[test]
#[ignore = "stream throughput benchmark"]
fn throughput() {
    let sk = SecretKey::from_seed(&[29; 32]);
    let data = vec![0x59; 16 * 1024 * 1024];
    let mut ciphertext = Vec::new();
    stream::encrypt(sk.public_key(), data.as_slice(), &mut ciphertext).unwrap();
    let mut out = Vec::with_capacity(ciphertext.len());
    for decrypt in [false, true] {
        let mut samples = [0.0; 9];
        for sample in &mut samples {
            out.clear();
            let start = Instant::now();
            if decrypt {
                stream::decrypt(&sk, ciphertext.as_slice(), &mut out).unwrap();
            } else {
                stream::encrypt(sk.public_key(), data.as_slice(), &mut out).unwrap();
            }
            black_box(&out);
            *sample = 16.0 / start.elapsed().as_secs_f64();
        }
        samples.sort_by(f64::total_cmp);
        println!(
            "{} {:.1} MiB/s",
            if decrypt { "decrypt" } else { "encrypt" },
            samples[4]
        );
    }
}
