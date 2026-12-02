use std::hint::black_box;
use std::time::{Duration, Instant};

use qum::mldsa::{self, ParameterSet};

fn median(mut f: impl FnMut()) -> Duration {
    let mut samples = [Duration::ZERO; 9];
    for sample in &mut samples {
        let start = Instant::now();
        for _ in 0..100 {
            f();
        }
        *sample = start.elapsed() / 100;
    }
    samples.sort_unstable();
    samples[4]
}

#[test]
#[ignore = "run in release mode with --ignored --nocapture"]
fn mldsa_bench() {
    use ParameterSet::{MlDsa44, MlDsa65, MlDsa87};
    for set in [MlDsa44, MlDsa65, MlDsa87] {
        let mut pk = vec![0; set.public_key_len()];
        let mut sk = vec![0; set.secret_key_len()];
        let mut sig = vec![0; set.signature_len()];
        let message = [0x34u8; 1024];
        let context = b"qum benchmark";
        let seed = [0x12; 32];
        let keygen = median(|| {
            mldsa::keygen_internal(set, black_box(&seed), &mut pk, &mut sk).unwrap();
            black_box((&pk, &sk));
        });

        // Cycle through fixed messages to measure more than one rejection count.
        let mut message = message;
        let sign = median(|| {
            message[0] = message[0].wrapping_add(1);
            mldsa::sign_deterministic(set, black_box(&sk), &message, context, &mut sig).unwrap();
            black_box(&sig);
        });
        let verify = median(|| {
            assert!(mldsa::verify(set, black_box(&pk), &message, context, &sig));
        });
        eprintln!(
            "{set:?} keygen/ sign/ verify (µs): {:.1} / {:.1} / {:.1}",
            keygen.as_secs_f64() * 1e6,
            sign.as_secs_f64() * 1e6,
            verify.as_secs_f64() * 1e6,
        );
    }
}
