use super::*;
use sha3::digest::{ExtendableOutput, Update, XofReader};
use sha3::{Digest, Sha3_256, Sha3_512};
use shake::{Shake128, Shake256};
use std::{hint::black_box, println, time::Instant, vec};

fn reference<X: Default + Update + ExtendableOutput>(input: &[u8], out: &mut [u8]) {
    let mut xof = X::default();
    xof.update(input);
    xof.finalize_xof().read(out);
}

#[test]
fn differential_hashes() {
    let mut input = [0; 4096];
    getrandom::fill(&mut input).unwrap();
    let mut lengths = vec![0, 1, 7, 8, 9, 4096];
    for rate in [72, 136, 168] {
        for blocks in [1, 2, 5] {
            let n = rate * blocks;
            lengths.extend([n - 1, n, n + 1]);
        }
    }
    for pair in input[..64].chunks_exact(2) {
        lengths.push(usize::from(u16::from_le_bytes([pair[0], pair[1]])) % input.len());
    }
    for n in lengths {
        let msg = &input[..n];
        assert_eq!(h(msg)[..], Sha3_256::digest(msg)[..], "SHA3-256 len {n}");
        assert_eq!(
            sha3_512(msg)[..],
            Sha3_512::digest(msg)[..],
            "SHA3-512 len {n}"
        );
        for (rate, outputs) in [
            (136, [0, 1, 135, 136, 137, 4097]),
            (168, [0, 1, 167, 168, 169, 4097]),
        ] {
            for len in outputs {
                let mut expected = vec![0; len];
                let mut actual = vec![0xaa; len];
                if rate == 136 {
                    reference::<Shake256>(msg, &mut expected);
                    shake256(msg, &mut actual);
                } else {
                    reference::<Shake128>(msg, &mut expected);
                    let mut state = [0; 25];
                    shake128_init(&mut state, msg);
                    for (index, block) in actual.chunks_mut(rate).enumerate() {
                        if index != 0 {
                            keccak_f1600(&mut state);
                        }
                        squeeze_block(&state, block);
                    }
                    wipe_lanes(&mut state);
                }
                assert_eq!(actual, expected, "rate {rate}, input {n}, output {len}");
            }
        }
    }
}

#[test]
#[ignore = "release microbenchmark"]
fn hash_timings() {
    fn ns<T>(mut f: impl FnMut() -> T) -> u128 {
        let mut samples = [0; 9];
        for sample in &mut samples {
            let start = Instant::now();
            for _ in 0..2000 {
                black_box(f());
            }
            *sample = start.elapsed().as_nanos() / 2000;
        }
        samples.sort_unstable();
        samples[4]
    }
    for n in [32, 1184] {
        let input = vec![42; n];
        let ours = ns(|| h(black_box(&input)));
        let reference = ns(|| Sha3_256::digest(black_box(&input)));
        println!("SHA3-256({n}) {ours} / {reference} ns/op (qum / RustCrypto)");
    }
    let input = [42; 34];
    let mut out = [0; 504];
    let ours = ns(|| {
        sponge(black_box(&input), 168, 0x1f, black_box(&mut out));
    });
    let reference = ns(|| reference::<Shake128>(black_box(&input), black_box(&mut out)));
    println!("SHAKE128(34 → 504) {ours} / {reference} ns/op (qum / RustCrypto)");
}

#[test]
fn nist_hmac_samples() {
    fn decode(s: &str) -> std::vec::Vec<u8> {
        (0..s.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
            .collect()
    }
    let rows = include_str!("../../tests/data/hmac-sha3-512.txt");
    assert_eq!(rows.lines().count(), 4);
    for row in rows.lines() {
        let fields: std::vec::Vec<_> = row.split_whitespace().collect();
        let expected = decode(fields[3]);
        let tag = hmac_sha3_512(&decode(fields[1]), &decode(fields[2]));
        assert_eq!(tag[..expected.len()], expected, "NIST sample {}", fields[0]);
    }
}

#[test]
fn sha3_512_fragment_boundaries() {
    let input: std::vec::Vec<u8> = (0..723).map(|i| (i * 31) as u8).collect();
    for n in [0, 1, 71, 72, 73, 143, 144, 145, input.len()] {
        for width in [1, 7, 71, 72, 73, 144, 257] {
            let mut hash = Sha3State::new();
            for part in input[..n].chunks(width) {
                hash.update(&[]);
                hash.update(part);
            }
            assert_eq!(hash.finish()[..], Sha3_512::digest(&input[..n])[..]);
        }
    }
}
