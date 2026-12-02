use super::*;
use alloc::vec;
use argon2::{Algorithm, Argon2, AssociatedData, ParamsBuilder, Version};
use std::{hint::black_box, println, time::Instant};

fn hex(s: &str) -> Vec<u8> {
    if s == "-" {
        return Vec::new();
    }
    assert_eq!(s.len() % 2, 0);
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

#[test]
fn vectors() {
    for row in include_str!("../../tests/data/argon2id.txt").lines() {
        let fields: Vec<_> = row.split_whitespace().collect();
        let [name, t, m, p, len, password, salt, secret, ad, tag] = fields[..] else {
            panic!("invalid Argon2id vector: {row}");
        };
        let out = argon2id(
            &hex(password),
            &hex(salt),
            &hex(secret),
            &hex(ad),
            t.parse().unwrap(),
            m.parse().unwrap(),
            p.parse().unwrap(),
            len.parse().unwrap(),
        )
        .unwrap();
        assert_eq!(out, hex(tag), "{name}");
    }
}

#[test]
fn rfc_prehash() {
    let mut h0 = [0; 64];
    let settings = algorithm::Settings {
        passes: 3,
        m_cost: 32,
        lanes: 4,
        segment_len: 2,
    };
    algorithm::initial_hash(
        &[1; 32], &[2; 16], &[3; 8], &[4; 12], &settings, 32, &mut h0,
    );
    assert_eq!(
        h0.as_slice(),
        hex(concat!(
            "2889de487eb42ae500c0007ed9252f1069eadec40d5765b485de6dc2437a67b8",
            "546a2f0acc1a0882db8fcf74714b472e94df421a5da1112ffa11434370a1e997",
        ))
    );
}

#[test]
fn parameters() {
    for (t, m, p, out_len) in [
        (0, 8, 1, 4),
        (1, 8, 0, 4),
        (1, 7, 1, 4),
        (1, 63, 8, 4),
        (1, u32::MAX, 1 << 24, 4),
        (1, u32::MAX, u32::MAX, 4),
        (1, 8, 1, 0),
        (1, 8, 1, 3),
    ] {
        assert_eq!(
            argon2id(&[], &[], &[], &[], t, m, p, out_len),
            Err(Error::InvalidParameters)
        );
    }
    assert_eq!(algorithm::segment_length(u32::MAX, 1), Some(u32::MAX / 4));
    assert_eq!(algorithm::segment_length(u32::MAX, (1 << 24) - 1), Some(64));

    #[cfg(target_pointer_width = "32")]
    {
        assert_eq!(
            argon2id(&[], &[], &[], &[], 1, u32::MAX, 1, 4),
            Err(Error::InvalidParameters)
        );
        assert_eq!(
            argon2id(&[], &[], &[], &[], 1, 8, 1, u32::MAX),
            Err(Error::InvalidParameters)
        );
    }

    // RFC 9106 allows an empty salt and u32-length secret and AD fields.
    let output = argon2id(&[], &[], &[42; 65], &[7; 33], 1, 8, 1, 4).unwrap();
    assert_eq!(output.len(), 4);
}

#[test]
fn differential_argon2id() {
    let mut bytes = [0; 512];
    getrandom::fill(&mut bytes).unwrap();
    let (password, rest) = bytes.split_at(220);
    let (salt, rest) = rest.split_at(64);
    let (secret, rest) = rest.split_at(64);
    let (ad, choices) = rest.split_at(32);
    for (i, c) in choices.chunks_exact(4).enumerate() {
        let lanes = 1 + u32::from(c[0] % 5);
        let m = 8 * lanes + u32::from(c[1] % 96);
        let t = 1 + u32::from(c[2] % 4);
        let out_len = [4, 16, 32, 63, 64, 65, 95, 96, 97, 127, 128, 129, 257][i % 13];
        let password = &password[..c[3] as usize % (password.len() + 1)];
        let salt = &salt[..8 + c[0] as usize % (salt.len() - 7)];
        let secret = &secret[..c[1] as usize % (secret.len() + 1)];
        let ad = &ad[..c[2] as usize % (ad.len() + 1)];
        let params = ParamsBuilder::new()
            .m_cost(m)
            .t_cost(t)
            .p_cost(lanes)
            .output_len(out_len as usize)
            .data(AssociatedData::new(ad).unwrap())
            .build()
            .unwrap();
        let reference =
            Argon2::new_with_secret(secret, Algorithm::Argon2id, Version::V0x13, params).unwrap();
        let mut expected = vec![0; out_len as usize];
        reference
            .hash_password_into(password, salt, &mut expected)
            .unwrap();
        let got = argon2id(password, salt, secret, ad, t, m, lanes, out_len).unwrap();
        assert_eq!(
            got, expected,
            "case {i}, t={t}, m={m}, p={lanes}, T={out_len}"
        );
    }
}

#[test]
#[ignore = "release benchmark with 64 MiB per derivation"]
fn argon2id_timings() {
    let (t, m, p, len) = (3, 64 * 1024, 4, 32);
    let password = b"argon2id benchmark password";
    let salt = b"argon2id 16-byte";
    let params = ParamsBuilder::new()
        .m_cost(m)
        .t_cost(t)
        .p_cost(p)
        .output_len(len)
        .build()
        .unwrap();
    let reference = Argon2::new(Algorithm::Argon2id, Version::V0x13, params);
    let mut ours = [0.0; 7];
    let mut theirs = [0.0; 7];

    let mut expected = vec![0; len];
    reference
        .hash_password_into(password, salt, &mut expected)
        .unwrap();
    assert_eq!(
        argon2id(password, salt, &[], &[], t, m, p, len as u32).unwrap(),
        expected
    );

    let measure_ours = || {
        let start = Instant::now();
        black_box(argon2id(black_box(password), salt, &[], &[], t, m, p, len as u32).unwrap());
        start.elapsed().as_secs_f64() * 1000.0
    };
    let measure_reference = || {
        let start = Instant::now();
        let mut out = vec![0; len];
        reference
            .hash_password_into(black_box(password), salt, &mut out)
            .unwrap();
        black_box(out);
        start.elapsed().as_secs_f64() * 1000.0
    };
    for i in 0..ours.len() {
        if i % 2 == 0 {
            ours[i] = measure_ours();
            theirs[i] = measure_reference();
        } else {
            theirs[i] = measure_reference();
            ours[i] = measure_ours();
        }
    }
    ours.sort_by(f64::total_cmp);
    theirs.sort_by(f64::total_cmp);
    println!(
        "Argon2id 64 MiB, t=3, p=4, median of 7: QUM {:.1} ms, RustCrypto {:.1} ms",
        ours[3], theirs[3]
    );
}
