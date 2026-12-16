#![cfg(feature = "alloc")]

use argon2::{Algorithm as A2, Argon2, Params, Version};
use chacha20poly1305::{
    ChaCha20Poly1305, KeyInit,
    aead::{Aead, Payload},
};
use qum::keys::{Algorithm, Protection, PublicKey, SecretKey, secret_parameters};
use sha3::{Digest, Sha3_512};

fn secret_header(alg: Algorithm, params: Protection) -> Vec<u8> {
    let mut h = b"QSK\x01".to_vec();
    h.extend_from_slice(&alg.id().to_be_bytes());
    h.extend_from_slice(&1u16.to_be_bytes());
    for value in [0x13, params.memory_kib, params.passes, params.lanes] {
        h.extend_from_slice(&value.to_be_bytes());
    }
    h.extend_from_slice(&[3; 16]);
    h.extend_from_slice(&[4; 12]);
    h
}

#[test]
fn protected_key_interoperability() {
    let pass = "é🔑".as_bytes();
    let params = Protection::default();
    let mut wrap_key = [0; 32];
    Argon2::new(
        A2::Argon2id,
        Version::V0x13,
        Params::new(65536, 3, 4, Some(32)).unwrap(),
    )
    .hash_password_into(pass, &[3; 16], &mut wrap_key)
    .unwrap();
    let aead = ChaCha20Poly1305::new((&wrap_key).into());
    for alg in [
        Algorithm::XWing,
        Algorithm::MlKem1024,
        Algorithm::MlDsa65,
        Algorithm::MlDsa87,
    ] {
        let seed: Vec<_> = (0..alg.seed_len()).map(|i| 0xa5 ^ i as u8).collect();
        let sk = SecretKey::from_seed(alg, &seed).unwrap();
        let pk = sk.public_key();
        let mut h = Sha3_512::new();
        Digest::update(&mut h, b"QUM public key fingerprint v1\0");
        Digest::update(&mut h, pk.as_bytes());
        assert_eq!(h.finalize()[..], pk.fingerprint()[..]);
        assert_eq!(
            PublicKey::parse(pk.as_bytes()).unwrap().as_bytes(),
            pk.as_bytes()
        );
        let mut header = secret_header(alg, params);
        let aad = [b"QUM secret key v1\0".as_slice(), &header].concat();
        let sealed = aead
            .encrypt(
                (&[4; 12]).into(),
                Payload {
                    msg: &seed,
                    aad: &aad,
                },
            )
            .unwrap();
        header.extend_from_slice(&sealed);
        assert_eq!(
            sk.lock_with(pass, params, &[3; 16], &[4; 12]).unwrap(),
            header
        );
        assert_eq!(secret_parameters(&header).unwrap(), (alg, params));
        assert_eq!(
            SecretKey::unlock(&header, pass)
                .unwrap()
                .public_key()
                .as_bytes(),
            pk.as_bytes()
        );
        if alg == Algorithm::XWing {
            assert!(SecretKey::unlock(&header, b"wrong").is_err());
            let mut bad = header.clone();
            *bad.last_mut().unwrap() ^= 1;
            assert!(SecretKey::unlock(&bad, pass).is_err());
            bad = header.clone();
            bad[4..6].copy_from_slice(&Algorithm::MlDsa65.id().to_be_bytes());
            assert!(SecretKey::unlock(&bad, pass).is_err());
            #[cfg(feature = "rng")]
            let relocked = sk.lock(b"new passphrase", params).unwrap();
            #[cfg(not(feature = "rng"))]
            let relocked = sk
                .lock_with(b"new passphrase", params, &[0x4b; 16], &[0x6d; 12])
                .unwrap();
            assert_ne!(relocked[24..52], header[24..52]);
            assert_eq!(
                SecretKey::unlock(&relocked, b"new passphrase")
                    .unwrap()
                    .public_key()
                    .as_bytes(),
                pk.as_bytes()
            );
        }
    }
}

#[test]
fn enroll_v2_keys_and_reject_noncanonical_public_keys() {
    use qum::hybrid;
    let seed = [0x82; 32];
    let legacy = hybrid::SecretKey::from_seed(&seed);
    let raw = legacy.public_key().encode();
    let sk = SecretKey::import_v2(&seed).unwrap();
    let public = PublicKey::import_v2(&raw).unwrap();
    assert_eq!(public.as_bytes()[8..], raw);
    assert_eq!(public.fingerprint(), sk.public_key().fingerprint());
    let mut encoded = public.as_bytes().to_vec();
    assert_eq!(encoded[..8], [b'Q', b'P', b'K', 1, 0, 1, 4, 192]);
    for len in 0..encoded.len() {
        assert!(PublicKey::parse(&encoded[..len]).is_err());
    }
    encoded.push(0);
    assert!(PublicKey::parse(&encoded).is_err());
    encoded.pop();
    encoded[8..10].fill(0xff);
    assert!(PublicKey::parse(&encoded).is_err());
    let mut raw = raw;
    let x = raw.len() - 32;
    raw[x..].fill(0xff);
    raw[x + 31] = 0x7f;
    raw[x] = 0xed;
    assert!(PublicKey::import_v2(&raw).is_err());
    raw[x] = 0xec;
    assert!(PublicKey::import_v2(&raw).is_ok());
    raw[x + 31] = 0x80;
    assert!(PublicKey::import_v2(&raw).is_err());
    assert!(SecretKey::unlock(&seed, b"pw").is_err());
}

#[test]
fn kdf_work_bounds_and_exact_framing() {
    let lower = Protection::default();
    let mut good = secret_header(Algorithm::XWing, lower);
    good.resize(100, 0);
    for n in 0..good.len() {
        assert!(secret_parameters(&good[..n]).is_err());
    }
    let mut extra = good.clone();
    extra.push(0);
    assert!(secret_parameters(&extra).is_err());
    for (off, v) in [
        (8, 0x10u32),
        (12, 65535),
        (12, 262145),
        (12, 65537),
        (12, u32::MAX),
        (16, 0),
        (16, 2),
        (16, 7),
        (20, 0),
        (20, 5),
    ] {
        let mut bad = good.clone();
        bad[off..off + 4].copy_from_slice(&v.to_be_bytes());
        assert!(secret_parameters(&bad).is_err(), "off {off}, val {v}");
        assert!(SecretKey::unlock(&bad, b"pw").is_err());
    }
    for lanes in 1..=4 {
        let m = 262144 / (4 * lanes) * (4 * lanes);
        assert!(
            Protection {
                memory_kib: m,
                passes: 6,
                lanes
            }
            .valid()
        );
    }
    assert!(SecretKey::unlock(&good, &[]).is_err());
    assert!(SecretKey::unlock(&good, &[1; 1025]).is_err());
}

#[cfg(target_os = "linux")]
#[test]
fn unlock_reports_argon2id_allocation_failure() {
    use std::{env, process::Command};

    const CHILD: &str = "QUM_TEST_QSK_ALLOCATION_CHILD";
    if env::var_os(CHILD).is_some() {
        let params = Protection::default();
        let mut file = secret_header(Algorithm::XWing, params);
        file.resize(52 + Algorithm::XWing.seed_len() + 16, 0);
        assert_eq!(
            secret_parameters(&file).unwrap(),
            (Algorithm::XWing, params)
        );
        assert!(matches!(
            SecretKey::unlock(&file, b"passphrase"),
            Err(qum::Error::Allocation)
        ));
        return;
    }

    // The key's 64 MiB Argon2id matrix exceeds the child's address-space limit.
    let result = Command::new("sh")
        .args([
            "-c",
            r#"ulimit -c 0 && ulimit -v 49152 && exec "$0" --exact unlock_reports_argon2id_allocation_failure --test-threads=1"#,
        ])
        .arg(env::current_exe().unwrap())
        .env(CHILD, "1")
        .env("MALLOC_ARENA_MAX", "1")
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "{}\n{}",
        String::from_utf8_lossy(&result.stdout),
        String::from_utf8_lossy(&result.stderr)
    );
}
