//! Compare qum's ML-KEM-768 against existing Rust implementations:
//! interoperability (byte-for-byte equality / cross-decapsulation) and speed.

use std::hint::black_box;
use std::time::Instant;

use aws_lc_rs::kem as aws;
use fips203::ml_kem_768 as f203;
use fips203::traits::{Decaps as _, Encaps as _, KeyGen as _, SerDes as _};
use libcrux_ml_kem::mlkem768 as lc;
#[allow(deprecated)]
use ml_kem::{Decapsulate as _, ExpandedKeyEncoding as _, KeyExport as _};
use pqcrypto_mlkem::mlkem768 as pqc;
use pqcrypto_traits::kem::{Ciphertext as _, PublicKey as _, SecretKey as _, SharedSecret as _};
use qum::mlkem;

fn random<const N: usize>() -> [u8; N] {
    let mut b = [0u8; N];
    aws_lc_rs::rand::fill(&mut b).unwrap();
    b
}

/// Run one deterministic case through every library and check they agree with qum.
fn interop_case(d: [u8; 32], z: [u8; 32], m: [u8; 32]) {
    let (ek, dk) = mlkem::keygen_internal(&d, &z);
    let (ss, ct) = mlkem::encaps_internal(&ek, &m).unwrap();
    let mut bad = ct;
    bad[random::<1>()[0] as usize] ^= 1 << (random::<1>()[0] % 8);
    let rej = mlkem::decaps(&dk, &bad).unwrap();
    let mut seed = [0u8; 64];
    seed[..32].copy_from_slice(&d);
    seed[32..].copy_from_slice(&z);

    // RustCrypto ml-kem
    let rc_dk = ml_kem::DecapsulationKey768::from_seed(seed.into());
    let rc_ek = rc_dk.encapsulation_key();
    assert_eq!(rc_ek.to_bytes().as_slice(), ek, "RustCrypto ek");
    #[allow(deprecated)]
    let rc_dk_bytes = rc_dk.to_expanded_bytes();
    assert_eq!(rc_dk_bytes.as_slice(), dk, "RustCrypto dk");
    let (rc_ct, rc_ss) = rc_ek.encapsulate_deterministic(&m.into());
    assert_eq!(
        (rc_ct.as_slice(), rc_ss.as_slice()),
        (&ct[..], &ss[..]),
        "RustCrypto encaps"
    );
    assert_eq!(
        rc_dk.decapsulate(&bad.into()).as_slice(),
        rej,
        "RustCrypto reject"
    );

    // libcrux (Cryspen, formally verified)
    let kp = lc::generate_key_pair(seed);
    assert_eq!(kp.public_key().as_slice(), &ek, "libcrux ek");
    assert_eq!(kp.private_key().as_slice(), &dk, "libcrux dk");
    let (lc_ct, lc_ss) = lc::encapsulate(kp.public_key(), m);
    assert_eq!((lc_ct.as_slice(), lc_ss), (&ct, ss), "libcrux encaps");
    assert_eq!(
        lc::decapsulate(kp.private_key(), &bad.into()),
        rej,
        "libcrux reject"
    );

    // fips203 (IntegrityChain)
    let (f_ek, f_dk) = f203::KG::keygen_from_seed(d, z);
    assert_eq!(f_ek.clone().into_bytes(), ek, "fips203 ek");
    assert_eq!(f_dk.clone().into_bytes(), dk, "fips203 dk");
    let (f_ss, f_ct) = f_ek.encaps_from_seed(&m);
    assert_eq!(
        (f_ct.into_bytes(), f_ss.into_bytes()),
        (ct, ss),
        "fips203 encaps"
    );
    let f_bad = f203::CipherText::try_from_bytes(bad).unwrap();
    assert_eq!(
        f_dk.try_decaps(&f_bad).unwrap().into_bytes(),
        rej,
        "fips203 reject"
    );

    // aws-lc-rs (AWS-LC, FIPS 140-3 validated C) -- random-only encaps API,
    // so check cross-decapsulation in both directions.
    let a_dk = aws::DecapsulationKey::new(&aws::ML_KEM_768, &dk).unwrap();
    assert_eq!(
        a_dk.decapsulate(ct[..].into()).unwrap().as_ref(),
        ss,
        "aws decaps"
    );
    assert_eq!(
        a_dk.decapsulate(bad[..].into()).unwrap().as_ref(),
        rej,
        "aws reject"
    );
    let a_ek = aws::EncapsulationKey::new(&aws::ML_KEM_768, &ek).unwrap();
    let (a_ct, a_ss) = a_ek.encapsulate().unwrap();
    let a_ct: [u8; mlkem::CT_LEN] = a_ct.as_ref().try_into().unwrap();
    assert_eq!(
        mlkem::decaps(&dk, &a_ct).unwrap(),
        a_ss.as_ref(),
        "aws encaps -> qum"
    );

    // pqcrypto-mlkem (PQClean C)
    let p_sk = pqc::SecretKey::from_bytes(&dk).unwrap();
    let p_ct = pqc::Ciphertext::from_bytes(&ct).unwrap();
    assert_eq!(
        pqc::decapsulate(&p_ct, &p_sk).as_bytes(),
        ss,
        "pqcrypto decaps"
    );
    let p_bad = pqc::Ciphertext::from_bytes(&bad).unwrap();
    assert_eq!(
        pqc::decapsulate(&p_bad, &p_sk).as_bytes(),
        rej,
        "pqcrypto reject"
    );
    let p_pk = pqc::PublicKey::from_bytes(&ek).unwrap();
    let (p_ss, p_ct) = pqc::encapsulate(&p_pk);
    let p_ct: [u8; mlkem::CT_LEN] = p_ct.as_bytes().try_into().unwrap();
    assert_eq!(
        mlkem::decaps(&dk, &p_ct).unwrap(),
        p_ss.as_bytes(),
        "pqcrypto encaps -> qum"
    );
}

/// Median time per call in microseconds.
fn bench(mut f: impl FnMut()) -> f64 {
    for _ in 0..200 {
        f();
    }
    let mut samples: Vec<f64> = (0..21)
        .map(|_| {
            let t = Instant::now();
            for _ in 0..200 {
                f();
            }
            t.elapsed().as_secs_f64() * 1e6 / 200.0
        })
        .collect();
    samples.sort_by(f64::total_cmp);
    samples[samples.len() / 2]
}

fn main() {
    let cases = std::env::args()
        .nth(1)
        .and_then(|s| s.parse().ok())
        .unwrap_or(1000);
    for _ in 0..cases {
        interop_case(random(), random(), random());
    }
    println!("interop: {cases} random cases, all 5 libraries agree with qum byte-for-byte\n");

    let (d, z, m) = (random::<32>(), random::<32>(), random::<32>());
    let mut seed = [0u8; 64];
    seed[..32].copy_from_slice(&d);
    seed[32..].copy_from_slice(&z);
    let (ek, dk) = mlkem::keygen_internal(&d, &z);
    let (_, ct) = mlkem::encaps_internal(&ek, &m).unwrap();

    let rc_dk = ml_kem::DecapsulationKey768::from_seed(seed.into());
    let rc_ek = rc_dk.encapsulation_key().clone();
    let rc_ct: ml_kem::ml_kem_768::Ciphertext = ct.into();
    let kp = lc::generate_key_pair(seed);
    let lc_ct: lc::MlKem768Ciphertext = ct.into();
    let (f_ek, f_dk) = f203::KG::keygen_from_seed(d, z);
    let f_ct = f203::CipherText::try_from_bytes(ct).unwrap();
    let a_dk = aws::DecapsulationKey::new(&aws::ML_KEM_768, &dk).unwrap();
    let a_ek = aws::EncapsulationKey::new(&aws::ML_KEM_768, &ek).unwrap();
    let p_sk = pqc::SecretKey::from_bytes(&dk).unwrap();
    let p_pk = pqc::PublicKey::from_bytes(&ek).unwrap();
    let p_ct = pqc::Ciphertext::from_bytes(&ct).unwrap();

    type Row = (&'static str, f64, f64, f64);
    let rows: Vec<Row> = vec![
        (
            "qum (this crate)",
            bench(|| {
                black_box(mlkem::keygen_internal(&d, &z));
            }),
            bench(|| {
                let _ = black_box(mlkem::encaps_internal(&ek, &m));
            }),
            bench(|| {
                let _ = black_box(mlkem::decaps(&dk, &ct));
            }),
        ),
        (
            "ml-kem (RustCrypto)",
            bench(|| {
                black_box(ml_kem::DecapsulationKey768::from_seed(seed.into()));
            }),
            bench(|| {
                black_box(rc_ek.encapsulate_deterministic(&m.into()));
            }),
            bench(|| {
                black_box(rc_dk.decapsulate(&rc_ct));
            }),
        ),
        (
            "libcrux-ml-kem",
            bench(|| {
                black_box(lc::generate_key_pair(seed));
            }),
            bench(|| {
                black_box(lc::encapsulate(kp.public_key(), m));
            }),
            bench(|| {
                black_box(lc::decapsulate(kp.private_key(), &lc_ct));
            }),
        ),
        (
            "fips203",
            bench(|| {
                black_box(f203::KG::keygen_from_seed(d, z));
            }),
            bench(|| {
                black_box(f_ek.encaps_from_seed(&m));
            }),
            bench(|| {
                let _ = black_box(f_dk.try_decaps(&f_ct));
            }),
        ),
        (
            "aws-lc-rs",
            bench(|| {
                let _ = black_box(aws::DecapsulationKey::generate(&aws::ML_KEM_768));
            }),
            bench(|| {
                let _ = black_box(a_ek.encapsulate());
            }),
            bench(|| {
                let _ = black_box(a_dk.decapsulate(ct[..].into()));
            }),
        ),
        (
            "pqcrypto-mlkem",
            bench(|| {
                black_box(pqc::keypair());
            }),
            bench(|| {
                black_box(pqc::encapsulate(&p_pk));
            }),
            bench(|| {
                black_box(pqc::decapsulate(&p_ct, &p_sk));
            }),
        ),
    ];
    println!(
        "{:<22}{:>12}{:>12}{:>12}   (median µs per op)",
        "", "keygen", "encaps", "decaps"
    );
    for (name, k, e, d) in rows {
        println!("{name:<22}{k:>12.1}{e:>12.1}{d:>12.1}");
    }
}
