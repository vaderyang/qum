use qum::{SecretKey, hybrid, mlkem, mlkem1024};
use std::hint::black_box;

#[repr(C)]
struct Trial {
    coins: [u8; 64],
    index: usize,
    class: u8,
}

enum Api {
    Control,
    Encaps,
    Decaps,
    Encaps1024,
    Decaps1024,
    XEncaps,
    XDecaps,
    Open(bool),
    Dh,
}

struct KemFixture<const EK: usize, const DK: usize, const CT: usize> {
    ek: [u8; EK],
    dk: [u8; DK],
    ct: [u8; CT],
    keys: Vec<[u8; DK]>,
}

impl<const EK: usize, const DK: usize, const CT: usize> KemFixture<EK, DK, CT> {
    fn new(ek: [u8; EK], dk: [u8; DK], ct: [u8; CT]) -> Self {
        Self {
            ek,
            dk,
            ct,
            keys: Vec::new(),
        }
    }

    fn prepare_keys(&mut self, trials: &[Trial]) {
        self.keys.clear();
        self.keys.extend(trials.iter().map(|t| {
            let mut dk = self.dk;
            for (i, x) in dk[..EK - 32].iter_mut().enumerate() {
                *x ^= t.coins[i % 64];
            }
            for (x, mask) in dk[DK - 32..].iter_mut().zip(&t.coins) {
                *x ^= mask;
            }
            dk
        }));
    }
}

struct Bench {
    api: Api,
    sk: SecretKey,
    kem: KemFixture<{ mlkem::EK_LEN }, { mlkem::DK_LEN }, { mlkem::CT_LEN }>,
    kem1024: KemFixture<{ mlkem1024::EK_LEN }, { mlkem1024::DK_LEN }, { mlkem1024::CT_LEN }>,
    xct: [u8; hybrid::CIPHERTEXT_LEN],
    xkeys: Vec<SecretKey>,
    chunks: Vec<[u8; 1040]>,
}

// C owns an aligned calloc array of Trial and calls back synchronously, once
// before each batch. Each class uses the same address schedule in compute.
#[unsafe(no_mangle)]
extern "C" fn prepare(b: &mut Bench, data: *const Trial, len: usize) {
    let trials = unsafe { std::slice::from_raw_parts(data, len) };
    match b.api {
        Api::Decaps => b.kem.prepare_keys(trials),
        Api::Decaps1024 => b.kem1024.prepare_keys(trials),
        Api::XDecaps => {
            b.xkeys.clear();
            b.xkeys
                .extend(trials.iter().map(|t| hybrid::dudect_key(&b.sk, &t.coins)));
        }
        Api::Open(valid) => {
            b.chunks.clear();
            b.chunks.extend(trials.iter().map(|t| {
                let mut input = [0x42; 1040];
                let tag = qum::dudect_tag(
                    t.coins[..32].try_into().unwrap(),
                    &[0; 12],
                    &[1; 32],
                    &input[..1024],
                );
                input[1024..].copy_from_slice(&tag);
                if !valid {
                    if t.class == 0 {
                        input[1039] ^= 1;
                    } else {
                        input[1024] ^= 0x80;
                    }
                }
                input
            }));
        }
        _ => {}
    }
}

#[unsafe(no_mangle)]
extern "C" fn compute(b: &Bench, t: &Trial) -> u8 {
    let s = t.coins[..32].try_into().unwrap();
    match b.api {
        Api::Encaps => black_box(mlkem::encaps_internal(&b.kem.ek, s).unwrap()).0[0],
        Api::Decaps => black_box(mlkem::decaps(&b.kem.keys[t.index], &b.kem.ct).unwrap())[0],
        Api::Encaps1024 => black_box(mlkem1024::encaps_internal(&b.kem1024.ek, s).unwrap()).0[0],
        Api::Decaps1024 => {
            black_box(mlkem1024::decaps(&b.kem1024.keys[t.index], &b.kem1024.ct).unwrap())[0]
        }
        Api::XEncaps => {
            black_box(hybrid::encapsulate_derand(b.sk.public_key(), &t.coins).unwrap()).0[0]
        }
        Api::XDecaps => black_box(hybrid::decapsulate(&b.xkeys[t.index], &b.xct).unwrap())[0],
        Api::Open(valid) => {
            let out = black_box(qum::dudect_open(s, &[0; 12], &[1; 32], &b.chunks[t.index]));
            assert_eq!(out.is_some(), valid);
            out.map_or(0, |pt| pt[0])
        }
        Api::Dh => black_box(qum::dudect_x25519(s, &[9; 32]))[0],
        Api::Control => unreachable!(),
    }
}

unsafe extern "C" {
    fn run_measurements(bench: *mut std::ffi::c_void, control: bool) -> i32;
}

fn main() {
    let arg = std::env::args().nth(1);
    if arg.as_deref() == Some("--backends") {
        println!("generic");
        if is_x86_feature_detected!("avx2") {
            println!("avx2");
        }
        if is_x86_feature_detected!("avx512f") && is_x86_feature_detected!("avx512vl") {
            println!("avx512");
        }
        return;
    }
    let api = match arg.as_deref() {
        Some("control") => Api::Control,
        Some("mlkem-encaps") => Api::Encaps,
        Some("mlkem-decaps") => Api::Decaps,
        Some("mlkem1024-encaps") => Api::Encaps1024,
        Some("mlkem1024-decaps") => Api::Decaps1024,
        Some("xwing-encaps") => Api::XEncaps,
        Some("xwing-decaps") => Api::XDecaps,
        Some("open-valid") => Api::Open(true),
        Some("open-invalid") => Api::Open(false),
        Some("x25519") => Api::Dh,
        _ => panic!("unknown measurement"),
    };
    let (ek, dk) = mlkem::keygen_internal(&[1; 32], &[2; 32]);
    let ct = mlkem::encaps_internal(&ek, &[3; 32]).unwrap().1;
    let kem = KemFixture::new(ek, dk, ct);
    let (ek, dk) = mlkem1024::keygen_internal(&[1; 32], &[2; 32]);
    let ct = mlkem1024::encaps_internal(&ek, &[3; 32]).unwrap().1;
    let kem1024 = KemFixture::new(ek, dk, ct);
    let sk = SecretKey::from_seed(&[4; 32]);
    let xct = hybrid::encapsulate_derand(sk.public_key(), &[5; 64])
        .unwrap()
        .1;
    let control = matches!(api, Api::Control);
    let mut b = Bench {
        api,
        sk,
        kem,
        kem1024,
        xct,
        xkeys: vec![],
        chunks: vec![],
    };
    std::process::exit(unsafe { run_measurements((&raw mut b).cast(), control) });
}
