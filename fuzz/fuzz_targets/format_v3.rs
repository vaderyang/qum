#![no_main]
use libfuzzer_sys::fuzz_target;
use qum::{
    Error,
    keys::{Algorithm, PublicKey, SecretKey, secret_parameters},
    v3::{self, Input, Policy, Staging},
};
use std::sync::OnceLock;

struct Short<'a>(&'a [u8], usize);
impl Input for Short<'_> {
    fn read(&mut self, dst: &mut [u8]) -> Result<usize, Error> {
        let n = dst.len().min(self.0.len()).min(self.1);
        dst[..n].copy_from_slice(&self.0[..n]);
        self.0 = &self.0[n..];
        Ok(n)
    }
}
#[derive(Default)]
struct Sink {
    private: Vec<u8>,
    published: Option<Vec<u8>>,
}
impl Staging for Sink {
    fn stage(&mut self, b: &[u8]) -> Result<(), Error> {
        self.private.extend_from_slice(b);
        Ok(())
    }
    fn flush(&mut self) -> Result<(), Error> {
        Ok(())
    }
    fn commit(&mut self) -> Result<(), Error> {
        self.published = Some(std::mem::take(&mut self.private));
        Ok(())
    }
    fn abort(&mut self) {
        self.private.clear();
    }
}

fn compare(key: &SecretKey, policy: &Policy, bytes: &[u8], step: usize) -> Option<Vec<u8>> {
    let mut input = Short(bytes, step);
    let mut sink = Sink::default();
    let stream = v3::decrypt_staged(key, policy, &mut input, &mut sink);
    match v3::decrypt_bytes(key, policy, bytes) {
        Ok((sender, pt)) => {
            assert_eq!(stream.unwrap(), sender);
            assert_eq!(sink.published.as_deref(), Some(pt.as_slice()));
            Some(pt)
        }
        Err(_) => {
            assert!(stream.is_err());
            assert!(sink.private.is_empty() && sink.published.is_none());
            None
        }
    }
}

fn exercise_signing_width(key: &SecretKey, bytes: &[u8], step: usize) {
    const PLAINTEXT: &[u8] = b"fixed signing-width fuzz input";
    static FILES: [OnceLock<(Policy, Vec<u8>)>; 4] = [const { OnceLock::new() }; 4];
    let profile = usize::from(bytes[1] >> 6);
    let alg = [
        Algorithm::SlhDsaShake128s,
        Algorithm::SlhDsaShake192s,
        Algorithm::SlhDsaShake256s,
        Algorithm::MlDsa87SlhDsaShake256s,
    ][profile];
    // Sign each stable test file at most once per fuzz worker.
    let (policy, baseline) = FILES[profile].get_or_init(|| {
        let seed: Vec<_> = (0..alg.seed_len()).map(|i| i as u8).collect();
        let signer = SecretKey::from_seed(alg, &seed).unwrap();
        let recipients = std::slice::from_ref(key.public_key());
        let coins = v3::Coins {
            file_key: [10; 32],
            file_id: [11; 32],
            encapsulation: vec![[12; 64]],
            hedging: [13; 32],
        };
        let file = if profile == 3 {
            v3::encrypt_bytes_derand_with_composite_hedging(
                recipients, &signer, &coins, &[14; 32], PLAINTEXT,
            )
        } else {
            v3::encrypt_bytes_derand(recipients, Some(&signer), &coins, PLAINTEXT)
        }
        .unwrap();
        (
            Policy::require_sender(vec![signer.public_key().clone()]),
            file,
        )
    });
    let mut file = baseline.clone();
    let width = alg.signature_len().unwrap();
    let start = file.len() - width;
    let offset = start + (usize::from(bytes[2]) * 257 + bytes.len()) % width;
    let edit = bytes[1] & 3;
    match edit {
        0 => {}
        1 => file[offset] ^= 1,
        2 => file.truncate(offset),
        _ => file.extend_from_slice(&bytes[2..3]),
    }
    let recovered = compare(key, policy, &file, step);
    if edit == 0 {
        assert_eq!(recovered.as_deref(), Some(PLAINTEXT));
    } else {
        assert!(
            recovered.is_none(),
            "accepted a malformed signature trailer"
        );
    }
}

fuzz_target!(|bytes: &[u8]| {
    if bytes.len() > 256 * 1024 {
        return;
    }
    let _ = PublicKey::parse(bytes);
    let _ = secret_parameters(bytes);
    let _ = qum::v3_bytes::recipients(bytes);
    static KEY: OnceLock<SecretKey> = OnceLock::new();
    let key = KEY.get_or_init(|| SecretKey::from_seed(Algorithm::XWing, &[7; 32]).unwrap());
    let step = 1 + bytes.len() % 129;
    let _ = compare(key, &Policy::default(), bytes, step);
    if bytes.len() < 3 || bytes[0] & 7 != 0 {
        return;
    }
    if bytes[1] & 0x20 != 0 {
        exercise_signing_width(key, bytes, step);
        return;
    }
    // Construct a fully authenticated baseline for the deeper record and footer paths.
    static SIGN: OnceLock<SecretKey> = OnceLock::new();
    let signer = SIGN.get_or_init(|| SecretKey::from_seed(Algorithm::MlDsa65, &[8; 32]).unwrap());
    let signed = bytes[1] & 1 != 0;
    let coins = v3::Coins {
        file_key: [2; 32],
        file_id: [3; 32],
        encapsulation: vec![[4; 64]],
        hedging: [5; 32],
    };
    let mut file = v3::encrypt_bytes_derand(
        std::slice::from_ref(key.public_key()),
        signed.then_some(signer),
        &coins,
        &bytes[3..],
    )
    .unwrap();
    let intact = bytes[1] & 2 == 0;
    let mut invalid_trailer = false;
    if !intact {
        let i = (usize::from(bytes[2]) * 257 + bytes.len()) % file.len();
        invalid_trailer =
            signed && i >= file.len() - signer.public_key().algorithm().signature_len().unwrap();
        if bytes[1] & 4 != 0 {
            file.truncate(i);
        } else {
            file[i] ^= 1;
        }
    }
    let policy = if signed {
        Policy::require_sender(vec![signer.public_key().clone()])
    } else {
        Policy::default()
    };
    let recovered = compare(key, &policy, &file, step);
    if intact {
        assert_eq!(recovered.as_deref(), Some(&bytes[3..]));
    } else if invalid_trailer {
        assert!(
            recovered.is_none(),
            "accepted a malformed signature trailer"
        );
    }
});
