//! Whole-file byte interfaces shared by the C and WebAssembly bindings.
use crate::{
    Error,
    keys::{Algorithm, PublicKey, SecretKey},
    v3::{self, Policy},
};
use alloc::vec::Vec;

fn import(id: u16, seed: &[u8]) -> Result<SecretKey, Error> {
    match Algorithm::from_id(id) {
        Some(alg) => SecretKey::from_seed(alg, seed),
        None => Err(Error::InvalidKey),
    }
}

/// Generate a raw seed for a registered key type. Zero selects ML-DSA-87 here.
/// The caller owns the returned secret bytes and must clear them after use.
#[cfg(feature = "rng")]
pub fn generate_seed(id: u16) -> Result<Vec<u8>, Error> {
    let alg = if id == 0 {
        Algorithm::DEFAULT_SIGNING
    } else {
        Algorithm::from_id(id).ok_or(Error::InvalidKey)?
    };
    let mut seed = [0; crate::keys::MAX_SEED_LEN];
    let result = if crate::primitives::random_fill(&mut seed) {
        Ok(seed[..alg.seed_len()].to_vec())
    } else {
        Err(Error::Rng)
    };
    crate::primitives::wipe_bytes(&mut seed);
    result
}

/// Derive the canonical QPK file from an algorithm ID and a secret seed.
pub fn public_from_seed(id: u16, seed: &[u8]) -> Result<Vec<u8>, Error> {
    match import(id, seed) {
        Ok(sk) => Ok(sk.public_key().as_bytes().to_vec()),
        Err(e) => Err(e),
    }
}

/// Parse one to 32 concatenated QPK files. Each key declares its exact size.
pub fn recipients(bytes: &[u8]) -> Result<Vec<PublicKey>, Error> {
    let mut enrolled = Vec::new();
    let mut pos = 0;
    while pos < bytes.len() {
        if enrolled.len() == 32 || bytes.len() - pos < 8 {
            return Err(Error::InvalidKey);
        }
        let len = 8 + usize::from(u16::from_be_bytes([bytes[pos + 6], bytes[pos + 7]]));
        if bytes.len() - pos < len {
            return Err(Error::InvalidKey);
        }
        let pk = match PublicKey::parse(&bytes[pos..pos + len]) {
            Ok(pk) => pk,
            Err(e) => return Err(e),
        };
        if pk.algorithm().encapsulation_len().is_none() {
            return Err(Error::InvalidKey);
        }
        enrolled.push(pk);
        pos += len;
    }
    if enrolled.is_empty() {
        Err(Error::InvalidKey)
    } else {
        Ok(enrolled)
    }
}

/// An unsigned file uses sender algorithm zero and an empty signing seed.
#[cfg(feature = "rng")]
pub fn encrypt(
    encoded: &[u8],
    signer: u16,
    signing_seed: &[u8],
    plaintext: &[u8],
) -> Result<Vec<u8>, Error> {
    let enrolled = match recipients(encoded) {
        Ok(k) => k,
        Err(e) => return Err(e),
    };
    if signer == 0 {
        if !signing_seed.is_empty() {
            return Err(Error::InvalidKey);
        }
        return v3::encrypt_bytes(&enrolled, None, plaintext);
    }
    let Some(alg) = Algorithm::from_id(signer) else {
        return Err(Error::InvalidKey);
    };
    if alg.signature_len().is_none() {
        return Err(Error::InvalidKey);
    }
    let sk = match SecretKey::from_seed(alg, signing_seed) {
        Ok(k) => k,
        Err(e) => return Err(e),
    };
    v3::encrypt_bytes(&enrolled, Some(&sk), plaintext)
}

/// A nonempty sender QPK requires a valid signature by that key. An empty pin accepts unsigned v3.
pub fn decrypt(id: u16, seed: &[u8], sender_qpk: &[u8], file: &[u8]) -> Result<Vec<u8>, Error> {
    let Some(alg) = Algorithm::from_id(id) else {
        return Err(Error::InvalidKey);
    };
    if alg.encapsulation_len().is_none() {
        return Err(Error::InvalidKey);
    }
    let sk = match SecretKey::from_seed(alg, seed) {
        Ok(k) => k,
        Err(e) => return Err(e),
    };
    let policy = if sender_qpk.is_empty() {
        Policy::default()
    } else {
        let pin = match PublicKey::parse(sender_qpk) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        if pin.algorithm().signature_len().is_none() {
            return Err(Error::InvalidKey);
        }
        Policy::require_sender(alloc::vec![pin])
    };
    match v3::decrypt_bytes(&sk, &policy, file) {
        Ok((_, bytes)) => Ok(bytes),
        Err(e) => Err(e),
    }
}
