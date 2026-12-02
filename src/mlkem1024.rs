//! ML-KEM-1024 (FIPS 203), implemented directly from the specification.
//!
//! Security level: NIST category 5 (roughly AES-256 against quantum and
//! classical attackers). The hardness assumption is Module-LWE, for which no
//! efficient quantum algorithm is known (Shor's algorithm does not apply).
//!
//! The algorithms themselves are in `kpke.rs` (verified in Lean); this module
//! is the public interface, with optional randomness from the configured system backend.

use crate::Error;
use crate::kpke;
#[cfg(feature = "rng")]
use crate::primitives::{random_fill, wipe_bytes, wipe32};

const K: usize = 4;
const DU: u32 = 11;
const DV: u32 = 5;
const DK_PKE_LEN: usize = 384 * K;

/// Encapsulation (public) key length in bytes.
pub const EK_LEN: usize = DK_PKE_LEN + 32;
/// Decapsulation (secret) key length in bytes.
pub const DK_LEN: usize = DK_PKE_LEN + EK_LEN + 64;
/// Ciphertext length in bytes.
pub const CT_LEN: usize = 32 * (DU as usize * K + DV as usize);
/// Shared secret length in bytes.
pub const SS_LEN: usize = 32;

/// Deterministic key generation (Algorithm 16). `d` and `z` must be secret
/// and uniformly random.
pub fn keygen_internal(d: &[u8; 32], z: &[u8; 32]) -> ([u8; EK_LEN], [u8; DK_LEN]) {
    kpke::keygen_internal_for::<K, EK_LEN, DK_PKE_LEN, DK_LEN>(d, z)
}

/// Key generation using the configured system RNG (Algorithm 19).
#[cfg(feature = "rng")]
pub fn keygen() -> Result<([u8; EK_LEN], [u8; DK_LEN]), Error> {
    let mut seed = [0u8; 64];
    if !random_fill(&mut seed) {
        wipe_bytes(&mut seed);
        return Err(Error::Rng);
    }
    let mut d = [0u8; 32];
    let mut z = [0u8; 32];
    kpke::copy_bytes(&mut d, 0, &seed[0..32]);
    kpke::copy_bytes(&mut z, 0, &seed[32..64]);
    wipe_bytes(&mut seed);
    let out = keygen_internal(&d, &z);
    wipe32(&mut d);
    wipe32(&mut z);
    Ok(out)
}

/// Deterministic encapsulation (Algorithm 17, with the input check of §7.2).
/// `m` must be secret and uniformly random. Fails with `InvalidKey` if `ek`
/// does not pass the check.
pub fn encaps_internal(
    ek: &[u8; EK_LEN],
    m: &[u8; 32],
) -> Result<([u8; SS_LEN], [u8; CT_LEN]), Error> {
    match kpke::encaps_internal_for::<K, DU, DV, EK_LEN, DK_PKE_LEN, CT_LEN>(ek, m) {
        None => Err(Error::InvalidKey),
        Some(out) => Ok(out),
    }
}

/// Encapsulation using the configured system RNG (Algorithm 20).
/// Returns (shared secret, ciphertext).
#[cfg(feature = "rng")]
pub fn encaps(ek: &[u8; EK_LEN]) -> Result<([u8; SS_LEN], [u8; CT_LEN]), Error> {
    let mut m = [0u8; 32];
    let result = if random_fill(&mut m) {
        encaps_internal(ek, &m)
    } else {
        Err(Error::Rng)
    };
    wipe32(&mut m);
    result
}

/// Decapsulation (Algorithm 21, with the input check of §7.3). A tampered
/// ciphertext yields a pseudorandom key (implicit rejection), not an error;
/// `InvalidKey` means `dk` fails the hash check.
pub fn decaps(dk: &[u8; DK_LEN], ct: &[u8; CT_LEN]) -> Result<[u8; SS_LEN], Error> {
    match kpke::decaps_internal_for::<K, DU, DV, EK_LEN, DK_PKE_LEN, CT_LEN, DK_LEN, { 32 + CT_LEN }>(
        dk, ct,
    ) {
        None => Err(Error::InvalidKey),
        Some(k) => Ok(k),
    }
}
