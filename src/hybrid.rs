//! X-Wing hybrid KEM (draft-connolly-cfrg-xwing-kem-11): ML-KEM-768 + X25519.
//!
//! The shared secret stays secure as long as *either* component is unbroken:
//! ML-KEM protects against quantum computers, X25519 hedges against an
//! unexpected weakness in the (much younger) lattice scheme. Following the
//! draft exactly lets this module inherit X-Wing's published security proof
//! and interoperate with other X-Wing implementations.
//!
//! Like `kpke.rs`, this module is written in the Rust subset that Aeneas can
//! translate to Lean. SHAKE256 and SHA3-256 are extracted from `keccak.rs`.
//! X25519 is extracted from `x25519.rs`. The configured RNG is external.

#[cfg(feature = "alloc")]
use alloc::vec::Vec;
use zeroize::Zeroizing;

use crate::keccak::{h, shake256_96};
use crate::kpke::{self, copy_bytes};
#[cfg(feature = "rng")]
use crate::primitives::random_fill;
use crate::primitives::{wipe_bytes, wipe32};
use crate::x25519::{x25519, x25519_base};
use crate::{Error, mlkem};

/// `\./` `/^\`
const XWING_LABEL: [u8; 6] = [0x5c, 0x2e, 0x2f, 0x2f, 0x5e, 0x5c];

/// Encapsulation (public) key length: ML-KEM ek || X25519 public key.
pub const PUBLIC_KEY_LEN: usize = mlkem::EK_LEN + 32;
/// Decapsulation (secret) key length: a 32-byte seed everything is derived from.
pub const SECRET_KEY_LEN: usize = 32;
/// Ciphertext length: ML-KEM ciphertext || X25519 ephemeral public key.
pub const CIPHERTEXT_LEN: usize = mlkem::CT_LEN + 32;

#[derive(Clone)]
pub struct PublicKey {
    ek: [u8; mlkem::EK_LEN],
    x: [u8; 32],
}

/// A decapsulation key, kept in expanded form so decapsulation does not
/// repeat key generation (draft §5.5.1). Wiped on drop.
pub struct SecretKey {
    seed: [u8; SECRET_KEY_LEN],
    dk: [u8; mlkem::DK_LEN],
    x: [u8; 32],
    public: PublicKey,
}

impl Drop for SecretKey {
    fn drop(&mut self) {
        wipe32(&mut self.seed);
        wipe_bytes(&mut self.dk);
        wipe32(&mut self.x);
    }
}

impl PublicKey {
    /// pk = pk_M || pk_X (draft §5.2).
    pub fn encode(&self) -> [u8; PUBLIC_KEY_LEN] {
        let mut out = [0u8; PUBLIC_KEY_LEN];
        copy_bytes(&mut out, 0, &self.ek);
        copy_bytes(&mut out, mlkem::EK_LEN, &self.x);
        out
    }

    #[cfg(feature = "alloc")]
    pub fn to_bytes(&self) -> Vec<u8> {
        self.encode().to_vec()
    }

    /// The inverse of [`encode`](Self::encode); fails on a wrong length.
    pub fn from_bytes(b: &[u8]) -> Result<Self, Error> {
        if b.len() != PUBLIC_KEY_LEN {
            return Err(Error::InvalidKey);
        }
        let mut ek = [0u8; mlkem::EK_LEN];
        let mut x = [0u8; 32];
        copy_bytes(&mut ek, 0, &b[0..mlkem::EK_LEN]);
        copy_bytes(&mut x, 0, &b[mlkem::EK_LEN..PUBLIC_KEY_LEN]);
        Ok(PublicKey { ek, x })
    }
}

impl SecretKey {
    #[cfg(feature = "rng")]
    pub fn generate() -> Result<Self, Error> {
        let mut seed = [0u8; 32];
        let result = if random_fill(&mut seed) {
            Ok(Self::from_seed(&seed))
        } else {
            Err(Error::Rng)
        };
        wipe32(&mut seed);
        result
    }

    /// expandDecapsulationKey (draft §5.2).
    pub fn from_seed(seed: &[u8; SECRET_KEY_LEN]) -> Self {
        let mut expanded = shake256_96(seed);
        let mut d = [0u8; 32];
        let mut z = [0u8; 32];
        let mut x = [0u8; 32];
        copy_bytes(&mut d, 0, &expanded[0..32]);
        copy_bytes(&mut z, 0, &expanded[32..64]);
        copy_bytes(&mut x, 0, &expanded[64..96]);
        let (ek, dk) = kpke::keygen_internal(&d, &z);
        let x_pub = x25519_base(&x);
        wipe_bytes(&mut expanded);
        wipe32(&mut d);
        wipe32(&mut z);
        SecretKey { seed: *seed, dk, x, public: PublicKey { ek, x: x_pub } }
    }

    pub fn from_bytes(b: &[u8]) -> Result<Self, Error> {
        if b.len() != SECRET_KEY_LEN {
            return Err(Error::InvalidKey);
        }
        let mut seed = [0u8; SECRET_KEY_LEN];
        copy_bytes(&mut seed, 0, b);
        let sk = Self::from_seed(&seed);
        wipe32(&mut seed);
        Ok(sk)
    }

    pub fn to_bytes(&self) -> Zeroizing<[u8; SECRET_KEY_LEN]> {
        Zeroizing::new(self.seed)
    }

    pub fn public_key(&self) -> &PublicKey {
        &self.public
    }
}

/// Combiner (draft §5.3): SHA3-256(ss_M || ss_X || ct_X || pk_X || XWingLabel).
fn combiner(ss_m: &[u8; 32], ss_x: &[u8; 32], ct_x: &[u8; 32], pk_x: &[u8; 32]) -> [u8; 32] {
    let mut buf = [0u8; 134];
    copy_bytes(&mut buf, 0, ss_m);
    copy_bytes(&mut buf, 32, ss_x);
    copy_bytes(&mut buf, 64, ct_x);
    copy_bytes(&mut buf, 96, pk_x);
    copy_bytes(&mut buf, 128, &XWING_LABEL);
    let out = h(&buf);
    wipe_bytes(&mut buf);
    out
}

/// Generate a fresh shared secret for `pk`. Returns (shared secret, ciphertext).
#[cfg(feature = "rng")]
pub fn encapsulate(pk: &PublicKey) -> Result<([u8; 32], [u8; CIPHERTEXT_LEN]), Error> {
    let mut eseed = [0u8; 64];
    let result = if random_fill(&mut eseed) {
        encapsulate_derand(pk, &eseed)
    } else {
        Err(Error::Rng)
    };
    wipe_bytes(&mut eseed);
    result
}

/// EncapsulateDerand (draft §5.4.1). `eseed` must be secret and uniformly random.
pub fn encapsulate_derand(
    pk: &PublicKey,
    eseed: &[u8; 64],
) -> Result<([u8; 32], [u8; CIPHERTEXT_LEN]), Error> {
    let mut m = [0u8; 32];
    let mut ek_x = [0u8; 32];
    copy_bytes(&mut m, 0, &eseed[0..32]);
    copy_bytes(&mut ek_x, 0, &eseed[32..64]);
    let ct_x = x25519_base(&ek_x);
    let mut ss_x = x25519(&ek_x, &pk.x);
    let res = match kpke::encaps_internal(&pk.ek, &m) {
        None => Err(Error::InvalidKey),
        Some((mut ss_m, ct_m)) => {
            let ss = combiner(&ss_m, &ss_x, &ct_x, &pk.x);
            wipe32(&mut ss_m);
            let mut ct = [0u8; CIPHERTEXT_LEN];
            copy_bytes(&mut ct, 0, &ct_m);
            copy_bytes(&mut ct, mlkem::CT_LEN, &ct_x);
            Ok((ss, ct))
        }
    };
    wipe32(&mut m);
    wipe32(&mut ek_x);
    wipe32(&mut ss_x);
    res
}

/// Decapsulate (draft §5.5).
pub fn decapsulate(sk: &SecretKey, ct: &[u8; CIPHERTEXT_LEN]) -> Result<[u8; 32], Error> {
    let mut ct_m = [0u8; mlkem::CT_LEN];
    let mut ct_x = [0u8; 32];
    copy_bytes(&mut ct_m, 0, &ct[0..mlkem::CT_LEN]);
    copy_bytes(&mut ct_x, 0, &ct[mlkem::CT_LEN..CIPHERTEXT_LEN]);
    match kpke::decaps_internal(&sk.dk, &ct_m) {
        None => Err(Error::InvalidKey),
        Some(mut ss_m) => {
            let mut ss_x = x25519(&sk.x, &ct_x);
            let ss = combiner(&ss_m, &ss_x, &ct_x, &sk.public.x);
            wipe32(&mut ss_m);
            wipe32(&mut ss_x);
            Ok(ss)
        }
    }
}
