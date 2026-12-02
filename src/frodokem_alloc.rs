//! Heap and RNG adapters for the standalone FrodoKEM core.

use alloc::boxed::Box;
#[cfg(feature = "rng")]
use alloc::vec;
use zeroize::Zeroizing;

use crate::Error;
use crate::frodokem::{CT_LEN, SK_LEN, SS_LEN, Workspace, decaps_internal};

#[cfg(feature = "rng")]
use crate::frodokem::{COINS_LEN, PK_LEN, SEED_LEN, encaps_internal, keygen_internal};
#[cfg(feature = "rng")]
use crate::primitives::random_fill;

fn workspace() -> Box<Workspace> {
    Box::write(Box::new_uninit(), Workspace::new())
}

/// A public key and its expanded, zeroizing secret key.
#[cfg(feature = "rng")]
pub struct KeyPair {
    pub public_key: Box<[u8]>,
    pub secret_key: Zeroizing<Box<[u8]>>,
}

/// A ciphertext and its zeroizing shared secret.
#[cfg(feature = "rng")]
pub struct Encapsulation {
    pub ciphertext: Box<[u8]>,
    pub shared_secret: Zeroizing<[u8; SS_LEN]>,
}

/// Generate a key pair with the configured system RNG.
#[cfg(feature = "rng")]
pub fn keygen() -> Result<KeyPair, Error> {
    let mut seed = Zeroizing::new([0; SEED_LEN]);
    if !random_fill(&mut seed) {
        return Err(Error::Rng);
    }
    let mut public_key = vec![0; PK_LEN].into_boxed_slice();
    let mut secret_key = Zeroizing::new(vec![0; SK_LEN].into_boxed_slice());
    keygen_internal(&seed, &mut public_key, &mut secret_key, &mut workspace())?;
    Ok(KeyPair {
        public_key,
        secret_key,
    })
}

/// Encapsulate with fresh coins from the configured system RNG.
#[cfg(feature = "rng")]
pub fn encaps(public_key: &[u8]) -> Result<Encapsulation, Error> {
    if public_key.len() != PK_LEN {
        return Err(Error::InvalidKey);
    }
    let mut coins = Zeroizing::new([0; COINS_LEN]);
    if !random_fill(&mut coins) {
        return Err(Error::Rng);
    }
    let mut ciphertext = vec![0; CT_LEN].into_boxed_slice();
    let mut shared_secret = Zeroizing::new([0; SS_LEN]);
    encaps_internal(
        public_key,
        &coins,
        &mut ciphertext,
        &mut shared_secret,
        &mut workspace(),
    )?;
    Ok(Encapsulation {
        ciphertext,
        shared_secret,
    })
}

/// Decapsulate with heap-allocated scratch and return a zeroizing secret.
pub fn decaps(secret_key: &[u8], ciphertext: &[u8]) -> Result<Zeroizing<[u8; SS_LEN]>, Error> {
    if secret_key.len() != SK_LEN || ciphertext.len() != CT_LEN {
        return Err(Error::InvalidKey);
    }
    let mut shared_secret = Zeroizing::new([0; SS_LEN]);
    decaps_internal(secret_key, ciphertext, &mut shared_secret, &mut workspace())?;
    Ok(shared_secret)
}
