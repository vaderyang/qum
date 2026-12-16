//! QPK and QSK key files and the Argon2id allocation adapter.
mod wire;
#[cfg(feature = "rng")]
use crate::primitives::random_fill;
use crate::primitives::wipe_vec;
use crate::{Error, kdf};
use alloc::vec::Vec;
#[cfg(feature = "rng")]
pub(crate) use wire::MAX_SEED_LEN;
pub use wire::{
    Algorithm, MAX_PUBLIC_FILE_LEN, MAX_SECRET_FILE_LEN, Protection, PublicKey, SecretKey,
    secret_parameters,
};
pub(crate) use wire::{
    COMPOSITE_ML, COMPOSITE_SLH, Expanded, SigningProfile, fixed, u16_at, u32_at,
};

struct Argon2id;

impl wire::Derive for Argon2id {
    fn derive(
        &mut self,
        params: Protection,
        passphrase: &[u8],
        salt: &[u8],
    ) -> Result<[u8; 32], Error> {
        match kdf::argon2id(
            passphrase,
            salt,
            &[],
            &[],
            params.passes,
            params.memory_kib,
            params.lanes,
            32,
        ) {
            Ok(mut tag) => {
                let key = fixed(&tag);
                wipe_vec(&mut tag);
                Ok(key)
            }
            Err(kdf::Error::Allocation) => Err(Error::Allocation),
            Err(kdf::Error::InvalidParameters) => Err(Error::InvalidKey),
        }
    }
}

impl SecretKey {
    /// Generate a fresh salt and nonce for each passphrase wrapper.
    #[cfg(feature = "rng")]
    pub fn lock(&self, passphrase: &[u8], params: Protection) -> Result<Vec<u8>, Error> {
        let mut salt = [0; 16];
        let mut nonce = [0; 12];
        if !random_fill(&mut salt) || !random_fill(&mut nonce) {
            return Err(Error::Rng);
        }
        self.lock_with(passphrase, params, &salt, &nonce)
    }

    /// Deterministic protection with caller-supplied fresh salt and nonce.
    pub fn lock_with(
        &self,
        passphrase: &[u8],
        params: Protection,
        salt: &[u8; 16],
        nonce: &[u8; 12],
    ) -> Result<Vec<u8>, Error> {
        self.lock_using(&mut Argon2id, passphrase, params, salt, nonce)
    }

    /// Authenticate a complete QSK file before re-expanding its seed.
    pub fn unlock(file: &[u8], passphrase: &[u8]) -> Result<Self, Error> {
        Self::unlock_using(&mut Argon2id, file, passphrase)
    }
}
/// Exercise the real QSK driver while marking the unlock key as it leaves the RFC 9106 computation.
#[cfg(qum_ctgrind)]
#[doc(hidden)]
pub fn unlock_ctcheck(
    file: &[u8],
    passphrase: &[u8],
    mark: fn(&mut [u8]),
) -> Result<SecretKey, Error> {
    struct Marked(fn(&mut [u8]));
    impl wire::Derive for Marked {
        fn derive(
            &mut self,
            p: Protection,
            password: &[u8],
            salt: &[u8],
        ) -> Result<[u8; 32], Error> {
            match Argon2id.derive(p, password, salt) {
                Ok(mut key) => {
                    (self.0)(&mut key);
                    Ok(key)
                }
                Err(e) => Err(e),
            }
        }
    }
    SecretKey::unlock_using(&mut Marked(mark), file, passphrase)
}
