//! QUM — post-quantum public-key encryption.
//!
//! * [`mlkem`]: ML-KEM-768 (NIST FIPS 203), implemented from the specification.
//! * [`mlkem1024`]: Standalone ML-KEM-1024 (NIST FIPS 203).
//! * [`frodokem`]: Standalone salted FrodoKEM-1344-SHAKE.
//! * [`hybrid`]: ML-KEM-768 + X25519 hybrid KEM.
//! * [`mldsa`]: ML-DSA signatures (NIST FIPS 204).
//! * [`slhdsa`]: Hash-based SLH-DSA-SHAKE signatures (NIST FIPS 205).
//! * `stream` (with `alloc`): file/stream encryption with ChaCha20-Poly1305 on top.
//!
//! **To be audited soon.** Until the independent audit is complete, prefer an audited implementation for production use.

#![cfg_attr(not(feature = "std"), no_std)]
#![deny(unsafe_code)]

#[cfg(feature = "alloc")]
extern crate alloc;
#[cfg(all(any(test, qum_ctgrind), not(feature = "std")))]
extern crate std;

#[cfg(feature = "alloc")]
#[forbid(unsafe_code)]
mod blake2b;
#[cfg(feature = "alloc")]
#[forbid(unsafe_code)]
mod chacha;
#[cfg(feature = "alloc")]
#[forbid(unsafe_code)]
#[allow(clippy::question_mark)] // Use explicit branches in the extracted code.
mod envelope;
#[forbid(unsafe_code)]
mod codec;
#[cfg(feature = "alloc")]
#[forbid(unsafe_code)]
mod format;
#[forbid(unsafe_code)]
pub mod frodokem;
#[cfg(feature = "alloc")]
#[forbid(unsafe_code)]
mod frodokem_alloc;
#[forbid(unsafe_code)]
pub mod hybrid;
mod implicit_rejection;
#[cfg(feature = "alloc")]
#[forbid(unsafe_code)]
pub mod kdf;
#[forbid(unsafe_code)]
mod keccak;
#[cfg(feature = "alloc")]
#[forbid(unsafe_code)]
#[allow(clippy::question_mark)] // Keep error propagation explicit in the extracted code.
pub mod keys;
#[forbid(unsafe_code)]
mod kpke;
#[forbid(unsafe_code)]
pub mod mldsa;
#[forbid(unsafe_code)]
pub mod mlkem;
#[forbid(unsafe_code)]
pub mod mlkem1024;
#[forbid(unsafe_code)]
mod ntt;
#[cfg(feature = "alloc")]
#[forbid(unsafe_code)]
mod poly1305;
#[forbid(unsafe_code)]
mod primitives;
#[forbid(unsafe_code)]
mod sampling;
mod simd;
#[forbid(unsafe_code)]
pub mod slhdsa;
#[cfg(feature = "std")]
#[forbid(unsafe_code)]
pub mod stream;
#[cfg(feature = "std")]
#[forbid(unsafe_code)]
mod stream_core;
#[cfg(feature = "alloc")]
#[forbid(unsafe_code)]
#[allow(clippy::question_mark)] // Explicit error paths for extraction.
pub mod v3;
#[cfg(feature = "alloc")]
#[forbid(unsafe_code)]
#[allow(clippy::question_mark)] // Shared, extracted byte entry points for the bindings.
pub mod v3_bytes;
#[cfg(feature = "std")]
#[forbid(unsafe_code)]
mod v3_io;
#[forbid(unsafe_code)]
mod wide;
#[forbid(unsafe_code)]
mod x25519;

/// In-memory file operations with a caller-supplied allocator.
#[cfg(all(feature = "alloc", not(feature = "std")))]
pub mod stream {
    pub use crate::format::{CHUNK_LEN, MAGIC, decrypt_bytes, encrypt_bytes_derand};
    #[cfg(feature = "rng")]
    pub use crate::format::encrypt_bytes;
}

pub use hybrid::{PublicKey, SecretKey};

/// Marks a value derived from secrets as public, e.g. ML-KEM's `rho`, which
/// is derived from the key seed but published in the encapsulation key.
///
/// Ordinary builds inline this as a no-op. The Memcheck build requires
/// `set_ct_declassify_hook` before any declassification (see `ctcheck/`).
#[inline(always)]
pub(crate) fn declassify(_data: &[u8]) {
    #[cfg(qum_ctgrind)]
    {
        let hook = CT_DECLASSIFY_HOOK
            .get()
            .expect("register the ctgrind declassification hook before using QUM");
        hook(_data);
    }
}

#[derive(Debug)]
#[non_exhaustive]
pub enum Error {
    /// Malformed or inconsistent key.
    InvalidKey,
    /// Not a QUM file, or a truncated header.
    Format,
    /// Authentication failed: wrong key, or the data was tampered with or truncated.
    Decryption,
    /// The configured random number generator failed.
    Rng,
    #[cfg(feature = "std")]
    Io(std::io::Error),
    /// Could not allocate memory for staged plaintext or key derivation.
    Allocation,
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Error::InvalidKey => write!(f, "invalid key"),
            Error::Format => write!(f, "not a QUM-encrypted file"),
            Error::Decryption => write!(f, "decryption failed (wrong key or corrupted data)"),
            Error::Rng => write!(f, "system random number generator failed"),
            #[cfg(feature = "std")]
            Error::Io(e) => write!(f, "I/O error: {e}"),
            Error::Allocation => f.write_str("memory allocation failed"),
        }
    }
}

impl core::error::Error for Error {}

#[cfg(feature = "std")]
impl From<std::io::Error> for Error {
    fn from(e: std::io::Error) -> Self {
        Error::Io(e)
    }
}

#[cfg(qum_ctgrind)]
static CT_DECLASSIFY_HOOK: std::sync::OnceLock<fn(&[u8])> = std::sync::OnceLock::new();

/// Registers the declassification hook once, before running the Memcheck checks.
/// A second registration panics.
#[cfg(qum_ctgrind)]
#[doc(hidden)]
pub fn set_ct_declassify_hook(hook: fn(&[u8])) {
    assert!(
        CT_DECLASSIFY_HOOK.set(hook).is_ok(),
        "ctgrind declassification hook already registered"
    );
}
