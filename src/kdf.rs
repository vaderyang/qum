//! Argon2id key derivation (RFC 9106, version 0x13).

use alloc::vec::Vec;
use core::mem::size_of;

mod algorithm;

/// An invalid Argon2 parameter or an unavailable allocation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error {
    /// A parameter is outside the RFC bounds or the requested buffers are too large for this target.
    InvalidParameters,
    /// The allocator could not reserve space for the memory matrix or tag.
    Allocation,
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::InvalidParameters => f.write_str("invalid Argon2id parameters"),
            Self::Allocation => f.write_str("Argon2id allocation failed"),
        }
    }
}

impl core::error::Error for Error {}

/// Derive an `out_len`-byte tag using Argon2id. Lanes are evaluated serially.
/// Pass empty slices to omit the optional secret and associated data.
///
/// The RFC requires at least one pass, 1 to 2²⁴−1 lanes, at least 8 KiB per
/// lane and at least four output bytes. It recommends a unique 16-byte salt
/// for password hashing. The actual memory is rounded down to a multiple of
/// four blocks per lane. Memory and time costs determine the work performed.
///
/// Argon2id uses password-dependent memory accesses after the first half of
/// pass zero. The caller is responsible for clearing inputs and the returned tag.
#[allow(clippy::too_many_arguments)] // RFC 9106 inputs are supplied independently.
pub fn argon2id(
    password: &[u8],
    salt: &[u8],
    secret: &[u8],
    ad: &[u8],
    t_cost: u32,
    m_cost_kib: u32,
    parallelism: u32,
    out_len: u32,
) -> Result<Vec<u8>, Error> {
    if t_cost == 0
        || out_len < 4
        || u32::try_from(password.len()).is_err()
        || u32::try_from(salt.len()).is_err()
        || u32::try_from(secret.len()).is_err()
        || u32::try_from(ad.len()).is_err()
    {
        return Err(Error::InvalidParameters);
    }
    let Some(segment_len) = algorithm::segment_length(m_cost_kib, parallelism) else {
        return Err(Error::InvalidParameters);
    };
    let blocks = segment_len * 4 * parallelism;
    let (Ok(blocks), Ok(tag_len)) = (usize::try_from(blocks), usize::try_from(out_len)) else {
        return Err(Error::InvalidParameters);
    };
    if blocks > isize::MAX as usize / size_of::<algorithm::Block>() || tag_len > isize::MAX as usize
    {
        return Err(Error::InvalidParameters);
    }

    let Some(mut memory) = zeroed_vec(blocks, [0; 128]) else {
        return Err(Error::Allocation);
    };
    let Some(mut out) = zeroed_vec(tag_len, 0) else {
        return Err(Error::Allocation);
    };
    let settings = algorithm::Settings {
        passes: t_cost,
        m_cost: m_cost_kib,
        lanes: parallelism,
        segment_len,
    };
    algorithm::derive(password, salt, secret, ad, &settings, &mut memory, &mut out);
    Ok(out)
}

#[cfg(qum_ctgrind)]
#[doc(hidden)]
pub fn blake2b_ctcheck(input: &[u8], out: &mut [u8]) {
    crate::blake2b::hash(input, out);
}

fn zeroed_vec<T: Clone>(len: usize, zero: T) -> Option<Vec<T>> {
    let mut vec = Vec::new();
    if vec.try_reserve_exact(len).is_err() {
        return None;
    }
    vec.resize(len, zero);
    Some(vec)
}

#[cfg(test)]
mod tests;
