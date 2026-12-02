//! System RNG, memory hygiene, and declassification.

#[cfg(feature = "alloc")]
use alloc::vec::Vec;
use zeroize::Zeroize;

use crate::ntt::Poly;

/// Fill the caller's buffer from the configured system RNG. It may be partially filled on failure.
#[cfg(feature = "rng")]
pub(crate) fn random_fill<const N: usize>(out: &mut [u8; N]) -> bool {
    getrandom::fill(out).is_ok()
}

/// Mark a value derived from secrets as public (see `crate::declassify`).
pub(crate) fn declassify(data: &[u8]) {
    crate::declassify(data)
}

/// Keep the optimizer from using the producer's value range at the consumer.
/// This is a best-effort identity. The release disassembly check qualifies
/// its actual lowering on the supported compiler and targets.
#[inline(always)]
pub(crate) fn ct_barrier<T>(value: T) -> T {
    core::hint::black_box(value)
}

/// Erase secrets from memory once they are no longer needed.
pub(crate) fn wipe32(x: &mut [u8; 32]) {
    x.zeroize()
}

pub(crate) fn wipe_poly(x: &mut Poly) {
    x.zeroize()
}

pub(crate) fn wipe_polyvec<const K: usize>(x: &mut [Poly; K]) {
    x.zeroize()
}

pub(crate) fn wipe_bytes(x: &mut [u8]) {
    x.zeroize()
}

pub(crate) fn wipe_dsa_poly(x: &mut [u32; 256]) {
    x.zeroize()
}

pub(crate) fn wipe_matrix<const R: usize, const C: usize>(x: &mut [[u16; C]; R]) {
    x.zeroize()
}

#[cfg(feature = "alloc")]
pub(crate) fn wipe_vec(x: &mut Vec<u8>) {
    x.zeroize()
}

pub(crate) fn wipe_lanes<const N: usize>(lanes: &mut [u64; N]) {
    lanes.as_mut_slice().zeroize()
}

#[cfg(feature = "alloc")]
pub(crate) fn wipe_words(words: &mut [u32; 16]) {
    words.zeroize()
}
