//! Coefficient compression and byte encoding for ML-KEM (FIPS 203 §4.2.1).
//!
//! Like `ntt.rs`, this module is written in the Rust subset that Aeneas can
//! translate to Lean (plain `while` loops and indexing), so that its
//! functional correctness can be proven against FIPS 203; see `proofs/lean/`.

use crate::ntt::{N, Poly, Q, div_q, modq};

/// Compress_d (FIPS 203 (4.7)): round((2^d / q) · x) mod 2^d, for x < q.
#[inline]
pub(crate) fn compress(d: u32, x: u16) -> u16 {
    (div_q(((x as u32) << d) + Q / 2) & ((1 << d) - 1)) as u16
}

/// Decompress_d (FIPS 203 (4.8)): round((q / 2^d) · y), for y < 2^d.
#[inline]
pub(crate) fn decompress(d: u32, y: u16) -> u16 {
    ((y as u32 * Q + (1 << (d - 1))) >> d) as u16
}

/// ByteEncode_d (Algorithm 5): pack 256 d-bit coefficients into 32·d bytes,
/// least significant bit first.
pub(crate) fn byte_encode(d: u32, f: &Poly, out: &mut [u8]) {
    debug_assert_eq!(out.len(), 32 * d as usize);
    let (mut acc, mut bits, mut o) = (0u32, 0u32, 0usize);
    let mut i = 0;
    while i < N {
        acc |= (f[i] as u32) << bits;
        bits += d;
        while bits >= 8 {
            out[o] = acc as u8;
            o += 1;
            acc >>= 8;
            bits -= 8;
        }
        i += 1;
    }
}

/// ByteDecode_d (Algorithm 6): unpack 32·d bytes into 256 d-bit coefficients,
/// reduced modulo q when d = 12.
pub(crate) fn byte_decode(d: u32, inp: &[u8]) -> Poly {
    debug_assert_eq!(inp.len(), 32 * d as usize);
    let mut f = [0u16; N];
    let (mut acc, mut bits, mut idx) = (0u32, 0u32, 0usize);
    let mut p = 0;
    while p < inp.len() {
        acc |= (inp[p] as u32) << bits;
        bits += 8;
        while bits >= d {
            let v = acc & ((1 << d) - 1);
            f[idx] = if d == 12 { modq(v) } else { v as u16 };
            acc >>= d;
            bits -= d;
            idx += 1;
        }
        p += 1;
    }
    f
}
