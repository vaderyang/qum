//! Sampling for ML-KEM (FIPS 203 §4.2.2): rejection sampling for SampleNTT
//! (Algorithm 7) and the centered binomial distribution (Algorithm 8).
//!
//! Like `ntt.rs`, this module is written in the Rust subset that Aeneas can
//! translate to Lean, so its correctness can be proven against FIPS 203; see
//! `proofs/lean/`. The XOF (SHAKE128 / SHAKE256) calls stay in `mlkem.rs`.

use crate::ntt::{N, Poly, Q, modq};

/// Rejection sampling (Algorithm 7, lines 4–13) on one block of XOF output:
/// for each 3-byte group, accept up to two 12-bit values below q, appending
/// them to `a[..n]` until 256 values are accepted. Returns the new count.
pub(crate) fn rej_sample(a: &mut Poly, mut n: usize, block: &[u8]) -> usize {
    let mut k = 0;
    while k + 3 <= block.len() {
        let c0 = block[k] as u16;
        let c1 = block[k + 1] as u16;
        let c2 = block[k + 2] as u16;
        let d1 = c0 | ((c1 & 0x0f) << 8);
        let d2 = (c1 >> 4) | (c2 << 4);
        if (d1 as u32) < Q && n < N {
            a[n] = d1;
            n += 1;
        }
        if (d2 as u32) < Q && n < N {
            a[n] = d2;
            n += 1;
        }
        k += 3;
    }
    n
}

/// Bit k of a byte string (BytesToBits, Algorithm 4).
#[inline(always)]
fn bit(buf: &[u8], k: usize) -> u32 {
    ((buf[k / 8] >> (k % 8)) & 1) as u32
}

/// SamplePolyCBD_eta (Algorithm 8) on 64·eta input bytes.
pub(crate) fn cbd(eta: usize, buf: &[u8]) -> Poly {
    debug_assert_eq!(buf.len(), 64 * eta);
    let mut f = [0u16; N];
    let mut i = 0;
    while i < N {
        let (mut x, mut y) = (0u32, 0u32);
        let mut j = 0;
        while j < eta {
            x += bit(buf, 2 * i * eta + j);
            y += bit(buf, 2 * i * eta + eta + j);
            j += 1;
        }
        f[i] = modq(x + Q - y);
        i += 1;
    }
    f
}
