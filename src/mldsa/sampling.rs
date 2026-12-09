//! FIPS 204 §7.3 samplers. The three XOF budgets are from Appendix C.

use super::arith::{N, Poly, Q, from_signed};
use super::codec::bit_unpack;
use super::{Matrix, Params, Vector};
use crate::keccak::{shake128, shake256};
use crate::kpke::copy_bytes;
use crate::primitives::{ct_barrier, wipe_bytes};

const REJ_NTT_BYTES: usize = 894;
const REJ_BOUNDED_BYTES: usize = 481;
const BALL_BYTES: usize = 221;

fn rej_ntt_poly(input: &[u8; 34], out: &mut Poly) -> bool {
    let mut bytes = [0; REJ_NTT_BYTES];
    shake128(input, &mut bytes);
    let mut n = 0;
    let mut i = 0;
    while n < N && i < REJ_NTT_BYTES {
        let x =
            bytes[i] as u32 | ((bytes[i + 1] as u32) << 8) | (((bytes[i + 2] & 127) as u32) << 16);
        if x < Q {
            out[n] = x;
            n += 1;
        }
        i += 3;
    }
    // rho and this expansion are public, including during signing.
    n == N
}

pub(super) fn expand_a(p: Params, rho: &[u8], a: &mut Matrix) -> bool {
    let mut input = [0; 34];
    copy_bytes(&mut input, 0, rho);
    let mut row = 0;
    let mut ok = true;
    while row < p.k && ok {
        input[33] = row as u8;
        let mut col = 0;
        while col < p.l && ok {
            input[32] = col as u8;
            ok = rej_ntt_poly(&input, &mut a[row][col]);
            col += 1;
        }
        row += 1;
    }
    ok
}

fn mod5_nibble(b: u32) -> u32 {
    // ceil(2^6 / 5) = 13, with an exact quotient on [0, 16).
    b - ((b * 13) >> 6) * 5
}

// ExpandS is only used in key generation. Like Algorithm 31 it uses
// rejection-dependent control flow and writes.
fn rej_bounded_poly(input: &[u8; 66], eta: u32, out: &mut Poly) -> bool {
    let mut bytes = [0; REJ_BOUNDED_BYTES];
    shake256(input, &mut bytes);
    let limit = if eta == 2 { 15 } else { 9 };
    let mut n = 0;
    let mut i = 0;
    while n < N && i < 2 * REJ_BOUNDED_BYTES {
        let b = ((bytes[i / 2] >> ((i % 2) * 4)) & 15) as u32;
        if b < limit {
            let residue = if eta == 2 { mod5_nibble(b) } else { b };
            out[n] = from_signed(eta as i32 - residue as i32);
            n += 1;
        }
        i += 1;
    }
    wipe_bytes(&mut bytes);
    n == N
}

pub(super) fn expand_s(p: Params, seed: &[u8], s1: &mut Vector, s2: &mut Vector) -> bool {
    let mut input = [0; 66];
    copy_bytes(&mut input, 0, seed);
    let mut row = 0;
    let mut ok = true;
    while row < p.l && ok {
        input[64] = row as u8;
        ok = rej_bounded_poly(&input, p.eta, &mut s1[row]);
        row += 1;
    }
    row = 0;
    while row < p.k && ok {
        input[64] = (p.l + row) as u8;
        ok = rej_bounded_poly(&input, p.eta, &mut s2[row]);
        row += 1;
    }
    wipe_bytes(&mut input);
    ok
}

pub(super) fn expand_mask(p: Params, seed: &[u8; 64], nonce: usize, out: &mut Vector) {
    let mut input = [0; 66];
    copy_bytes(&mut input, 0, seed);
    let stride = 32 * p.z_width;
    let mut bytes = [0; 640];
    let mut row = 0;
    while row < p.l {
        let index = nonce + row;
        input[64] = index as u8;
        input[65] = (index >> 8) as u8;
        shake256(&input, &mut bytes[..stride]);
        bit_unpack(&bytes[..stride], p.z_width, p.gamma1 as i32, &mut out[row]);
        row += 1;
    }
    wipe_bytes(&mut bytes);
    wipe_bytes(&mut input);
}

fn select(old: u32, new: u32, take: u32) -> u32 {
    old ^ ((old ^ new) & 0u32.wrapping_sub(take))
}

fn at_least(a: u32, b: u32) -> u32 {
    // For two u32 operands, a widened difference is negative iff a < b.
    // Keep Thumb from lowering combinations of these tests to IT blocks.
    let diff = ct_barrier((a as u64).wrapping_sub(b as u64));
    1 ^ (diff >> 63) as u32
}

// Find Algorithm 29's next acceptable byte without using its position as
// an address. The cursor BALL_BYTES+1 represents an exhausted sample.
fn ball_index(bytes: &[u8; BALL_BYTES], cursor: u32, i: u32) -> (u32, u32) {
    let mut j = i;
    let mut next = BALL_BYTES as u32 + 1;
    let mut found = 0;
    let mut pos = 8;
    while pos < BALL_BYTES {
        let b = bytes[pos] as u32;
        let take = ct_barrier(at_least(pos as u32, cursor) & at_least(i, b) & (1 ^ found));
        j = select(j, b, take);
        next = select(next, pos as u32 + 1, take);
        found |= take;
        pos += 1;
    }
    (j, next)
}

// Perform c[i] = c[j]; c[j] = sign, including j == i, with a public
// addressing pattern. j and sign can depend on a rejected commitment.
fn ball_insert(c: &mut Poly, i: usize, j: u32, sign: u32) {
    let mut previous = 0;
    let mut k = 0;
    while k < i {
        let take = ct_barrier((k as u32 == j) as u32);
        previous |= c[k] & 0u32.wrapping_sub(take);
        c[k] = select(c[k], sign, take);
        k += 1;
    }
    c[i] = select(previous, sign, ct_barrier((i as u32 == j) as u32));
}

/// Algorithm 29. Process a fixed number of bytes even when sampling ends
/// early. The caller must discard the polynomial if the budget is exhausted.
pub(super) fn sample_in_ball(tau: usize, seed: &[u8], out: &mut Poly) -> u8 {
    let mut bytes = [0; BALL_BYTES];
    shake256(seed, &mut bytes);
    let mut cursor = 8;
    let mut t = 0;
    while t < tau {
        let i = N - tau + t;
        let (j, next) = ball_index(&bytes, cursor, i as u32);
        cursor = next;
        let bit = ((bytes[t / 8] >> (t % 8)) & 1) as u32;
        let sign = 1 + bit * (Q - 2);
        ball_insert(out, i, j, sign);
        t += 1;
    }
    wipe_bytes(&mut bytes);
    at_least(BALL_BYTES as u32, cursor) as u8
}
