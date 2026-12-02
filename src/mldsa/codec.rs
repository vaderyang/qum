//! FIPS 204 §7.2 encodings, using little-endian bit order within each byte.

use super::arith::{N, Poly, centered, from_signed};
use super::{Hints, Params, Vector};

// Accumulator length depends only on the coefficient width and loop index.
fn pack(poly: &Poly, width: usize, signed: bool, upper: i32, out: &mut [u8]) {
    let mut pending = 0u32;
    let mut bits = 0;
    let mut pos = 0;
    let mut j = 0;
    while j < N {
        let value = if signed {
            (upper - centered(poly[j])) as u32
        } else {
            poly[j]
        };
        pending |= value << bits;
        bits += width;
        while bits >= 8 {
            out[pos] = pending as u8;
            pos += 1;
            pending >>= 8;
            bits -= 8;
        }
        j += 1;
    }
}

pub(super) fn simple_bit_pack(poly: &Poly, width: usize, out: &mut [u8]) {
    pack(poly, width, false, 0, out);
}

pub(super) fn bit_pack(poly: &Poly, width: usize, upper: i32, out: &mut [u8]) {
    pack(poly, width, true, upper, out);
}

fn unpack(input: &[u8], width: usize, signed: bool, upper: i32, out: &mut Poly) {
    let mut pending = 0u32;
    let mut bits = 0;
    let mut pos = 0;
    let mask = (1 << width) - 1;
    let mut j = 0;
    while j < N {
        while bits < width {
            pending |= (input[pos] as u32) << bits;
            bits += 8;
            pos += 1;
        }
        let value = pending & mask;
        out[j] = if signed {
            from_signed(upper - value as i32)
        } else {
            value
        };
        pending >>= width;
        bits -= width;
        j += 1;
    }
}

pub(super) fn simple_bit_unpack(input: &[u8], width: usize, out: &mut Poly) {
    unpack(input, width, false, 0, out);
}

pub(super) fn bit_unpack(input: &[u8], width: usize, upper: i32, out: &mut Poly) {
    unpack(input, width, true, upper, out);
}

/// Algorithm 20. The input is the public hint of an accepted signature.
fn hint_bit_pack(p: Params, h: &Hints, out: &mut [u8]) {
    let mut count = 0;
    let mut row = 0;
    while row < p.k {
        let mut j = 0;
        while j < N {
            if h[row][j] != 0 {
                out[count] = j as u8;
                count += 1;
            }
            j += 1;
        }
        out[p.omega + row] = count as u8;
        row += 1;
    }
    while count < p.omega {
        out[count] = 0;
        count += 1;
    }
}

/// Algorithm 21, including the canonical order and zero-padding checks.
pub(super) fn hint_bit_unpack(p: Params, input: &[u8], h: &mut Hints) -> bool {
    let mut start = 0;
    let mut row = 0;
    let mut ok = true;
    while row < p.k && ok {
        let end = input[p.omega + row] as usize;
        if end < start || end > p.omega {
            ok = false;
        } else {
            ok = unpack_hint_row(input, start, end, &mut h[row]);
        }
        start = end;
        row += 1;
    }
    while start < p.omega && ok {
        ok = input[start] == 0;
        start += 1;
    }
    ok
}

fn unpack_hint_row(input: &[u8], start: usize, end: usize, row: &mut [u8; N]) -> bool {
    let mut j = start;
    while j < end {
        if j > start && input[j - 1] >= input[j] {
            return false;
        }
        row[input[j] as usize] = 1;
        j += 1;
    }
    true
}

/// Algorithm 26.
pub(super) fn sig_encode(p: Params, commitment: &[u8], z: &Vector, h: &Hints, sig: &mut [u8]) {
    crate::kpke::copy_bytes(sig, 0, commitment);
    let stride = 32 * p.z_width;
    let mut row = 0;
    while row < p.l {
        let start = p.commitment_len + row * stride;
        bit_pack(
            &z[row],
            p.z_width,
            p.gamma1 as i32,
            &mut sig[start..start + stride],
        );
        row += 1;
    }
    hint_bit_pack(p, h, &mut sig[p.commitment_len + p.l * stride..]);
}
