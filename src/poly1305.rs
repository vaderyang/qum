//! Poly1305 for RFC 8439 §2.8. The three limbs start at bits 0, 44 and 88.
//! The AEAD authenticates only full blocks, including its zero-padded tails.
use crate::kpke::copy_bytes;
use crate::primitives::{wipe_bytes, wipe_lanes};
use crate::wide::{add128, wrapping_add128};

const MASK: u128 = (1 << 44) - 1;
const TOP_MASK: u128 = (1 << 42) - 1;
const CLAMP: u128 = 0x0ffffffc_0ffffffc_0ffffffc_0fffffff;

fn load(input: &[u8]) -> u128 {
    if let Ok(bytes) = <&[u8; 16]>::try_from(input) {
        return u128::from_le_bytes(*bytes);
    }
    let mut bytes = [0; 16];
    copy_bytes(&mut bytes, 0, input);
    let value = u128::from_le_bytes(bytes);
    wipe_bytes(&mut bytes);
    value
}

fn limbs(x: u128) -> [u64; 3] {
    [
        (x & MASK) as u64,
        ((x >> 44) & MASK) as u64,
        (x >> 88) as u64,
    ]
}

// Both the message digit and its sum with the accumulator limb fit in u64.
// Widen the sum for the full 64-by-64-bit product.
fn add_digit(limb: u64, digit: u128) -> u128 {
    (limb + digit as u64) as u128
}

fn update(h: &mut [u64; 3], r: &[u64; 3], word: u128) {
    let a = add_digit(h[0], word & MASK);
    let b = add_digit(h[1], (word >> 44) & MASK);
    let c = add_digit(h[2], (word >> 88) + (1 << 40)); // append the 129th bit
    let x = r[0] as u128;
    let y = r[1] as u128;
    let z = r[2] as u128;
    let y20 = (20 * r[1]) as u128;
    let z20 = (20 * r[2]) as u128;
    // B^3 = 4 * 2^130 = 20 (mod p). Products fit in 128 bits.
    let d0 = add128(add128(a * x, b * z20), c * y20);
    let d1 = add128(add128(add128(a * y, b * x), c * z20), d0 >> 44);
    let d2 = add128(add128(add128(a * z, b * y), c * x), d1 >> 44);
    // The limb bounds put the folded carry and the low digit together below 2^54.
    let low = (d0 & MASK) as u64 + 5 * (d2 >> 42) as u64;
    h[0] = low & MASK as u64;
    h[1] = (d1 & MASK) as u64 + (low >> 44);
    h[2] = (d2 & TOP_MASK) as u64;
}

#[cfg_attr(target_arch = "x86_64", inline(always))]
fn padded(h: &mut [u64; 3], r: &[u64; 3], input: &[u8]) {
    let mut pos = 0;
    while pos < input.len() {
        let count = 16.min(input.len() - pos);
        update(h, r, load(&input[pos..pos + count]));
        pos += count;
    }
}

fn finish(h: &[u64; 3], s: u128) -> [u8; 16] {
    let a = h[0] as u128;
    let b = h[1] as u128;
    let c = h[2] as u128;
    // h < 2p. Carrying h+5 out of bit 129 means h >= p. In the
    // low 128 bits subtraction of p is just addition of 5.
    let carry = add128(c, add128(b, add128(a, 5) >> 44) >> 44) >> 42;
    let correction = 5 & 0u128.wrapping_sub(carry);
    let low = wrapping_add128(wrapping_add128(a, b << 44), c << 88);
    wrapping_add128(wrapping_add128(low, correction), s).to_le_bytes()
}

#[cfg_attr(target_arch = "x86_64", inline(always))]
// Keep the standalone Wasm and RV32 authentication bodies visible to the release review.
#[cfg_attr(any(target_arch = "wasm32", target_arch = "riscv32"), inline(never))]
pub(crate) fn authenticate(otk: &[u8; 64], aad: &[u8], c: &[u8]) -> [u8; 16] {
    let mut r = limbs(load(&otk[..16]) & CLAMP);
    let mut h = [0; 3];
    padded(&mut h, &r, aad);
    padded(&mut h, &r, c);
    let lengths = (aad.len() as u128) | ((c.len() as u128) << 64);
    update(&mut h, &r, lengths);
    let t = finish(&h, load(&otk[16..32]));
    wipe_lanes(&mut r);
    wipe_lanes(&mut h);
    t
}
