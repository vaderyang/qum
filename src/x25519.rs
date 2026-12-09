//! RFC 7748 §5. Field elements are little-endian radix-2^51 limbs.
//! Products use 2^255 = 19 (mod p) before propagating carries.

use crate::primitives::{wipe_lanes, wipe32};
use crate::wide::add128;

type Fe = [u64; 5];
const B: u64 = 1 << 51;
const RADIX_MASK: u128 = (1 << 51) - 1;
const LIMB_MASK: u64 = B - 1;
const ONE: Fe = [1, 0, 0, 0, 0];

// Each input is below 2^115. After the first pass the top carry is below
// 2^65. Folding it into limb zero and carrying once leaves only limb one
// loose (below 2^51 + 2^20); the other four limbs are below 2^51.
#[inline(always)]
fn carry(a: u128, b: u128, c: u128, d: u128, e: u128) -> Fe {
    let b = add128(b, a >> 51);
    let c = add128(c, b >> 51);
    let d = add128(d, c >> 51);
    let e = add128(e, d >> 51);
    let a = add128(a & RADIX_MASK, 19 * (e >> 51));
    [
        (a & RADIX_MASK) as u64,
        add128(b & RADIX_MASK, a >> 51) as u64,
        (c & RADIX_MASK) as u64,
        (d & RADIX_MASK) as u64,
        (e & RADIX_MASK) as u64,
    ]
}

#[inline(always)]
fn add(a: &Fe, b: &Fe) -> Fe {
    carry(
        (a[0] + b[0]) as u128,
        (a[1] + b[1]) as u128,
        (a[2] + b[2]) as u128,
        (a[3] + b[3]) as u128,
        (a[4] + b[4]) as u128,
    )
}

#[inline(always)]
fn sub(a: &Fe, b: &Fe) -> Fe {
    // Add 2p limbwise so subtraction is nonnegative even for a loose limb.
    let lo = 2 * (B - 19);
    let hi = 2 * (B - 1);
    carry(
        (a[0] + lo - b[0]) as u128,
        (a[1] + hi - b[1]) as u128,
        (a[2] + hi - b[2]) as u128,
        (a[3] + hi - b[3]) as u128,
        (a[4] + hi - b[4]) as u128,
    )
}

#[inline(always)]
fn product(a: u64, b: u64) -> u128 {
    (a as u128) * (b as u128)
}

#[inline(always)]
fn mul(x: &Fe, y: &Fe) -> Fe {
    let [a, b, c, d, e] = *x;
    let [f, g, h, i, j] = *y;
    // Keep the same left-to-right grouping of the bounded products.
    macro_rules! sum {
        ($left:expr, $right:expr) => { add128($left, $right) };
        ($left:expr, $right:expr, $($rest:expr),+) => {
            sum!(add128($left, $right), $($rest),+)
        };
    }
    carry(
        sum!(
            product(a, f),
            19 * sum!(product(b, j), product(c, i), product(d, h), product(e, g))
        ),
        sum!(
            product(a, g),
            product(b, f),
            19 * sum!(product(c, j), product(d, i), product(e, h))
        ),
        sum!(
            product(a, h),
            product(b, g),
            product(c, f),
            19 * sum!(product(d, j), product(e, i))
        ),
        sum!(
            product(a, i),
            product(b, h),
            product(c, g),
            product(d, f),
            19 * product(e, j)
        ),
        sum!(
            product(a, j),
            product(b, i),
            product(c, h),
            product(d, g),
            product(e, f)
        ),
    )
}

#[inline(always)]
fn square(x: &Fe) -> Fe {
    mul(x, x)
}

fn canonical(x: &Fe) -> Fe {
    // 0 <= value(x) < 2p. Adding 19 carries out of bit 254 iff value >= p.
    let [a, b, c, d, e] = *x;
    let q = (a + 19) >> 51;
    let q = (b + q) >> 51;
    let q = (c + q) >> 51;
    let q = (d + q) >> 51;
    let q = (e + q) >> 51;
    let a = a + 19 * q;
    let b = b + (a >> 51);
    let c = c + (b >> 51);
    let d = d + (c >> 51);
    let e = e + (d >> 51);
    [
        a & LIMB_MASK,
        b & LIMB_MASK,
        c & LIMB_MASK,
        d & LIMB_MASK,
        e & LIMB_MASK,
    ]
}

fn decode(u: &[u8; 32]) -> Fe {
    let mut x = [0; 5];
    let mut i = 0;
    while i < 255 {
        let bit = (u[i / 8] >> (i % 8)) & 1;
        x[i / 51] |= (bit as u64) << (i % 51);
        i += 1;
    }
    x
}

fn encode(x: &Fe) -> [u8; 32] {
    let mut limbs = canonical(x);
    let mut u = [0; 32];
    let mut i = 0;
    while i < 255 {
        let bit = (limbs[i / 51] >> (i % 51)) & 1;
        u[i / 8] |= (bit as u8) << (i % 8);
        i += 1;
    }
    wipe_lanes(&mut limbs);
    u
}

fn cswap(a: &mut Fe, b: &mut Fe, bit: u8) {
    let mask = 0u64.wrapping_sub(bit as u64);
    let mut i = 0;
    while i < 5 {
        let delta = mask & (a[i] ^ b[i]);
        a[i] ^= delta;
        b[i] ^= delta;
        i += 1;
    }
}

// The four projective coordinates before and after one differential
// addition and doubling. Each scratch array is wiped after its last use.
fn ladder_step(x: &Fe, x2: &mut Fe, z2: &mut Fe, x3: &mut Fe, z3: &mut Fe) {
    let mut a = add(x2, z2);
    let mut b = sub(x2, z2);
    let mut aa = square(&a);
    let mut bb = square(&b);
    let mut e = sub(&aa, &bb);
    let mut c = add(x3, z3);
    let mut d = sub(x3, z3);
    let mut da = mul(&d, &a);
    let mut cb = mul(&c, &b);
    wipe_lanes(&mut a);
    wipe_lanes(&mut b);
    wipe_lanes(&mut c);
    wipe_lanes(&mut d);
    let mut sum = add(&da, &cb);
    let mut diff = sub(&da, &cb);
    wipe_lanes(&mut da);
    wipe_lanes(&mut cb);
    *x3 = square(&sum);
    wipe_lanes(&mut sum);
    let mut dd = square(&diff);
    wipe_lanes(&mut diff);
    *z3 = mul(x, &dd);
    wipe_lanes(&mut dd);
    *x2 = mul(&aa, &bb);
    wipe_lanes(&mut bb);
    let mut scaled = mul(&e, &[121665, 0, 0, 0, 0]);
    let mut t = add(&aa, &scaled);
    wipe_lanes(&mut aa);
    wipe_lanes(&mut scaled);
    *z2 = mul(&e, &t);
    wipe_lanes(&mut e);
    wipe_lanes(&mut t);
}

fn squares(x: &Fe, n: usize) -> Fe {
    let mut r = *x;
    let mut i = 0;
    while i < n {
        r = square(&r);
        i += 1;
    }
    r
}

// If x = z^(2^m-1) and y = z^(2^n-1), extend(x,n,y) = z^(2^(m+n)-1).
fn extend(x: &Fe, n: usize, y: &Fe) -> Fe {
    let mut t = squares(x, n);
    let r = mul(&t, y);
    wipe_lanes(&mut t);
    r
}

fn invert(z: &Fe) -> Fe {
    let mut z2 = square(z);
    let mut z9 = extend(&z2, 2, z);
    let mut z11 = mul(&z2, &z9);
    wipe_lanes(&mut z2);
    let mut t5 = extend(&z11, 1, &z9);
    wipe_lanes(&mut z9);
    let mut t10 = extend(&t5, 5, &t5);
    wipe_lanes(&mut t5);
    let mut t20 = extend(&t10, 10, &t10);
    let mut t40 = extend(&t20, 20, &t20);
    let mut t50 = extend(&t40, 10, &t10);
    wipe_lanes(&mut t10);
    wipe_lanes(&mut t40);
    wipe_lanes(&mut t20);
    let mut t100 = extend(&t50, 50, &t50);
    let mut t200 = extend(&t100, 100, &t100);
    wipe_lanes(&mut t100);
    let mut t250 = extend(&t200, 50, &t50);
    wipe_lanes(&mut t200);
    wipe_lanes(&mut t50);
    let inv = extend(&t250, 5, &z11); // (2^250-1)*32 + 11 = p-2
    wipe_lanes(&mut t250);
    wipe_lanes(&mut z11);
    inv
}

fn clamp(k: &mut [u8; 32]) {
    k[0] &= 248;
    k[31] = (k[31] & 127) | 64;
}

pub(crate) fn x25519(scalar: &[u8; 32], u: &[u8; 32]) -> [u8; 32] {
    let mut k = *scalar;
    clamp(&mut k);
    let mut x = decode(u);
    let mut x2 = ONE;
    let mut z2 = [0; 5];
    let mut x3 = x;
    let mut z3 = ONE;
    let mut swap = 0;
    let mut i = 255;
    while i > 0 {
        i -= 1;
        let bit = (k[i / 8] >> (i % 8)) & 1;
        cswap(&mut x2, &mut x3, swap ^ bit);
        cswap(&mut z2, &mut z3, swap ^ bit);
        swap = bit;
        ladder_step(&x, &mut x2, &mut z2, &mut x3, &mut z3);
    }
    wipe32(&mut k);
    cswap(&mut x2, &mut x3, swap);
    cswap(&mut z2, &mut z3, swap);
    wipe_lanes(&mut x);
    wipe_lanes(&mut x3);
    wipe_lanes(&mut z3);
    let mut inv = invert(&z2);
    let mut affine = mul(&x2, &inv);
    wipe_lanes(&mut x2);
    wipe_lanes(&mut z2);
    wipe_lanes(&mut inv);
    let out = encode(&affine);
    wipe_lanes(&mut affine);
    out
}

// Keep the base-point wrapper visible in the Thumb control-flow inventory.
#[cfg_attr(target_arch = "arm", inline(never))]
pub(crate) fn x25519_base(k: &[u8; 32]) -> [u8; 32] {
    let mut base = [0; 32];
    base[0] = 9;
    x25519(k, &base)
}

#[cfg(test)]
mod tests;
