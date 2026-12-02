//! Number-theoretic transform and coefficient arithmetic for ML-KEM.
//!
//! This module is written in the Rust subset that Aeneas can translate to
//! Lean (plain `while` loops and indexing, no iterators or closures, literal
//! tables), so that its functional correctness can be proven against the
//! FIPS 203 specification; see `proofs/lean/`.

pub(crate) const N: usize = 256;
pub(crate) const Q: u32 = 3329;

pub(crate) type Poly = [u16; N];

/// ZETAS[i] = 17^BitRev7(i) mod q (FIPS 203 §4.3); 17 is a primitive 256th
/// root of unity mod q. Checked against that formula by a unit test.
pub(crate) const ZETAS: [u16; 128] = [
    1, 1729, 2580, 3289, 2642, 630, 1897, 848, 1062, 1919, 193, 797, 2786, 3260, 569, 1746, 296,
    2447, 1339, 1476, 3046, 56, 2240, 1333, 1426, 2094, 535, 2882, 2393, 2879, 1974, 821, 289, 331,
    3253, 1756, 1197, 2304, 2277, 2055, 650, 1977, 2513, 632, 2865, 33, 1320, 1915, 2319, 1435,
    807, 452, 1438, 2868, 1534, 2402, 2647, 2617, 1481, 648, 2474, 3110, 1227, 910, 17, 2761, 583,
    2649, 1637, 723, 2288, 1100, 1409, 2662, 3281, 233, 756, 2156, 3015, 3050, 1703, 1651, 2789,
    1789, 1847, 952, 1461, 2687, 939, 2308, 2437, 2388, 733, 2337, 268, 641, 1584, 2298, 2037,
    3220, 375, 2549, 2090, 1645, 1063, 319, 2773, 757, 2099, 561, 2466, 2594, 2804, 1092, 403,
    1026, 1143, 2150, 2775, 886, 1722, 1212, 1874, 1029, 2110, 2935, 885, 2154,
];

/// GAMMAS[i] = 17^(2*BitRev7(i)+1) mod q, used by base-case multiplication.
pub(crate) const GAMMAS: [u16; 128] = [
    17, 3312, 2761, 568, 583, 2746, 2649, 680, 1637, 1692, 723, 2606, 2288, 1041, 1100, 2229, 1409,
    1920, 2662, 667, 3281, 48, 233, 3096, 756, 2573, 2156, 1173, 3015, 314, 3050, 279, 1703, 1626,
    1651, 1678, 2789, 540, 1789, 1540, 1847, 1482, 952, 2377, 1461, 1868, 2687, 642, 939, 2390,
    2308, 1021, 2437, 892, 2388, 941, 733, 2596, 2337, 992, 268, 3061, 641, 2688, 1584, 1745, 2298,
    1031, 2037, 1292, 3220, 109, 375, 2954, 2549, 780, 2090, 1239, 1645, 1684, 1063, 2266, 319,
    3010, 2773, 556, 757, 2572, 2099, 1230, 561, 2768, 2466, 863, 2594, 735, 2804, 525, 1092, 2237,
    403, 2926, 1026, 2303, 1143, 2186, 2150, 1179, 2775, 554, 886, 2443, 1722, 1607, 1212, 2117,
    1874, 1455, 1029, 2300, 2110, 1219, 2935, 394, 885, 2444, 2154, 1175,
];

/// floor(a / q) for a < 2^26 using a multiply and shift instead of a hardware
/// division, which is variable-time on many CPUs (KyberSlash). Plain `% Q` is
/// only turned into a multiplication by the optimizer, not in debug builds.
#[inline]
pub(crate) fn div_q(a: u32) -> u32 {
    // M = ceil(2^48 / q)
    const M: u64 = 84_552_411_148;
    debug_assert!(a < 1 << 26);
    ((a as u64 * M) >> 48) as u32
}

/// a mod q for a < 2^26, constant time.
#[inline]
pub(crate) fn modq(a: u32) -> u16 {
    (a - div_q(a) * Q) as u16
}

/// Cooley-Tukey butterfly: (a + zeta*b, a - zeta*b) mod q.
#[inline(always)]
pub(crate) fn ct_butterfly(a: u16, b: u16, zeta: u16) -> (u16, u16) {
    let t = modq(zeta as u32 * b as u32) as u32;
    (modq(a as u32 + t), modq(a as u32 + Q - t))
}

/// Gentleman-Sande butterfly: (a + b, zeta*(b - a)) mod q.
#[inline(always)]
pub(crate) fn gs_butterfly(a: u16, b: u16, zeta: u16) -> (u16, u16) {
    let (a, b) = (a as u32, b as u32);
    (modq(a + b), modq(zeta as u32 * modq(b + Q - a) as u32))
}

/// Base-case multiplication (Algorithm 12) of (a0 + a1 X)(b0 + b1 X) mod X^2 - gamma.
#[inline(always)]
pub(crate) fn base_case(a0: u16, a1: u16, b0: u16, b1: u16, gamma: u16) -> (u16, u16) {
    let (a0, a1, b0, b1) = (a0 as u32, a1 as u32, b0 as u32, b1 as u32);
    (
        modq(a0 * b0 + modq(a1 * b1) as u32 * gamma as u32),
        modq(a0 * b1 + a1 * b0),
    )
}

/// Algorithm 9: NTT.
pub(crate) fn ntt(f: &mut Poly) {
    let mut i = 1;
    let mut len = 128;
    while len >= 2 {
        let mut start = 0;
        while start < N {
            let zeta = ZETAS[i];
            i += 1;
            let mut j = start;
            while j < start + len {
                let (x, y) = ct_butterfly(f[j], f[j + len], zeta);
                f[j] = x;
                f[j + len] = y;
                j += 1;
            }
            start += 2 * len;
        }
        len /= 2;
    }
}

/// Algorithm 10: inverse NTT.
pub(crate) fn ntt_inv(f: &mut Poly) {
    let mut i = 127;
    let mut len = 2;
    while len <= 128 {
        let mut start = 0;
        while start < N {
            let zeta = ZETAS[i];
            i -= 1;
            let mut j = start;
            while j < start + len {
                let (x, y) = gs_butterfly(f[j], f[j + len], zeta);
                f[j] = x;
                f[j + len] = y;
                j += 1;
            }
            start += 2 * len;
        }
        len *= 2;
    }
    // 3303 = 128^-1 mod q
    let mut j = 0;
    while j < N {
        f[j] = modq(f[j] as u32 * 3303);
        j += 1;
    }
}

/// Algorithm 11: multiplication in the NTT domain.
#[cfg_attr(target_arch = "x86_64", inline(always))]
pub(crate) fn multiply_ntts(f: &Poly, g: &Poly) -> Poly {
    let mut h = [0u16; N];
    let mut i = 0;
    while i < 128 {
        let (c0, c1) = base_case(f[2 * i], f[2 * i + 1], g[2 * i], g[2 * i + 1], GAMMAS[i]);
        h[2 * i] = c0;
        h[2 * i + 1] = c1;
        i += 1;
    }
    h
}

pub(crate) fn poly_add(a: &mut Poly, b: &Poly) {
    let mut i = 0;
    while i < N {
        a[i] = modq(a[i] as u32 + b[i] as u32);
        i += 1;
    }
}

pub(crate) fn poly_sub(a: &Poly, b: &Poly) -> Poly {
    let mut r = [0u16; N];
    let mut i = 0;
    while i < N {
        r[i] = modq(a[i] as u32 + Q - b[i] as u32);
        i += 1;
    }
    r
}

#[inline(never)]
pub(crate) fn multiply_ntts_dispatched(f: &Poly, g: &Poly) -> Poly {
    crate::simd::dispatch(
        #[inline(always)]
        || multiply_ntts(f, g),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn pow_mod(base: u32, exp: u32) -> u32 {
        (0..exp).fold(1, |acc, _| acc * base % Q)
    }

    fn bitrev7(i: usize) -> u32 {
        (0..7).map(|j| (((i >> j) & 1) << (6 - j)) as u32).sum()
    }

    #[test]
    fn tables_match_definition() {
        assert_eq!(
            pow_mod(17, 128),
            Q - 1,
            "17 must be a primitive 256th root of unity"
        );
        for i in 0..128 {
            assert_eq!(ZETAS[i] as u32, pow_mod(17, bitrev7(i)), "ZETAS[{i}]");
            assert_eq!(
                GAMMAS[i] as u32,
                pow_mod(17, 2 * bitrev7(i) + 1),
                "GAMMAS[{i}]"
            );
        }
    }

    #[test]
    fn dispatched_products() {
        let mut bytes = [0; 4 * N];
        getrandom::fill(&mut bytes).unwrap();
        let coeff = |i| u16::from_le_bytes([bytes[2 * i], bytes[2 * i + 1]]) % Q as u16;
        let f = std::array::from_fn(coeff);
        let g = std::array::from_fn(|i| coeff(N + i));
        assert_eq!(multiply_ntts_dispatched(&f, &g), multiply_ntts(&f, &g));
    }

    #[test]
    fn div_q_constant() {
        assert_eq!(84_552_411_148u64, (1u64 << 48).div_ceil(Q as u64));
    }
}
