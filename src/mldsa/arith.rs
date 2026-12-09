//! FIPS 204 arithmetic. Polynomials in R_q and vectors in T_q both store
//! canonical residues in [0, q). The transforms change their interpretation.

use crate::primitives::ct_barrier;

pub(super) const N: usize = 256;
pub(super) const Q: u32 = 8_380_417;
pub(super) type Poly = [u32; N];

/// Conditional reduction on [0, 2q).
fn reduce_once(x: u32) -> u32 {
    let reduced = x.wrapping_sub(Q);
    let mask = ct_barrier(0u32.wrapping_sub(reduced >> 31));
    reduced.wrapping_add(mask & Q)
}

pub(super) fn add_q(x: u32, y: u32) -> u32 {
    reduce_once(x + y)
}

pub(super) fn sub_q(x: u32, y: u32) -> u32 {
    reduce_once(x + Q - y)
}

// 2^23 = q + 8191. Each fold preserves the residue modulo q.
fn fold_q(x: u64) -> u64 {
    (x & 8_388_607) + (x >> 23) * 8191
}

fn reduce_product(x: u64) -> u32 {
    // For x < 2^46, the first fold is < 2^36, the second is < 9 * 2^23
    // and the third is < 2q.
    let r = fold_q(fold_q(fold_q(x)));
    reduce_once(r as u32)
}

pub(super) fn mul_q(x: u32, y: u32) -> u32 {
    reduce_product(x as u64 * y as u64)
}

/// Lift an integer u with -q < u < q to R_q.
pub(super) fn from_signed(x: i32) -> u32 {
    reduce_once((x + Q as i32) as u32)
}

/// Centered representative of a canonical residue.
pub(super) fn centered(x: u32) -> i32 {
    x as i32 - (x > Q / 2) as i32 * Q as i32
}

/// Entrywise infinity-norm test with the strict bound used in Algorithms 7–8.
pub(super) fn outside_bound(x: u32, bound: u32) -> u32 {
    ((x >= bound) & (x <= Q - bound)) as u32
}

/// Algorithm 35, with a tie rounded toward the smaller high part.
pub(super) fn power2round(x: u32) -> (u32, u32) {
    let high = (x + 4095) >> 13;
    (high, from_signed(x as i32 - (high * 8192) as i32))
}

/// Algorithm 36. The largest rounded multiple of 2*gamma2 is q-1.
/// Its high part wraps to zero and its low part is decreased by one.
pub(super) fn decompose(x: u32, gamma2: u32) -> (u32, i32) {
    let alpha = 2 * gamma2;
    let shifted = x + gamma2 - 1;
    // Factor out powers of two from alpha. For the odd divisor d, use
    // m = ceil(2^k / d). The remaining input n satisfies n*(m*d - 2^k) < 2^k,
    // so (n*m) >> k equals floor(n/d) and the product fits in u32.
    let high = if gamma2 == 95_232 {
        ((shifted >> 11) * 2_819) >> 18 // alpha = 2^11 * 93
    } else {
        ((shifted >> 9) * 32_801) >> 25 // alpha = 2^9 * 1023
    };
    let multiple = high * alpha;
    let wrap = (multiple == Q - 1) as u32;
    (high * (1 - wrap), x as i32 - multiple as i32 - wrap as i32)
}

pub(super) fn high_bits(x: u32, gamma2: u32) -> u32 {
    decompose(x, gamma2).0
}

pub(super) fn low_bits(x: u32, gamma2: u32) -> u32 {
    from_signed(decompose(x, gamma2).1)
}

pub(super) fn make_hint(delta: u32, x: u32, gamma2: u32) -> u8 {
    (high_bits(x, gamma2) != high_bits(add_q(x, delta), gamma2)) as u8
}

pub(super) fn use_hint(hint: u8, x: u32, gamma2: u32) -> u32 {
    let (high, low) = decompose(x, gamma2);
    if hint == 0 {
        high
    } else {
        let m = if gamma2 == 95_232 { 44 } else { 16 };
        if low > 0 {
            let next = high + 1;
            next - (next == m) as u32 * m
        } else {
            high + (high == 0) as u32 * m - 1
        }
    }
}

/// zetas[m] = 1753^BitRev8(m) mod q (FIPS 204 Appendix B).
#[rustfmt::skip]
const ZETAS: [u32; N] = [
    1, 4_808_194, 3_765_607, 3_761_513, 5_178_923, 5_496_691, 5_234_739, 5_178_987,
    7_778_734, 3_542_485, 2_682_288, 2_129_892, 3_764_867, 7_375_178, 557_458, 7_159_240,
    5_010_068, 4_317_364, 2_663_378, 6_705_802, 4_855_975, 7_946_292, 676_590, 7_044_481,
    5_152_541, 1_714_295, 2_453_983, 1_460_718, 7_737_789, 4_795_319, 2_815_639, 2_283_733,
    3_602_218, 3_182_878, 2_740_543, 4_793_971, 5_269_599, 2_101_410, 3_704_823, 1_159_875,
    394_148, 928_749, 1_095_468, 4_874_037, 2_071_829, 4_361_428, 3_241_972, 2_156_050,
    3_415_069, 1_759_347, 7_562_881, 4_805_951, 3_756_790, 6_444_618, 6_663_429, 4_430_364,
    5_483_103, 3_192_354, 556_856, 3_870_317, 2_917_338, 1_853_806, 3_345_963, 1_858_416,
    3_073_009, 1_277_625, 5_744_944, 3_852_015, 4_183_372, 5_157_610, 5_258_977, 8_106_357,
    2_508_980, 2_028_118, 1_937_570, 4_564_692, 2_811_291, 5_396_636, 7_270_901, 4_158_088,
    1_528_066, 482_649, 1_148_858, 5_418_153, 7_814_814, 169_688, 2_462_444, 5_046_034,
    4_213_992, 4_892_034, 1_987_814, 5_183_169, 1_736_313, 235_407, 5_130_263, 3_258_457,
    5_801_164, 1_787_943, 5_989_328, 6_125_690, 3_482_206, 4_197_502, 7_080_401, 6_018_354,
    7_062_739, 2_461_387, 3_035_980, 621_164, 3_901_472, 7_153_756, 2_925_816, 3_374_250,
    1_356_448, 5_604_662, 2_683_270, 5_601_629, 4_912_752, 2_312_838, 7_727_142, 7_921_254,
    348_812, 8_052_569, 1_011_223, 6_026_202, 4_561_790, 6_458_164, 6_143_691, 1_744_507,
    1_753, 6_444_997, 5_720_892, 6_924_527, 2_660_408, 6_600_190, 8_321_269, 2_772_600,
    1_182_243, 87_208, 636_927, 4_415_111, 4_423_672, 6_084_020, 5_095_502, 4_663_471,
    8_352_605, 822_541, 1_009_365, 5_926_272, 6_400_920, 1_596_822, 4_423_473, 4_620_952,
    6_695_264, 4_969_849, 2_678_278, 4_611_469, 4_829_411, 635_956, 8_129_971, 5_925_040,
    4_234_153, 6_607_829, 2_192_938, 6_653_329, 2_387_513, 4_768_667, 8_111_961, 5_199_961,
    3_747_250, 2_296_099, 1_239_911, 4_541_938, 3_195_676, 2_642_980, 1_254_190, 8_368_000,
    2_998_219, 141_835, 8_291_116, 2_513_018, 7_025_525, 613_238, 7_070_156, 6_161_950,
    7_921_677, 6_458_423, 4_040_196, 4_908_348, 2_039_144, 6_500_539, 7_561_656, 6_201_452,
    6_757_063, 2_105_286, 6_006_015, 6_346_610, 586_241, 7_200_804, 527_981, 5_637_006,
    6_903_432, 1_994_046, 2_491_325, 6_987_258, 507_927, 7_192_532, 7_655_613, 6_545_891,
    5_346_675, 8_041_997, 2_647_994, 3_009_748, 5_767_564, 4_148_469, 749_577, 4_357_667,
    3_980_599, 2_569_011, 6_764_887, 1_723_229, 1_665_318, 2_028_038, 1_163_598, 5_011_144,
    3_994_671, 8_368_538, 7_009_900, 3_020_393, 3_363_542, 214_880, 545_376, 7_609_976,
    3_105_558, 7_277_073, 508_145, 7_826_699, 860_144, 3_430_436, 140_244, 6_866_265,
    6_195_333, 3_123_762, 2_358_373, 6_187_330, 5_365_997, 6_663_603, 2_926_054, 7_987_710,
    8_077_412, 3_531_229, 4_405_932, 4_606_686, 1_900_052, 7_598_542, 1_054_478, 7_648_983,
];

fn ntt_group(a: &mut Poly, start: usize, len: usize, zeta: u32) {
    let mut j = start;
    while j < start + len {
        let t = mul_q(zeta, a[j + len]);
        let x = a[j];
        a[j] = add_q(x, t);
        a[j + len] = sub_q(x, t);
        j += 1;
    }
}

/// Algorithm 41.
pub(super) fn ntt(a: &mut Poly) {
    let mut m = 0;
    let mut len = 128;
    while len > 0 {
        let mut start = 0;
        while start < N {
            m += 1;
            ntt_group(a, start, len, ZETAS[m]);
            start += 2 * len;
        }
        len /= 2;
    }
}

fn ntt_inv_group(a: &mut Poly, start: usize, len: usize, zeta: u32) {
    let mut j = start;
    while j < start + len {
        let x = a[j];
        let y = a[j + len];
        a[j] = add_q(x, y);
        a[j + len] = mul_q(zeta, sub_q(x, y));
        j += 1;
    }
}

/// Algorithm 42.
pub(super) fn ntt_inv(a: &mut Poly) {
    let mut m = N;
    let mut len = 1;
    while len < N {
        let mut start = 0;
        while start < N {
            m -= 1;
            ntt_inv_group(a, start, len, Q - ZETAS[m]);
            start += 2 * len;
        }
        len *= 2;
    }
    let mut j = 0;
    while j < N {
        a[j] = mul_q(8_347_681, a[j]); // 256^(-1) mod q
        j += 1;
    }
}

pub(super) fn product(a: &Poly, b: &Poly, out: &mut Poly) {
    let mut j = 0;
    while j < N {
        out[j] = mul_q(a[j], b[j]);
        j += 1;
    }
}

pub(super) fn add_product(a: &Poly, b: &Poly, out: &mut Poly) {
    let mut j = 0;
    while j < N {
        out[j] = add_q(out[j], mul_q(a[j], b[j]));
        j += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn decompose_matches_division_on_all_residues() {
        for gamma2 in [95_232, 261_888] {
            let alpha = 2 * gamma2;
            for x in 0..Q {
                let high = (x + gamma2 - 1) / alpha;
                let multiple = high * alpha;
                let low = x as i32 - multiple as i32;
                let expected = if multiple == Q - 1 {
                    (0, low - 1)
                } else {
                    (high, low)
                };
                assert_eq!(decompose(x, gamma2), expected, "x={x}, gamma2={gamma2}");
            }
        }
    }
}
