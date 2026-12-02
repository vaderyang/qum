//! Explicit carry propagation for wide arithmetic on RV32.

#[inline(always)]
#[cfg_attr(not(target_arch = "riscv32"), allow(dead_code))] // also extracted on x86-64
pub(crate) fn wrapping_add128_words(a: u128, b: u128) -> u128 {
    // Each sum fits in 33 bits, and the next word takes its 0/1 carry.
    let w0 = a as u32 as u64 + b as u32 as u64;
    let w1 = (a >> 32) as u32 as u64 + (b >> 32) as u32 as u64 + (w0 >> 32);
    let w2 = (a >> 64) as u32 as u64 + (b >> 64) as u32 as u64 + (w1 >> 32);
    let w3 = (a >> 96) as u32 as u64 + (b >> 96) as u32 as u64 + (w2 >> 32);
    // The four shifted words are disjoint, so packing has no carry.
    w0 as u32 as u128
        + ((w1 as u32 as u128) << 32)
        + ((w2 as u32 as u128) << 64)
        + ((w3 as u32 as u128) << 96)
}

#[inline(always)]
#[cfg(feature = "alloc")]
pub(crate) fn wrapping_add128(a: u128, b: u128) -> u128 {
    // LLVM's legalization of a native 128-bit add on RV32 can branch while
    // propagating a carry. Widening individual word sums emits add/sltu.
    #[cfg(target_arch = "riscv32")]
    return wrapping_add128_words(a, b);
    #[cfg(not(target_arch = "riscv32"))]
    a.wrapping_add(b)
}

#[inline(always)]
pub(crate) fn add128(a: u128, b: u128) -> u128 {
    #[cfg(target_arch = "riscv32")]
    {
        debug_assert!(a <= u128::MAX - b);
        wrapping_add128_words(a, b)
    }
    #[cfg(not(target_arch = "riscv32"))]
    {
        a + b
    }
}
