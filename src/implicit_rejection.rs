//! Ciphertext comparison and key selection for ML-KEM implicit rejection.

#![forbid(unsafe_code)]

fn ciphertext_diff<const CT_LEN: usize>(a: &[u8; CT_LEN], b: &[u8; CT_LEN]) -> u8 {
    let mut diff = 0;
    let mut i = 0;
    while i < CT_LEN {
        diff |= a[i] ^ b[i];
        i += 1;
    }
    diff
}

/// Select `key` on ciphertext equality, or `reject` on mismatch (Algorithm 18).
#[inline(never)]
pub(crate) fn ct_select<const CT_LEN: usize>(
    key: &[u8; 32],
    reject: &[u8; 32],
    ct: &[u8; CT_LEN],
    ct2: &[u8; CT_LEN],
) -> [u8; 32] {
    let diff = ciphertext_diff(ct, ct2);
    // Subtracting one wraps only for zero. For every other byte the result
    // is below 256, so the shift and truncation give either 0xff or zero.
    let mask = ((diff as u32).wrapping_sub(1) >> 8) as u8;
    let mut out = [0; 32];
    let mut i = 0;
    while i < 32 {
        out[i] = reject[i] ^ (mask & (key[i] ^ reject[i]));
        i += 1;
    }
    out
}
