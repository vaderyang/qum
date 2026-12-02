//! Standalone salted FrodoKEM-1344-SHAKE.
//!
//! The normative target is ISO/IEC 18033-2:2006/Amd 2:2026, Clause 14.
//! The implementation uses the public transcription in
//! [draft-longa-cfrg-frodokem-03](https://www.ietf.org/archive/id/draft-longa-cfrg-frodokem-03.html).
//! A clause-by-clause check against the ISO text is still open.
//!
//! The deterministic APIs borrow all inputs, outputs and workspace. Use fresh,
//! uniformly random seeds and coins. The caller is responsible for clearing
//! borrowed secret inputs and outputs. Decapsulation expects a trusted expanded
//! key as produced by keygen and applies implicit rejection to any correctly
//! sized ciphertext.

#![allow(clippy::too_many_arguments)] // Explicit buffers in the extracted core.

use crate::Error;
use crate::keccak::{shake128, shake256, shake256_absorb, shake256_read_block, shake256_two_parts};
use crate::kpke::copy_bytes;
use crate::primitives::{ct_barrier, declassify, wipe_bytes, wipe_lanes, wipe_matrix, wipe32};

#[cfg(feature = "alloc")]
pub use crate::frodokem_alloc::decaps;
#[cfg(all(feature = "alloc", feature = "rng"))]
pub use crate::frodokem_alloc::{Encapsulation, KeyPair, encaps, keygen};

const N: usize = 1344;
const WIDTH: usize = 8;
const SEED_A_LEN: usize = 16;
const SEED_SE_LEN: usize = 64;
const SALT_LEN: usize = 64;
const C1_LEN: usize = 2 * N * WIDTH;
const C2_END: usize = C1_LEN + 2 * WIDTH * WIDTH;
const SK_PK_END: usize = SS_LEN + PK_LEN;
const SK_ST_END: usize = SK_PK_END + C1_LEN;
const RATE: usize = 136;

/// Public key length in bytes.
pub const PK_LEN: usize = SEED_A_LEN + C1_LEN;
/// Expanded secret key length in bytes.
pub const SK_LEN: usize = SK_ST_END + SS_LEN;
/// Ciphertext length in bytes, including the salt.
pub const CT_LEN: usize = C2_END + SALT_LEN;
/// Shared secret length in bytes.
pub const SS_LEN: usize = 32;
/// Length of the key-generation seed `s || seedSE || z` in bytes.
pub const SEED_LEN: usize = SS_LEN + SEED_SE_LEN + SEED_A_LEN;
/// Length of the encapsulation coins `u || salt` in bytes.
pub const COINS_LEN: usize = SS_LEN + SALT_LEN;

type Row = [u16; N];
type Rectangle = [Row; WIDTH];
type Square = [[u16; WIDTH]; WIDTH];

/// Fixed-size, reusable scratch for the deterministic entry points.
pub struct Workspace {
    secret: Rectangle,
    product: Rectangle,
    row: Row,
    row_bytes: [u8; 2 * N],
}

impl Workspace {
    /// Initialize workspace for one operation at a time.
    pub const fn new() -> Self {
        Self {
            secret: [[0; N]; WIDTH],
            product: [[0; N]; WIDTH],
            row: [0; N],
            row_bytes: [0; 2 * N],
        }
    }

    fn clear(&mut self) {
        wipe_matrix(&mut self.secret);
        wipe_matrix(&mut self.product);
        wipe_matrix(core::array::from_mut(&mut self.row));
        wipe_bytes(&mut self.row_bytes);
    }
}

impl Default for Workspace {
    fn default() -> Self {
        Self::new()
    }
}

impl Drop for Workspace {
    fn drop(&mut self) {
        self.clear();
    }
}

// All thresholds before the sentinel (draft §6.5 and Table 5).
const CDF: [u16; 6] = [9142, 23462, 30338, 32361, 32725, 32765];

#[inline(never)]
fn sample_word(random: u16) -> u16 {
    let t = random >> 1;
    let mut magnitude = 0u16;
    let mut i = 0;
    while i < CDF.len() {
        // Both operands are at most 32767. Keep the borrow as arithmetic
        // so LLVM does not lower this to secret-dependent Thumb predicates.
        let difference = ct_barrier(CDF[i].wrapping_sub(t));
        magnitude = magnitude.wrapping_add(difference >> 15);
        i += 1;
    }
    let sign = 0u16.wrapping_sub(random & 1);
    (magnitude ^ sign).wrapping_sub(sign)
}

fn join_le(low: u8, high: u8) -> u16 {
    (low as u16) | ((high as u16) << 8)
}

fn read_word<const LITTLE: bool>(bytes: &[u8], word: usize) -> u16 {
    let first = bytes[2 * word];
    let second = bytes[2 * word + 1];
    if LITTLE {
        join_le(first, second)
    } else {
        join_le(second, first)
    }
}

fn write_word<const LITTLE: bool>(bytes: &mut [u8], word: usize, value: u16) {
    let low = value as u8;
    let high = (value >> 8) as u8;
    let (first, second) = if LITTLE { (low, high) } else { (high, low) };
    bytes[2 * word] = first;
    bytes[2 * word + 1] = second;
}

#[inline(never)]
fn pack<const LITTLE: bool, const R: usize, const C: usize>(
    matrix: &[[u16; C]; R],
    bytes: &mut [u8],
) {
    let mut i = 0;
    while i < R {
        let mut j = 0;
        while j < C {
            write_word::<LITTLE>(bytes, i * C + j, matrix[i][j]);
            j += 1;
        }
        i += 1;
    }
}

#[inline(never)]
fn unpack_row<const LITTLE: bool, const C: usize>(bytes: &[u8], start: usize, row: &mut [u16; C]) {
    let mut j = 0;
    while j < C {
        row[j] = read_word::<LITTLE>(bytes, start + j);
        j += 1;
    }
}

struct Noise {
    state: [u64; 25],
    block: [u8; RATE],
    used: usize,
}

fn noise_start(domain: u8, seed_se: &[u8]) -> Noise {
    let mut input = [0; 1 + SEED_SE_LEN];
    input[0] = domain;
    copy_bytes(&mut input, 1, seed_se);
    let mut state = [0; 25];
    shake256_absorb(&mut state, &input);
    wipe_bytes(&mut input);
    Noise {
        state,
        block: [0; RATE],
        used: RATE,
    }
}

fn noise_word(noise: &mut Noise) -> u16 {
    if noise.used == RATE {
        shake256_read_block(&mut noise.state, &mut noise.block);
        noise.used = 0;
    }
    let sample = sample_word(join_le(
        noise.block[noise.used],
        noise.block[noise.used + 1],
    ));
    noise.used += 2;
    sample
}

#[inline(never)]
fn sample_matrix<const R: usize, const C: usize>(noise: &mut Noise, matrix: &mut [[u16; C]; R]) {
    let mut i = 0;
    while i < R {
        let mut j = 0;
        while j < C {
            matrix[i][j] = noise_word(noise);
            j += 1;
        }
        i += 1;
    }
}

fn noise_clear(noise: &mut Noise) {
    wipe_lanes(&mut noise.state);
    wipe_bytes(&mut noise.block);
}

#[inline(never)]
fn generate_row(seed_a: &[u8], i: usize, bytes: &mut [u8; 2 * N], row: &mut Row) {
    let mut input = [0; 2 + SEED_A_LEN];
    write_word::<true>(&mut input, 0, i as u16);
    copy_bytes(&mut input, 2, seed_a);
    shake128(&input, bytes);
    unpack_row::<true, N>(bytes, 0, row);
}

fn mac(sum: u16, a: u16, b: u16) -> u16 {
    sum.wrapping_add(a.wrapping_mul(b))
}

#[inline(never)]
fn dot_row(a: &Row, b: &Row) -> u16 {
    let mut sum = 0;
    let mut j = 0;
    while j < N {
        sum = mac(sum, a[j], b[j]);
        j += 1;
    }
    sum
}

#[inline(never)]
fn add_scaled_row<const C: usize>(out: &mut [u16; C], row: &[u16; C], factor: u16) {
    let mut j = 0;
    while j < C {
        out[j] = mac(out[j], row[j], factor);
        j += 1;
    }
}

#[inline(never)]
fn product_as(work: &mut Workspace, seed_a: &[u8], packed: &mut [u8]) {
    let mut i = 0;
    while i < N {
        generate_row(seed_a, i, &mut work.row_bytes, &mut work.row);
        let mut j = 0;
        while j < WIDTH {
            let offset = i * WIDTH + j;
            // The keygen error is sampled row-major into the same storage
            // used for E' in encapsulation. Interpret its linear order here.
            let error = work.product[offset / N][offset % N];
            let coefficient = error.wrapping_add(dot_row(&work.row, &work.secret[j]));
            write_word::<false>(packed, offset, coefficient);
            j += 1;
        }
        i += 1;
    }
}

#[inline(never)]
fn product_sa(work: &mut Workspace, seed_a: &[u8]) {
    let mut i = 0;
    while i < N {
        generate_row(seed_a, i, &mut work.row_bytes, &mut work.row);
        let mut j = 0;
        while j < WIDTH {
            add_scaled_row(&mut work.product[j], &work.row, work.secret[j][i]);
            j += 1;
        }
        i += 1;
    }
}

#[inline(never)]
fn product_sb(s: &Rectangle, packed: &[u8], product: &mut Square) {
    let mut i = 0;
    while i < N {
        let mut row = [0; WIDTH];
        unpack_row::<false, WIDTH>(packed, i * WIDTH, &mut row);
        let mut j = 0;
        while j < WIDTH {
            add_scaled_row(&mut product[j], &row, s[j][i]);
            j += 1;
        }
        i += 1;
    }
}

#[inline(never)]
fn recover_product(work: &mut Workspace, st: &[u8], ciphertext: &[u8], message: &mut Square) {
    let mut i = 0;
    while i < WIDTH {
        unpack_row::<true, N>(st, i * N, &mut work.secret[i]);
        i += 1;
    }
    i = 0;
    while i < WIDTH {
        unpack_row::<false, N>(ciphertext, i * N, &mut work.row);
        let mut j = 0;
        while j < WIDTH {
            let c = read_word::<false>(ciphertext, C1_LEN / 2 + i * WIDTH + j);
            message[i][j] = c.wrapping_sub(dot_row(&work.row, &work.secret[j]));
            j += 1;
        }
        i += 1;
    }
    wipe_matrix(&mut work.secret);
}

fn encode_nibble(value: u8) -> u16 {
    ((value & 15) as u16) << 12
}

fn decode_nibble(value: u16) -> u8 {
    ((((value as u32) + 2048) >> 12) & 15) as u8
}

#[inline(never)]
fn add_encoding(message: &[u8], product: &mut Square) {
    let mut i = 0;
    while i < WIDTH {
        let mut j = 0;
        while j < WIDTH / 2 {
            let word = message[i * (WIDTH / 2) + j];
            product[i][2 * j] = product[i][2 * j].wrapping_add(encode_nibble(word));
            product[i][2 * j + 1] = product[i][2 * j + 1].wrapping_add(encode_nibble(word >> 4));
            j += 1;
        }
        i += 1;
    }
}

#[inline(never)]
fn decode(matrix: &Square, message: &mut [u8]) {
    let mut i = 0;
    while i < WIDTH {
        let mut j = 0;
        while j < WIDTH / 2 {
            let lo = decode_nibble(matrix[i][2 * j]);
            let hi = decode_nibble(matrix[i][2 * j + 1]);
            message[i * (WIDTH / 2) + j] = lo | (hi << 4);
            j += 1;
        }
        i += 1;
    }
}

fn derive(
    work: &mut Workspace,
    prefix_and_message: &[u8; 128],
    key: &mut [u8; SS_LEN],
    c: &mut Square,
) {
    let mut expanded = [0; SEED_SE_LEN + SS_LEN];
    shake256(prefix_and_message, &mut expanded);
    let mut noise = noise_start(0x96, &expanded[..SEED_SE_LEN]);
    copy_bytes(key, 0, &expanded[SEED_SE_LEN..]);
    wipe_bytes(&mut expanded);
    sample_matrix(&mut noise, &mut work.secret);
    sample_matrix(&mut noise, &mut work.product);
    sample_matrix(&mut noise, c);
    noise_clear(&mut noise);
}

fn reencrypt(
    work: &mut Workspace,
    pk: &[u8],
    input: &mut [u8; 128],
    key: &mut [u8; SS_LEN],
    c: &mut Square,
) {
    derive(work, input, key, c);
    product_sa(work, &pk[..SEED_A_LEN]);
    product_sb(&work.secret, &pk[SEED_A_LEN..], c);
    wipe_matrix(&mut work.secret);
    add_encoding(&input[SS_LEN..2 * SS_LEN], c);
    wipe_bytes(input);
}

fn matrix_diff<const R: usize, const C: usize>(
    bytes: &[u8],
    start: usize,
    matrix: &[[u16; C]; R],
) -> u16 {
    let mut diff = 0;
    let mut i = 0;
    while i < R {
        let mut j = 0;
        while j < C {
            diff |= read_word::<false>(bytes, start + i * C + j) ^ matrix[i][j];
            j += 1;
        }
        i += 1;
    }
    diff
}

#[inline(never)]
fn select_key(
    ciphertext: &[u8],
    b: &Rectangle,
    c: &Square,
    candidate: &[u8; SS_LEN],
    fallback: &[u8],
) -> [u8; SS_LEN] {
    let diff = matrix_diff(ciphertext, 0, b) | matrix_diff(ciphertext, C1_LEN / 2, c);
    let mask = ((ct_barrier(diff) as u32).wrapping_sub(1) >> 16) as u8;
    let mut key = [0; SS_LEN];
    let mut i = 0;
    while i < SS_LEN {
        key[i] = fallback[i] ^ (mask & (candidate[i] ^ fallback[i]));
        i += 1;
    }
    key
}

/// Deterministic key generation from `s || seedSE || z` (draft §7.1.1).
///
/// Returns `InvalidKey` for a wrong output length before writing either output.
pub fn keygen_internal(
    seed: &[u8; SEED_LEN],
    pk: &mut [u8],
    sk: &mut [u8],
    work: &mut Workspace,
) -> Result<(), Error> {
    if pk.len() != PK_LEN || sk.len() != SK_LEN {
        return Err(Error::InvalidKey);
    }
    shake256(&seed[SS_LEN + SEED_SE_LEN..], &mut pk[..SEED_A_LEN]);
    declassify(&pk[..SEED_A_LEN]);
    let mut noise = noise_start(0x5f, &seed[SS_LEN..SS_LEN + SEED_SE_LEN]);
    sample_matrix(&mut noise, &mut work.secret);
    sample_matrix(&mut noise, &mut work.product);
    noise_clear(&mut noise);

    pack::<true, WIDTH, N>(&work.secret, &mut sk[SK_PK_END..SK_ST_END]);
    let (seed_a, b) = pk.split_at_mut(SEED_A_LEN);
    product_as(work, seed_a, b);
    wipe_matrix(&mut work.secret);
    wipe_matrix(&mut work.product);
    declassify(pk);

    copy_bytes(sk, 0, &seed[..SS_LEN]);
    copy_bytes(sk, SS_LEN, pk);
    shake256(pk, &mut sk[SK_ST_END..]);
    Ok(())
}

/// Deterministic encapsulation from `u || salt` (draft §7.2).
///
/// Returns `InvalidKey` for a wrong public key or ciphertext buffer length.
pub fn encaps_internal(
    pk: &[u8],
    coins: &[u8; COINS_LEN],
    ciphertext: &mut [u8],
    secret: &mut [u8; SS_LEN],
    work: &mut Workspace,
) -> Result<(), Error> {
    if pk.len() != PK_LEN || ciphertext.len() != CT_LEN {
        return Err(Error::InvalidKey);
    }
    let mut input = [0; 128];
    shake256(pk, &mut input[..SS_LEN]);
    copy_bytes(&mut input, SS_LEN, coins);
    let mut key = [0; SS_LEN];
    let mut c = [[0; WIDTH]; WIDTH];
    reencrypt(work, pk, &mut input, &mut key, &mut c);
    pack::<false, WIDTH, N>(&work.product, &mut ciphertext[..C1_LEN]);
    wipe_matrix(&mut work.product);
    pack::<false, WIDTH, WIDTH>(&c, &mut ciphertext[C1_LEN..C2_END]);
    wipe_matrix(&mut c);
    copy_bytes(ciphertext, C2_END, &coins[SS_LEN..]);
    declassify(ciphertext);
    shake256_two_parts(ciphertext, &key, secret);
    wipe32(&mut key);
    Ok(())
}

/// Deterministic decapsulation (draft §7.3).
///
/// Returns `InvalidKey` for a wrong secret key or ciphertext length. For
/// every correctly sized ciphertext, the shared-secret output is written
/// without exposing the re-encryption verdict.
pub fn decaps_internal(
    sk: &[u8],
    ciphertext: &[u8],
    secret: &mut [u8; SS_LEN],
    work: &mut Workspace,
) -> Result<(), Error> {
    if sk.len() != SK_LEN || ciphertext.len() != CT_LEN {
        return Err(Error::InvalidKey);
    }
    let mut message = [[0; WIDTH]; WIDTH];
    recover_product(work, &sk[SK_PK_END..SK_ST_END], ciphertext, &mut message);
    let mut input = [0; 128];
    copy_bytes(&mut input, 0, &sk[SK_ST_END..]);
    decode(&message, &mut input[SS_LEN..2 * SS_LEN]);
    wipe_matrix(&mut message);
    copy_bytes(&mut input, 2 * SS_LEN, &ciphertext[C2_END..]);

    let mut candidate = [0; SS_LEN];
    let mut c = [[0; WIDTH]; WIDTH];
    reencrypt(
        work,
        &sk[SS_LEN..SK_PK_END],
        &mut input,
        &mut candidate,
        &mut c,
    );
    let mut key = select_key(ciphertext, &work.product, &c, &candidate, &sk[..SS_LEN]);
    wipe_matrix(&mut work.product);
    wipe_matrix(&mut c);
    wipe32(&mut candidate);
    shake256_two_parts(ciphertext, &key, secret);
    wipe32(&mut key);
    Ok(())
}

#[cfg(all(test, feature = "alloc"))]
mod tests {
    use super::*;
    use alloc::boxed::Box;

    #[test]
    fn workspace_wipe_clears_heap_scratch_after_length_error() {
        let mut work = Box::new(Workspace::new());
        work.secret.fill([1; N]);
        work.product.fill([2; N]);
        work.row.fill(3);
        work.row_bytes.fill(4);

        let mut secret = [0; SS_LEN];
        assert!(matches!(
            decaps_internal(&[], &[], &mut secret, &mut work),
            Err(Error::InvalidKey)
        ));

        // Inspect the erasure used by Drop while the allocation is still live.
        work.clear();
        assert!(work.secret.iter().flatten().all(|&word| word == 0));
        assert!(work.product.iter().flatten().all(|&word| word == 0));
        assert!(work.row.iter().all(|&word| word == 0));
        assert!(work.row_bytes.iter().all(|&byte| byte == 0));
    }
}
