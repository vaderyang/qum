//! ChaCha20 and the IETF ChaCha20-Poly1305 construction (RFC 8439).
use crate::poly1305;
use alloc::vec::Vec;

use crate::primitives::{ct_barrier, declassify, wipe_bytes, wipe_words};

type State = [u32; 16];

#[inline(always)]
fn mix(a: u32, b: u32, c: u32, d: u32) -> (u32, u32, u32, u32) {
    let a = a.wrapping_add(b);
    let d = (d ^ a).rotate_left(16);
    let c = c.wrapping_add(d);
    let b = (b ^ c).rotate_left(12);
    let a = a.wrapping_add(b);
    let d = (d ^ a).rotate_left(8);
    let c = c.wrapping_add(d);
    let b = (b ^ c).rotate_left(7);
    (a, b, c, d)
}

#[inline(always)]
fn quarter(s: &mut State, ai: usize, bi: usize, ci: usize, di: usize) {
    let (a, b, c, d) = mix(s[ai], s[bi], s[ci], s[di]);
    s[ai] = a;
    s[bi] = b;
    s[ci] = c;
    s[di] = d;
}

fn double_round(s: &mut State) {
    quarter(s, 0, 4, 8, 12);
    quarter(s, 1, 5, 9, 13);
    quarter(s, 2, 6, 10, 14);
    quarter(s, 3, 7, 11, 15);
    quarter(s, 0, 5, 10, 15);
    quarter(s, 1, 6, 11, 12);
    quarter(s, 2, 7, 8, 13);
    quarter(s, 3, 4, 9, 14);
}

fn load32(b: &[u8], i: usize) -> u32 {
    u32::from_le_bytes([b[i], b[i + 1], b[i + 2], b[i + 3]])
}

#[rustfmt::skip]
fn initial(k: &[u8; 32], n: &[u8; 12], counter: u32) -> State {
    [0x61707865, 0x3320646e, 0x79622d32, 0x6b206574,
     load32(k, 0), load32(k, 4), load32(k, 8), load32(k, 12),
     load32(k, 16), load32(k, 20), load32(k, 24), load32(k, 28),
     counter, load32(n, 0), load32(n, 4), load32(n, 8)]
}

fn serialize(s: &State, t: &State) -> [u8; 64] {
    let mut out = [0; 64];
    let mut i = 0;
    while i < 64 {
        out[i] = (s[i / 4].wrapping_add(t[i / 4]) >> (8 * (i % 4))) as u8;
        i += 1;
    }
    out
}

fn block(k: &[u8; 32], n: &[u8; 12], counter: u32) -> [u8; 64] {
    let mut s = initial(k, n, counter);
    let mut t = s;
    let mut i = 0;
    while i < 10 {
        double_round(&mut t);
        i += 1;
    }
    let bytes = serialize(&s, &t);
    wipe_words(&mut s);
    wipe_words(&mut t);
    bytes
}

fn xor_prefix(stream: &mut [u8; 64], m: &[u8]) {
    let mut i = 0;
    while i < m.len() {
        stream[i] ^= m[i];
        i += 1;
    }
}

// Each row holds the same word of sixteen independent counter blocks.
// LLVM can vectorize each quarter round across contiguous lanes.
type Batch = [State; 16];

#[inline(always)]
fn quarter_batch(s: &mut Batch, ai: usize, bi: usize, ci: usize, di: usize) {
    let mut lane = 0;
    while lane < 16 {
        let (a, b, c, d) = mix(s[ai][lane], s[bi][lane], s[ci][lane], s[di][lane]);
        s[ai][lane] = a;
        s[bi][lane] = b;
        s[ci][lane] = c;
        s[di][lane] = d;
        lane += 1;
    }
}

#[cfg_attr(target_arch = "x86_64", inline(always))]
fn double_round_batch(s: &mut Batch) {
    quarter_batch(s, 0, 4, 8, 12);
    quarter_batch(s, 1, 5, 9, 13);
    quarter_batch(s, 2, 6, 10, 14);
    quarter_batch(s, 3, 7, 11, 15);
    quarter_batch(s, 0, 5, 10, 15);
    quarter_batch(s, 1, 6, 11, 12);
    quarter_batch(s, 2, 7, 8, 13);
    quarter_batch(s, 3, 4, 9, 14);
}

fn initial_word(base: &State, word: usize, lane: usize) -> u32 {
    if word == 12 {
        base[12].wrapping_add(lane as u32)
    } else {
        base[word]
    }
}

fn init_batch(s: &mut Batch, base: &State) {
    let mut word = 0;
    while word < 16 {
        let mut lane = 0;
        while lane < 16 {
            s[word][lane] = initial_word(base, word, lane);
            lane += 1;
        }
        word += 1;
    }
}

fn xor_word(buf: &mut [u8], start: usize, word: u32) {
    let mut j = 0;
    while j < 4 {
        buf[start + j] ^= (word >> (8 * j)) as u8;
        j += 1;
    }
}

fn xor_lane(buf: &mut [u8], base: &State, s: &Batch, lane: usize) {
    let mut i = 0;
    while i < 16 {
        let sum = initial_word(base, i, lane).wrapping_add(s[i][lane]);
        xor_word(buf, 4 * i, sum);
        i += 1;
    }
}

#[cfg_attr(target_arch = "x86_64", inline(always))]
fn xor_batch(buf: &mut [u8], base: &State, s: &mut Batch) {
    init_batch(s, base);
    let mut round = 0;
    while round < 10 {
        double_round_batch(s);
        round += 1;
    }
    let mut lane = 0;
    while lane < 16 {
        let start = lane * 64;
        xor_lane(&mut buf[start..start + 64], base, s, lane);
        lane += 1;
    }
}

#[cfg_attr(target_arch = "x86_64", inline(always))]
fn crypt_batches(k: &[u8; 32], n: &[u8; 12], buf: &mut [u8]) {
    let mut base = initial(k, n, 0);
    let mut s = [[0; 16]; 16];
    let mut pos = 0;
    while pos < buf.len() {
        base[12] = 1 + (pos / 64) as u32;
        xor_batch(&mut buf[pos..pos + 1024], &base, &mut s);
        pos += 1024;
    }
    wipe_words(&mut base);
    let mut word = 0;
    while word < 16 {
        wipe_words(&mut s[word]);
        word += 1;
    }
}

#[cfg_attr(target_arch = "x86_64", inline(always))]
fn crypt(k: &[u8; 32], n: &[u8; 12], m: &[u8]) -> Vec<u8> {
    // Reserve space for the seal tag as well, so appending it cannot reallocate.
    let mut out = Vec::with_capacity(m.len() + 16);
    let mut pos = m.len() / 1024 * 1024;
    out.extend_from_slice(&m[..pos]);
    if pos != 0 {
        crypt_batches(k, n, &mut out);
    }
    while pos < m.len() {
        // The file driver uses at most 1024 blocks per nonce.
        let counter = 1 + (pos / 64) as u32;
        let mut stream = block(k, n, counter);
        let count = 64.min(m.len() - pos);
        xor_prefix(&mut stream, &m[pos..pos + count]);
        out.extend_from_slice(&stream[..count]);
        wipe_bytes(&mut stream);
        pos += count;
    }
    out
}

fn crypt_dispatched(k: &[u8; 32], n: &[u8; 12], m: &[u8]) -> Vec<u8> {
    crate::simd::dispatch(
        #[inline(always)]
        || crypt(k, n, m),
    )
}

fn tag(k: &[u8; 32], n: &[u8; 12], aad: &[u8], c: &[u8]) -> [u8; 16] {
    let mut otk = block(k, n, 0);
    let tag = crate::simd::dispatch(
        #[inline(always)]
        || poly1305::authenticate(&otk, aad, c),
    );
    wipe_bytes(&mut otk);
    tag
}

pub(crate) fn aead_seal(k: &[u8; 32], n: &[u8; 12], aad: &[u8], m: &[u8]) -> Vec<u8> {
    let mut c = crypt_dispatched(k, n, m);
    let t = tag(k, n, aad, &c);
    c.extend_from_slice(&t);
    c
}

fn valid_tag(t: &[u8; 16], input: &[u8]) -> bool {
    let mut diff = 0u8;
    let mut i = 0;
    while i < 16 {
        diff |= t[i] ^ input[i];
        i += 1;
    }
    // Materialize the full OR before testing it for zero. If LLVM only needs
    // equality, it can replace the scan with successive early-exit compares.
    let verdict = [(ct_barrier(diff) == 0) as u8];
    declassify(&verdict);
    // Reload the byte whose shadow memory the ctgrind hook just marked public.
    #[cfg(qum_ctgrind)]
    let verdict = *core::hint::black_box(&verdict);
    verdict[0] != 0
}

pub(crate) fn aead_open(k: &[u8; 32], n: &[u8; 12], aad: &[u8], input: &[u8]) -> Option<Vec<u8>> {
    if input.len() < 16 {
        return None;
    }
    let len = input.len() - 16;
    let c = &input[..len];
    let mut t = tag(k, n, aad, c);
    let valid = valid_tag(&t, &input[len..]);
    wipe_bytes(&mut t);
    if valid {
        Some(crypt_dispatched(k, n, c))
    } else {
        None
    }
}

/// Both tag outcomes decrypt the full public-width ciphertext into private scratch.
pub(crate) fn open_masked(k: &[u8; 32], n: &[u8; 12], aad: &[u8], sealed: &[u8]) -> (Vec<u8>, u8) {
    let len = sealed.len() - 16;
    let c = &sealed[..len];
    let mut t = tag(k, n, aad, c);
    let mask = crate::envelope::eq_mask(&t, &sealed[len..]);
    wipe_bytes(&mut t);
    (crypt_dispatched(k, n, c), mask)
}

#[cfg(test)]
mod tests;
