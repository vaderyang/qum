//! Unkeyed BLAKE2b (RFC 7693), with 1–64 byte output.

use crate::primitives::{wipe_bytes, wipe_lanes};

const IV: [u64; 8] = [
    0x6a09e667f3bcc908,
    0xbb67ae8584caa73b,
    0x3c6ef372fe94f82b,
    0xa54ff53a5f1d36f1,
    0x510e527fade682d1,
    0x9b05688c2b3e6c1f,
    0x1f83d9abfb41bd6b,
    0x5be0cd19137e2179,
];

const SIGMA: [[usize; 16]; 10] = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
    [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
    [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
    [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
    [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
    [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
    [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
    [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
    [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0],
];

#[inline(always)]
fn mix(v: &mut [u64; 16], a: usize, b: usize, c: usize, d: usize, x: u64, y: u64) {
    v[a] = v[a].wrapping_add(v[b]).wrapping_add(x);
    v[d] = (v[d] ^ v[a]).rotate_right(32);
    v[c] = v[c].wrapping_add(v[d]);
    v[b] = (v[b] ^ v[c]).rotate_right(24);
    v[a] = v[a].wrapping_add(v[b]).wrapping_add(y);
    v[d] = (v[d] ^ v[a]).rotate_right(16);
    v[c] = v[c].wrapping_add(v[d]);
    v[b] = (v[b] ^ v[c]).rotate_right(63);
}

fn round(v: &mut [u64; 16], m: &[u64; 16], r: usize) {
    let s = &SIGMA[r % 10];
    mix(v, 0, 4, 8, 12, m[s[0]], m[s[1]]);
    mix(v, 1, 5, 9, 13, m[s[2]], m[s[3]]);
    mix(v, 2, 6, 10, 14, m[s[4]], m[s[5]]);
    mix(v, 3, 7, 11, 15, m[s[6]], m[s[7]]);
    mix(v, 0, 5, 10, 15, m[s[8]], m[s[9]]);
    mix(v, 1, 6, 11, 12, m[s[10]], m[s[11]]);
    mix(v, 2, 7, 8, 13, m[s[12]], m[s[13]]);
    mix(v, 3, 4, 9, 14, m[s[14]], m[s[15]]);
}

#[rustfmt::skip]
fn work_vector(h: &[u64; 8], count: u128, last: bool) -> [u64; 16] {
    [
        h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7],
        IV[0], IV[1], IV[2], IV[3], IV[4] ^ count as u64, IV[5] ^ (count >> 64) as u64,
        if last { !IV[6] } else { IV[6] }, IV[7],
    ]
}

#[rustfmt::skip]
fn feed_forward(h: &[u64; 8], v: &[u64; 16]) -> [u64; 8] {
    [
        h[0] ^ v[0] ^ v[8], h[1] ^ v[1] ^ v[9], h[2] ^ v[2] ^ v[10], h[3] ^ v[3] ^ v[11],
        h[4] ^ v[4] ^ v[12], h[5] ^ v[5] ^ v[13], h[6] ^ v[6] ^ v[14], h[7] ^ v[7] ^ v[15],
    ]
}

fn compress(h: &mut [u64; 8], m: &[u64; 16], count: u128, last: bool) {
    let mut v = work_vector(h, count, last);
    let mut r = 0;
    while r < 12 {
        round(&mut v, m, r);
        r += 1;
    }
    *h = feed_forward(h, &v);
    wipe_lanes(&mut v);
}

#[inline]
#[rustfmt::skip]
fn load_word(input: &[u8], i: usize) -> u64 {
    u64::from_le_bytes([
        input[i], input[i + 1], input[i + 2], input[i + 3],
        input[i + 4], input[i + 5], input[i + 6], input[i + 7],
    ])
}

/// Read complete words from a little-endian byte encoding.
pub(crate) fn read_words(input: &[u8], out: &mut [u64]) {
    let mut i = 0;
    while i < out.len() {
        out[i] = load_word(input, 8 * i);
        i += 1;
    }
}

/// Write a prefix of the little-endian byte encoding.
pub(crate) fn write_words(words: &[u64], out: &mut [u8]) {
    let mut i = 0;
    while i < out.len() {
        out[i] = (words[i / 8] >> (8 * (i % 8))) as u8;
        i += 1;
    }
}

pub(crate) struct Hasher {
    h: [u64; 8],
    block: [u8; 128],
    used: usize,
    compressed: u128,
}

impl Hasher {
    pub(crate) fn new(out_len: usize) -> Self {
        let mut h = IV;
        h[0] ^= 0x0101_0000 ^ out_len as u64;
        Self {
            h,
            block: [0; 128],
            used: 0,
            compressed: 0,
        }
    }

    fn compress_block(&mut self, count: u128, last: bool) {
        let mut m = [0; 16];
        read_words(&self.block, &mut m);
        compress(&mut self.h, &m, count, last);
        wipe_lanes(&mut m);
    }

    fn push_byte(&mut self, byte: u8) {
        // Retain a full block until another byte establishes that it is nonfinal.
        if self.used == 128 {
            self.compressed += 128;
            self.compress_block(self.compressed, false);
            self.used = 0;
        }
        self.block[self.used] = byte;
        self.used += 1;
    }

    pub(crate) fn update(&mut self, input: &[u8]) {
        let mut i = 0;
        while i < input.len() {
            self.push_byte(input[i]);
            i += 1;
        }
    }

    /// The output length must be the same length (1–64) used in `new`.
    pub(crate) fn finish(mut self, out: &mut [u8]) {
        let mut i = self.used;
        while i < 128 {
            self.block[i] = 0;
            i += 1;
        }
        self.compress_block(self.compressed + self.used as u128, true);
        write_words(&self.h, out);
        wipe_lanes(&mut self.h);
        wipe_bytes(&mut self.block);
    }
}

/// Hash into a destination of 1–64 bytes.
pub(crate) fn hash(input: &[u8], out: &mut [u8]) {
    let mut h = Hasher::new(out.len());
    h.update(input);
    h.finish(out);
}

#[cfg(test)]
mod tests;
