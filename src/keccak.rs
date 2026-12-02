//! Byte-oriented Keccak-f[1600] and sponge (FIPS 202 §§3–6).
//! Lane (x, y) occupies word x + 5*y; its low bit is z = 0.

use crate::kpke::copy_bytes;
use crate::ntt::{N, Poly};
use crate::primitives::{wipe_bytes, wipe_lanes};
use crate::sampling::rej_sample;

type State = [u64; 25];
const RC: [u64; 24] = [
    0x0000000000000001,
    0x0000000000008082,
    0x800000000000808a,
    0x8000000080008000,
    0x000000000000808b,
    0x0000000080000001,
    0x8000000080008081,
    0x8000000000008009,
    0x000000000000008a,
    0x0000000000000088,
    0x0000000080008009,
    0x000000008000000a,
    0x000000008000808b,
    0x800000000000008b,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000000080,
    0x000000000000800a,
    0x800000008000000a,
    0x8000000080008081,
    0x8000000000008080,
    0x0000000080000001,
    0x8000000080008008,
];

fn chi(a: u64, b: u64, c: u64) -> u64 {
    a ^ (!b & c)
}

#[rustfmt::skip]
fn theta(a: &State) -> [u64; 5] {
    macro_rules! parity {
        ($a:literal,$b:literal,$c:literal,$d:literal,$e:literal) => {
            a[$a] ^ a[$b] ^ a[$c] ^ a[$d] ^ a[$e]
        };
    }
    let c0 = parity!(0, 5, 10, 15, 20);
    let c1 = parity!(1, 6, 11, 16, 21);
    let c2 = parity!(2, 7, 12, 17, 22);
    let c3 = parity!(3, 8, 13, 18, 23);
    let c4 = parity!(4, 9, 14, 19, 24);
    [
        c4 ^ c1.rotate_left(1),
        c0 ^ c2.rotate_left(1),
        c1 ^ c3.rotate_left(1),
        c2 ^ c4.rotate_left(1),
        c3 ^ c0.rotate_left(1),
    ]
}

#[rustfmt::skip]
fn rho_pi(a: &State, d: &[u64; 5]) -> State {
    // Source lanes in destination order after π, rotated by Table 2.
    macro_rules! rho {
        ($i:literal, $x:literal, $r:literal) => {
            (a[$i] ^ d[$x]).rotate_left($r)
        };
    }
    [
        rho!(0, 0, 0), rho!(6, 1, 44), rho!(12, 2, 43), rho!(18, 3, 21), rho!(24, 4, 14),
        rho!(3, 3, 28), rho!(9, 4, 20), rho!(10, 0, 3), rho!(16, 1, 45), rho!(22, 2, 61),
        rho!(1, 1, 1), rho!(7, 2, 6), rho!(13, 3, 25), rho!(19, 4, 8), rho!(20, 0, 18),
        rho!(4, 4, 27), rho!(5, 0, 36), rho!(11, 1, 10), rho!(17, 2, 15), rho!(23, 3, 56),
        rho!(2, 2, 62), rho!(8, 3, 55), rho!(14, 4, 39), rho!(15, 0, 41), rho!(21, 1, 2),
    ]
}

#[rustfmt::skip]
fn chi_iota(b: &State, rc: u64) -> State {
    [
        chi(b[0], b[1], b[2]) ^ rc, chi(b[1], b[2], b[3]), chi(b[2], b[3], b[4]), chi(b[3], b[4], b[0]), chi(b[4], b[0], b[1]),
        chi(b[5], b[6], b[7]), chi(b[6], b[7], b[8]), chi(b[7], b[8], b[9]), chi(b[8], b[9], b[5]), chi(b[9], b[5], b[6]),
        chi(b[10], b[11], b[12]), chi(b[11], b[12], b[13]), chi(b[12], b[13], b[14]), chi(b[13], b[14], b[10]), chi(b[14], b[10], b[11]),
        chi(b[15], b[16], b[17]), chi(b[16], b[17], b[18]), chi(b[17], b[18], b[19]), chi(b[18], b[19], b[15]), chi(b[19], b[15], b[16]),
        chi(b[20], b[21], b[22]), chi(b[21], b[22], b[23]), chi(b[22], b[23], b[24]), chi(b[23], b[24], b[20]), chi(b[24], b[20], b[21]),
    ]
}

fn round(a: &mut State, rc: u64, d: &mut [u64; 5], b: &mut State) {
    *d = theta(a);
    *b = rho_pi(a, d);
    *a = chi_iota(b, rc);
}

fn keccak_f1600(state: &mut State) {
    // Each round fully overwrites both scratch arrays. Wipe them after the last round.
    let mut d = [0; 5];
    let mut b = [0; 25];
    let mut r = 0;
    while r < 24 {
        round(state, RC[r], &mut d, &mut b);
        r += 1;
    }
    wipe_lanes(&mut d);
    wipe_lanes(&mut b);
}

fn absorb_block(state: &mut State, block: &[u8]) {
    let mut i = 0;
    while i < block.len() {
        state[i / 8] ^= (block[i] as u64) << (8 * (i % 8));
        i += 1;
    }
    keccak_f1600(state);
}

fn absorb(state: &mut State, input: &[u8], rate: usize, delimiter: u8) {
    let mut pos = 0;
    while input.len() - pos >= rate {
        absorb_block(state, &input[pos..pos + rate]);
        pos += rate;
    }
    let mut tail = [0u8; 168];
    copy_bytes(&mut tail, 0, &input[pos..]);
    tail[input.len() - pos] = delimiter;
    tail[rate - 1] |= 0x80;
    absorb_block(state, &tail[..rate]);
    wipe_bytes(&mut tail);
}

fn squeeze_block(state: &State, out: &mut [u8]) {
    let mut i = 0;
    while i < out.len() {
        out[i] = (state[i / 8] >> (8 * (i % 8))) as u8;
        i += 1;
    }
}

fn sponge(input: &[u8], rate: usize, delimiter: u8, out: &mut [u8]) {
    let mut state = [0; 25];
    absorb(&mut state, input, rate, delimiter);
    let mut pos = 0;
    while pos < out.len() {
        if pos > 0 {
            keccak_f1600(&mut state);
        }
        let count = rate.min(out.len() - pos);
        squeeze_block(&state, &mut out[pos..pos + count]);
        pos += count;
    }
    wipe_lanes(&mut state);
}

pub(crate) fn h(input: &[u8]) -> [u8; 32] {
    let mut out = [0; 32];
    sponge(input, 136, 0x06, &mut out);
    out
}

fn sha3_512(input: &[u8]) -> [u8; 64] {
    let mut out = [0; 64];
    sponge(input, 72, 0x06, &mut out);
    out
}

pub(crate) fn g(input: &[u8]) -> ([u8; 32], [u8; 32]) {
    let mut hash = sha3_512(input);
    let mut lo = [0; 32];
    let mut hi = [0; 32];
    copy_bytes(&mut lo, 0, &hash[..32]);
    copy_bytes(&mut hi, 0, &hash[32..]);
    wipe_bytes(&mut hash);
    (lo, hi)
}

pub(crate) fn shake256(input: &[u8], out: &mut [u8]) {
    sponge(input, 136, 0x1f, out);
}

pub(crate) fn shake128(input: &[u8], out: &mut [u8]) {
    sponge(input, 168, 0x1f, out);
}

// Absorb full rate blocks, retaining the unfinished block between calls.
fn absorb_part<const RATE: usize>(
    state: &mut State,
    tail: &mut [u8; RATE],
    mut used: usize,
    input: &[u8],
) -> usize {
    let mut pos = 0;
    while pos < input.len() {
        let count = (RATE - used).min(input.len() - pos);
        copy_bytes(tail, used, &input[pos..pos + count]);
        used += count;
        pos += count;
        if used == RATE {
            absorb_block(state, tail);
            // Only the incomplete block may contribute to final padding.
            wipe_bytes(tail);
            used = 0;
        }
    }
    used
}

/// Incremental FIPS 202 SHA3-512. Memory use is independent of the message length.
#[cfg(any(feature = "alloc", test))]
pub(crate) struct Sha3State {
    state: State,
    tail: [u8; 72],
    used: usize,
}

#[cfg(any(feature = "alloc", test))]
impl Sha3State {
    pub(crate) fn new() -> Self {
        Self {
            state: [0; 25],
            tail: [0; 72],
            used: 0,
        }
    }

    pub(crate) fn update(&mut self, input: &[u8]) {
        self.used = absorb_part(&mut self.state, &mut self.tail, self.used, input);
    }

    pub(crate) fn finish(mut self) -> [u8; 64] {
        self.tail[self.used] = 6;
        self.tail[71] |= 0x80;
        absorb_block(&mut self.state, &self.tail);
        let mut out = [0; 64];
        squeeze_block(&self.state, &mut out);
        out
    }
}

#[cfg(any(feature = "alloc", test))]
impl Drop for Sha3State {
    fn drop(&mut self) {
        wipe_lanes(&mut self.state);
        wipe_bytes(&mut self.tail);
    }
}

#[cfg(any(feature = "alloc", test))]
fn hmac_pad(key: &[u8], pad: u8) -> [u8; 72] {
    let mut block = [pad; 72];
    let mut i = 0;
    while i < key.len() {
        block[i] ^= key[i];
        i += 1;
    }
    block
}

#[cfg(any(feature = "alloc", test))]
fn hmac_short(key: &[u8], message: &[u8]) -> [u8; 64] {
    let mut inner = Sha3State::new();
    let mut pad = hmac_pad(key, 0x36);
    inner.update(&pad);
    wipe_bytes(&mut pad);
    inner.update(message);
    let mut digest = inner.finish();
    let mut outer = Sha3State::new();
    let mut pad = hmac_pad(key, 0x5c);
    outer.update(&pad);
    wipe_bytes(&mut pad);
    outer.update(&digest);
    wipe_bytes(&mut digest);
    outer.finish()
}

/// RFC 2104 HMAC with the SHA3-512 rate and the full 64-byte tag.
#[cfg(any(feature = "alloc", test))]
pub(crate) fn hmac_sha3_512(key: &[u8], message: &[u8]) -> [u8; 64] {
    if key.len() > 72 {
        let mut reduced = sha3_512(key);
        let tag = hmac_short(&reduced, message);
        wipe_bytes(&mut reduced);
        tag
    } else {
        hmac_short(key, message)
    }
}

/// SHAKE256 of the concatenation, with a one-block output.
pub(crate) fn shake256_parts(prefix: &[u8], context: &[u8], message: &[u8], out: &mut [u8; 64]) {
    let mut state = [0; 25];
    let mut tail = [0; 136];
    let used = absorb_part(&mut state, &mut tail, 0, prefix);
    let used = absorb_part(&mut state, &mut tail, used, context);
    let used = absorb_part(&mut state, &mut tail, used, message);
    tail[used] = 0x1f;
    tail[135] |= 0x80;
    absorb_block(&mut state, &tail);
    squeeze_block(&state, out);
    wipe_bytes(&mut tail);
    wipe_lanes(&mut state);
}

pub(crate) fn shake256_absorb(state: &mut State, input: &[u8]) {
    absorb(state, input, 136, 0x1f);
}

pub(crate) fn shake256_read_block(state: &mut State, out: &mut [u8; 136]) {
    squeeze_block(state, out);
    keccak_f1600(state);
}

/// SHAKE256 of two fragments with a one-block output.
pub(crate) fn shake256_two_parts(prefix: &[u8], suffix: &[u8], out: &mut [u8; 32]) {
    let mut state = [0; 25];
    let mut tail = [0; 136];
    let used = absorb_part(&mut state, &mut tail, 0, prefix);
    let used = absorb_part(&mut state, &mut tail, used, suffix);
    tail[used] = 0x1f;
    tail[135] |= 0x80;
    absorb_block(&mut state, &tail);
    wipe_bytes(&mut tail);
    squeeze_block(&state, out);
    wipe_lanes(&mut state);
}

pub(crate) fn j(input: &[u8]) -> [u8; 32] {
    let mut out = [0; 32];
    shake256(input, &mut out);
    out
}

pub(crate) fn prf(seed: &[u8; 32], nonce: u8) -> [u8; 128] {
    let mut input = [0; 33];
    copy_bytes(&mut input, 0, seed);
    input[32] = nonce;
    let mut out = [0; 128];
    shake256(&input, &mut out);
    wipe_bytes(&mut input);
    out
}

pub(crate) fn shake256_96(seed: &[u8; 32]) -> [u8; 96] {
    let mut out = [0; 96];
    shake256(seed, &mut out);
    out
}

fn shake128_init(state: &mut State, input: &[u8]) {
    absorb(state, input, 168, 0x1f)
}

pub(crate) fn sample_ntt(rho: &[u8; 32], j: u8, i: u8) -> Poly {
    let mut input = [0; 34];
    copy_bytes(&mut input, 0, rho);
    input[32] = j;
    input[33] = i;
    let mut state = [0; 25];
    shake128_init(&mut state, &input);
    wipe_bytes(&mut input);
    let mut a = [0; N];
    let mut n = 0;
    loop {
        let mut block = [0; 168];
        squeeze_block(&state, &mut block);
        n = rej_sample(&mut a, n, &block);
        wipe_bytes(&mut block);
        if n == N {
            break;
        }
        keccak_f1600(&mut state);
    }
    wipe_lanes(&mut state);
    a
}

#[cfg(test)]
mod tests;
