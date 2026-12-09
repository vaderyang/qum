//! Argon2id over a caller-provided memory matrix and output buffer.

use crate::blake2b::{Hasher, hash, read_words, write_words};
use crate::primitives::{wipe_bytes, wipe_lanes};

pub(super) type Block = [u64; 128];

pub(super) struct Settings {
    pub passes: u32,
    pub m_cost: u32,
    pub lanes: u32,
    pub segment_len: u32,
}

pub(super) fn segment_length(m_cost: u32, lanes: u32) -> Option<u32> {
    if lanes == 0 || lanes >= (1 << 24) || m_cost < 8 * lanes {
        None
    } else {
        Some(m_cost / (4 * lanes))
    }
}

#[inline(always)]
fn blamka(a: u64, b: u64) -> u64 {
    let product = (a as u32 as u64).wrapping_mul(b as u32 as u64);
    a.wrapping_add(b)
        .wrapping_add(product.wrapping_add(product))
}

#[inline(always)]
fn mix(v: &mut [u64; 16], a: usize, b: usize, c: usize, d: usize) {
    v[a] = blamka(v[a], v[b]);
    v[d] = (v[d] ^ v[a]).rotate_right(32);
    v[c] = blamka(v[c], v[d]);
    v[b] = (v[b] ^ v[c]).rotate_right(24);
    v[a] = blamka(v[a], v[b]);
    v[d] = (v[d] ^ v[a]).rotate_right(16);
    v[c] = blamka(v[c], v[d]);
    v[b] = (v[b] ^ v[c]).rotate_right(63);
}

#[inline]
fn permute(v: &mut [u64; 16]) {
    mix(v, 0, 4, 8, 12);
    mix(v, 1, 5, 9, 13);
    mix(v, 2, 6, 10, 14);
    mix(v, 3, 7, 11, 15);
    mix(v, 0, 5, 10, 15);
    mix(v, 1, 6, 11, 12);
    mix(v, 2, 7, 8, 13);
    mix(v, 3, 4, 9, 14);
}

// Each register contains two adjacent words. A row has contiguous registers,
// while a column places successive registers 16 words apart.
#[inline]
fn permute_registers(block: &mut Block, start: usize, stride: usize) {
    let mut v = [0; 16];
    let mut i = 0;
    while i < 16 {
        v[i] = block[start + stride * (i / 2) + i % 2];
        i += 1;
    }
    permute(&mut v);
    i = 0;
    while i < 16 {
        block[start + stride * (i / 2) + i % 2] = v[i];
        i += 1;
    }
    wipe_lanes(&mut v);
}

#[inline]
fn xor_block(dst: &mut Block, src: &Block) {
    let mut i = 0;
    while i < 128 {
        dst[i] ^= src[i];
        i += 1;
    }
}

fn compress(x: &Block, y: &Block) -> Block {
    let mut r = *x;
    xor_block(&mut r, y);
    let mut z = r;
    let mut row = 0;
    while row < 8 {
        permute_registers(&mut z, 16 * row, 2);
        row += 1;
    }
    let mut col = 0;
    while col < 8 {
        permute_registers(&mut z, 2 * col, 16);
        col += 1;
    }
    xor_block(&mut z, &r);
    wipe_lanes(&mut r);
    z
}

fn update_u32(h: &mut Hasher, n: u32) {
    h.update(&n.to_le_bytes());
}

fn update_field(h: &mut Hasher, data: &[u8]) {
    update_u32(h, data.len() as u32);
    h.update(data);
}

pub(super) fn initial_hash(
    password: &[u8],
    salt: &[u8],
    secret: &[u8],
    ad: &[u8],
    settings: &Settings,
    out_len: u32,
    out: &mut [u8],
) {
    let mut h = Hasher::new(64);
    update_u32(&mut h, settings.lanes);
    update_u32(&mut h, out_len);
    update_u32(&mut h, settings.m_cost);
    update_u32(&mut h, settings.passes);
    update_u32(&mut h, 0x13);
    update_u32(&mut h, 2);
    update_field(&mut h, password);
    update_field(&mut h, salt);
    update_field(&mut h, secret);
    update_field(&mut h, ad);
    h.finish(out);
}

fn hash_prefixed(input: &[u8], len: u32, out: &mut [u8]) {
    let mut h = Hasher::new(out.len());
    update_u32(&mut h, len);
    h.update(input);
    h.finish(out);
}

fn copy_digest_prefix(out: &mut [u8], offset: usize, digest: &[u8; 64]) {
    out[offset..offset + 32].copy_from_slice(&digest[..32]);
}

fn hash_long(input: &[u8], out: &mut [u8]) {
    let len = out.len();
    if len <= 64 {
        hash_prefixed(input, len as u32, out);
    } else {
        let mut digest = [0; 64];
        hash_prefixed(input, len as u32, &mut digest);
        copy_digest_prefix(out, 0, &digest);
        let mut offset = 32;
        while len - offset > 64 {
            let mut next = [0; 64];
            hash(&digest, &mut next);
            wipe_bytes(&mut digest);
            digest = next;
            copy_digest_prefix(out, offset, &digest);
            offset += 32;
        }
        hash(&digest, &mut out[offset..]);
        wipe_bytes(&mut digest);
    }
}

fn initial_block(seed: &[u8; 72]) -> Block {
    let mut bytes = [0; 1024];
    hash_long(seed, &mut bytes);
    let mut result = [0; 128];
    read_words(&bytes, &mut result);
    wipe_bytes(&mut bytes);
    result
}

fn initialize(memory: &mut [Block], seed: &mut [u8; 72], lanes: u32, lane_len: u32) {
    let mut lane = 0;
    while lane < lanes {
        seed[68..72].copy_from_slice(&lane.to_le_bytes());
        seed[64..68].copy_from_slice(&0u32.to_le_bytes());
        let start = lane * lane_len;
        memory[start as usize] = initial_block(seed);
        seed[64..68].copy_from_slice(&1u32.to_le_bytes());
        memory[(start + 1) as usize] = initial_block(seed);
        lane += 1;
    }
    wipe_bytes(seed);
}

fn address_block(
    pass: u32,
    lane: u32,
    slice: u32,
    blocks: u32,
    passes: u32,
    counter: u32,
) -> Block {
    let mut input = [0; 128];
    input[0] = pass as u64;
    input[1] = lane as u64;
    input[2] = slice as u64;
    input[3] = blocks as u64;
    input[4] = passes as u64;
    input[5] = 2;
    input[6] = counter as u64;
    let zero = [0; 128];
    let intermediate = compress(&zero, &input);
    compress(&zero, &intermediate)
}

fn independent_word(
    addresses: &mut Block,
    lane: u32,
    slice: u32,
    blocks: u32,
    passes: u32,
    first: u32,
    i: u32,
) -> u64 {
    let offset = i % 128;
    if i == first || offset == 0 {
        // The data-independent phase only occurs in pass zero.
        *addresses = address_block(0, lane, slice, blocks, passes, 1 + i / 128);
    }
    addresses[offset as usize]
}

// Reduce x < 2*modulus for a nonzero u32 modulus. The high bit of the
// widened difference is set exactly when subtraction needs to be undone.
fn reduce_index(x: u64, modulus: u32) -> u32 {
    let reduced = x.wrapping_sub(modulus as u64);
    reduced.wrapping_add((reduced >> 63) * modulus as u64) as u32
}

fn reference_lane(rand: u64, pass: u32, slice: u32, lane: u32, lanes: u32, reciprocal: u32) -> u32 {
    if pass == 0 && slice == 0 {
        lane
    } else {
        let j2 = rand >> 32;
        // reciprocal = floor((2^32 - 1) / lanes). The quotient is at most
        // one below floor(j2 / lanes), so one conditional subtraction suffices.
        let quotient = (j2 * reciprocal as u64) >> 32;
        reduce_index(j2 - quotient * lanes as u64, lanes)
    }
}

fn reference_column(j1: u32, pass: u32, slice: u32, same_lane: bool, i: u32, s: u32) -> u32 {
    // The eligible window starts after the current segment on later passes.
    let base = if pass == 0 { slice * s } else { 3 * s };
    let area = if same_lane {
        base + i - 1
    } else if i == 0 {
        base - 1
    } else {
        base
    };
    let x = (j1 as u64 * j1 as u64) >> 32;
    let y = ((area as u64 * x) >> 32) as u32;
    let relative = area - 1 - y;
    let start = if pass == 0 || slice == 3 {
        0
    } else {
        (slice + 1) * s
    };
    reduce_index(start as u64 + relative as u64, 4 * s)
}

fn fill_segment(
    memory: &mut [Block],
    pass: u32,
    slice: u32,
    lane: u32,
    lanes: u32,
    s: u32,
    passes: u32,
) {
    let lane_len = 4 * s;
    let lane_start = lane * lane_len;
    let independent = pass == 0 && slice < 2;
    let first = if pass == 0 && slice == 0 { 2 } else { 0 };
    let reciprocal = u32::MAX / lanes; // Public lane count.
    let mut addresses = [0; 128];
    let mut i = first;
    while i < s {
        let column = slice * s + i;
        let prev_column = if column == 0 {
            lane_len - 1
        } else {
            column - 1
        };
        let prev = lane_start + prev_column;
        let rand = if independent {
            independent_word(
                &mut addresses,
                lane,
                slice,
                lanes * lane_len,
                passes,
                first,
                i,
            )
        } else {
            memory[prev as usize][0]
        };
        let ref_lane = reference_lane(rand, pass, slice, lane, lanes, reciprocal);
        let ref_column = reference_column(rand as u32, pass, slice, ref_lane == lane, i, s);
        let reference = ref_lane * lane_len + ref_column;
        let current = lane_start + column;
        let mut next = compress(&memory[prev as usize], &memory[reference as usize]);
        if pass != 0 {
            xor_block(&mut next, &memory[current as usize]);
        }
        memory[current as usize] = next;
        wipe_lanes(&mut next);
        i += 1;
    }
}

fn fill(memory: &mut [Block], passes: u32, lanes: u32, s: u32) {
    let mut pass = 0;
    while pass < passes {
        let mut slice = 0;
        while slice < 4 {
            let mut lane = 0;
            while lane < lanes {
                fill_segment(memory, pass, slice, lane, lanes, s, passes);
                lane += 1;
            }
            slice += 1;
        }
        pass += 1;
    }
}

fn finalize(memory: &[Block], lanes: u32, lane_len: u32, out: &mut [u8]) {
    let mut last = [0; 128];
    let mut lane = 0;
    while lane < lanes {
        xor_block(&mut last, &memory[((lane + 1) * lane_len - 1) as usize]);
        lane += 1;
    }
    let mut bytes = [0; 1024];
    write_words(&last, &mut bytes);
    wipe_lanes(&mut last);
    hash_long(&bytes, out);
    wipe_bytes(&mut bytes);
}

pub(super) fn derive(
    password: &[u8],
    salt: &[u8],
    secret: &[u8],
    ad: &[u8],
    settings: &Settings,
    memory: &mut [Block],
    out: &mut [u8],
) {
    let mut seed = [0; 72];
    initial_hash(
        password,
        salt,
        secret,
        ad,
        settings,
        out.len() as u32,
        &mut seed[..64],
    );
    initialize(memory, &mut seed, settings.lanes, 4 * settings.segment_len);
    fill(
        memory,
        settings.passes,
        settings.lanes,
        settings.segment_len,
    );
    finalize(memory, settings.lanes, 4 * settings.segment_len, out);

    let mut i = 0;
    while i < memory.len() {
        wipe_lanes(&mut memory[i]);
        i += 1;
    }
}
