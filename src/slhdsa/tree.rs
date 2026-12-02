//! WOTS+, XMSS, FORS and the hypertree (FIPS 205 §§4–8).

use super::Params;
use crate::keccak::shake256_parts;
use crate::kpke::{bytes_eq, copy_bytes};
use crate::primitives::{ct_barrier, wipe_bytes};

type Node = [u8; 32];
const WOTS_HASH: u32 = 0;
const WOTS_PK: u32 = 1;
const TREE: u32 = 2;
const FORS_TREE: u32 = 3;
const FORS_ROOTS: u32 = 4;
const WOTS_PRF: u32 = 5;
const FORS_PRF: u32 = 6;

#[derive(Clone, Copy)]
pub(super) struct TreeAddress {
    pub(super) layer: u32,
    pub(super) tree: u64,
}

// Algorithm 3, toByte(x, 4).
fn word_bytes(word: u32) -> [u8; 4] {
    [
        (word >> 24) as u8,
        (word >> 16) as u8,
        (word >> 8) as u8,
        word as u8,
    ]
}

// Serialize a fresh ADRS so that changing its type never preserves old
// type-specific fields. All six tree indices fit in the low 64 of 96 bits.
fn address(base: TreeAddress, kind: u32, key_pair: u32, word1: u32, word2: u32) -> [u8; 32] {
    let [l0, l1, l2, l3] = word_bytes(base.layer);
    let [th0, th1, th2, th3] = word_bytes((base.tree >> 32) as u32);
    let [tl0, tl1, tl2, tl3] = word_bytes(base.tree as u32);
    let [d0, d1, d2, d3] = word_bytes(kind);
    let [k0, k1, k2, k3] = word_bytes(key_pair);
    let [a0, a1, a2, a3] = word_bytes(word1);
    let [b0, b1, b2, b3] = word_bytes(word2);
    [
        l0, l1, l2, l3, 0, 0, 0, 0, th0, th1, th2, th3, tl0, tl1, tl2, tl3, d0, d1, d2, d3, k0, k1,
        k2, k3, a0, a1, a2, a3, b0, b1, b2, b3,
    ]
}

// Algorithm 4. Digits read consecutive b-bit windows, most significant bit
// first. The caller provides at least ceil(b * out.len() / 8) bytes.
fn base_2b(input: &[u8], b: usize, out: &mut [u32]) {
    let mut i = 0;
    while i < out.len() {
        let mut digit = 0;
        let mut j = 0;
        while j < b {
            let bit = i * b + j;
            digit = (digit << 1) | ((input[bit / 8] >> (7 - bit % 8)) & 1) as u32;
            j += 1;
        }
        out[i] = digit;
        i += 1;
    }
}

// Section 11.1 uses the same SHAKE256 input layout for PRF, F, H, and T_l.
// A Node stores n meaningful bytes and has zero padding up to 32 bytes.
fn hash_address(pk_seed: &[u8], adrs: &[u8; 32], input: &[u8]) -> Node {
    let mut digest = [0; 64];
    shake256_parts(pk_seed, adrs, input, &mut digest);
    let mut node = [0; 32];
    copy_bytes(&mut node, 0, &digest[..pk_seed.len()]);
    wipe_bytes(&mut digest);
    node
}

fn hash_pair(pk_seed: &[u8], adrs: &[u8; 32], left: &[u8], right: &[u8]) -> Node {
    let mut children = [0; 64];
    let n = pk_seed.len();
    copy_bytes(&mut children, 0, left);
    copy_bytes(&mut children, n, right);
    let out = hash_address(pk_seed, adrs, &children[..2 * n]);
    wipe_bytes(&mut children);
    out
}

// Algorithm 5. Each call performs the full 15 steps and retains only the
// updates in [start, end). During signing the chain range can depend on a
// secret-derived intermediate root, so it is used only in a byte mask.
#[inline(never)]
fn chain(
    pk_seed: &[u8],
    base: TreeAddress,
    key_pair: u32,
    chain_index: u32,
    start: u32,
    end: u32,
    value: &mut [u8],
) {
    let mut j = 0;
    while j < 15 {
        let adrs = address(base, WOTS_HASH, key_pair, chain_index, j);
        let mut next = hash_address(pk_seed, &adrs, value);
        // All three counters are at most 15, so the sign bits of the
        // wrapped differences give the two comparisons.
        let before_start = j.wrapping_sub(start) >> 31;
        let before_end = j.wrapping_sub(end) >> 31;
        let active = ((before_start ^ 1) & before_end) as u8;
        let mask = ct_barrier(0u8.wrapping_sub(active));
        let mut i = 0;
        while i < value.len() {
            value[i] = (value[i] & !mask) | (next[i] & mask);
            i += 1;
        }
        wipe_bytes(&mut next);
        j += 1;
    }
}

fn wots_digits(p: Params, message: &[u8]) -> [u32; 67] {
    let mut digits = [0; 67];
    let len1 = 2 * p.n;
    base_2b(message, 4, &mut digits[..len1]);
    let mut sum = 0;
    let mut i = 0;
    while i < len1 {
        sum += 15 - digits[i];
        i += 1;
    }
    let encoded = word_bytes(sum << 4);
    base_2b(&encoded[2..], 4, &mut digits[len1..len1 + 3]);
    digits
}

fn wots_sk(sk_seed: &[u8], pk_seed: &[u8], base: TreeAddress, key_pair: u32, i: u32) -> Node {
    hash_address(pk_seed, &address(base, WOTS_PRF, key_pair, i, 0), sk_seed)
}

// Algorithm 6.
fn wots_pk_gen(
    p: Params,
    sk_seed: &[u8],
    pk_seed: &[u8],
    base: TreeAddress,
    key_pair: u32,
) -> Node {
    let n = p.n;
    let len = p.wots_len();
    let mut endpoints = [0; 67 * 32];
    let mut i = 0;
    while i < len {
        let mut x = wots_sk(sk_seed, pk_seed, base, key_pair, i as u32);
        chain(pk_seed, base, key_pair, i as u32, 0, 15, &mut x[..n]);
        copy_bytes(&mut endpoints, i * n, &x[..n]);
        wipe_bytes(&mut x);
        i += 1;
    }
    let adrs = address(base, WOTS_PK, key_pair, 0, 0);
    hash_address(pk_seed, &adrs, &endpoints[..len * n])
}

// Algorithm 7.
fn wots_sign(
    p: Params,
    sk_seed: &[u8],
    pk_seed: &[u8],
    base: TreeAddress,
    key_pair: u32,
    message: &[u8],
    signature: &mut [u8],
) {
    let n = p.n;
    let digits = wots_digits(p, message);
    let mut i = 0;
    while i < p.wots_len() {
        let mut x = wots_sk(sk_seed, pk_seed, base, key_pair, i as u32);
        chain(pk_seed, base, key_pair, i as u32, 0, digits[i], &mut x[..n]);
        copy_bytes(signature, i * n, &x[..n]);
        wipe_bytes(&mut x);
        i += 1;
    }
}

// Algorithm 8.
fn wots_pk_from_sig(
    p: Params,
    pk_seed: &[u8],
    base: TreeAddress,
    key_pair: u32,
    message: &[u8],
    signature: &[u8],
) -> Node {
    let n = p.n;
    let len = p.wots_len();
    let digits = wots_digits(p, message);
    let mut endpoints = [0; 67 * 32];
    let mut i = 0;
    while i < len {
        let pos = i * n;
        let value = &mut endpoints[pos..pos + n];
        copy_bytes(value, 0, &signature[pos..pos + n]);
        chain(pk_seed, base, key_pair, i as u32, digits[i], 15, value);
        i += 1;
    }
    let adrs = address(base, WOTS_PK, key_pair, 0, 0);
    hash_address(pk_seed, &adrs, &endpoints[..len * n])
}

// Algorithm 9. Recursion depth is at most h', which is at most nine.
pub(super) fn xmss_node(
    p: Params,
    sk_seed: &[u8],
    pk_seed: &[u8],
    base: TreeAddress,
    i: u32,
    height: u32,
) -> Node {
    if height == 0 {
        wots_pk_gen(p, sk_seed, pk_seed, base, i)
    } else {
        let left = xmss_node(p, sk_seed, pk_seed, base, 2 * i, height - 1);
        let right = xmss_node(p, sk_seed, pk_seed, base, 2 * i + 1, height - 1);
        let adrs = address(base, TREE, 0, height, i);
        hash_pair(pk_seed, &adrs, &left[..p.n], &right[..p.n])
    }
}

// Algorithm 10.
fn xmss_sign(
    p: Params,
    sk_seed: &[u8],
    pk_seed: &[u8],
    base: TreeAddress,
    leaf: u32,
    message: &[u8],
    signature: &mut [u8],
) {
    let wots_bytes = p.wots_len() * p.n;
    wots_sign(
        p,
        sk_seed,
        pk_seed,
        base,
        leaf,
        message,
        &mut signature[..wots_bytes],
    );
    let mut j = 0;
    while j < p.h_prime {
        let node = xmss_node(p, sk_seed, pk_seed, base, (leaf >> j) ^ 1, j);
        copy_bytes(signature, wots_bytes + j as usize * p.n, &node[..p.n]);
        j += 1;
    }
}

// Recover an XMSS or FORS root from a leaf and its authentication path.
#[allow(clippy::manual_is_multiple_of)] // Extract the FIPS 205 remainder test directly.
fn auth_root(
    pk_seed: &[u8],
    base: TreeAddress,
    kind: u32,
    key_pair: u32,
    mut idx: u32,
    mut node: Node,
    auth: &[u8],
) -> Node {
    let n = pk_seed.len();
    let mut pos = 0;
    let mut height = 1;
    while pos < auth.len() {
        let adrs = address(base, kind, key_pair, height, idx >> 1);
        let sibling = &auth[pos..pos + n];
        node = if idx % 2 == 0 {
            hash_pair(pk_seed, &adrs, &node[..n], sibling)
        } else {
            hash_pair(pk_seed, &adrs, sibling, &node[..n])
        };
        idx >>= 1;
        height += 1;
        pos += n;
    }
    node
}

// Algorithm 11.
fn xmss_pk_from_sig(
    p: Params,
    pk_seed: &[u8],
    base: TreeAddress,
    leaf: u32,
    message: &[u8],
    signature: &[u8],
) -> Node {
    let wots_bytes = p.wots_len() * p.n;
    let node = wots_pk_from_sig(p, pk_seed, base, leaf, message, &signature[..wots_bytes]);
    auth_root(pk_seed, base, TREE, 0, leaf, node, &signature[wots_bytes..])
}

// Algorithm 12.
pub(super) fn ht_sign(
    p: Params,
    sk_seed: &[u8],
    pk_seed: &[u8],
    mut tree: u64,
    mut leaf: u32,
    message: &[u8],
    signature: &mut [u8],
) {
    let len = p.xmss_sig_len();
    let leaf_mask = (1 << p.h_prime) - 1;
    let mut root = [0; 32];
    copy_bytes(&mut root, 0, message);
    let mut layer = 0;
    while layer < p.d {
        let base = TreeAddress { layer, tree };
        let pos = layer as usize * len;
        let sig = &mut signature[pos..pos + len];
        xmss_sign(p, sk_seed, pk_seed, base, leaf, &root[..p.n], sig);
        if layer + 1 < p.d {
            root = xmss_pk_from_sig(p, pk_seed, base, leaf, &root[..p.n], sig);
        }
        leaf = tree as u32 & leaf_mask;
        tree >>= p.h_prime;
        layer += 1;
    }
}

// Algorithm 13.
pub(super) fn ht_verify(
    p: Params,
    pk_seed: &[u8],
    mut tree: u64,
    mut leaf: u32,
    message: &[u8],
    signature: &[u8],
    expected_root: &[u8],
) -> bool {
    let len = p.xmss_sig_len();
    let leaf_mask = (1 << p.h_prime) - 1;
    let mut root = [0; 32];
    copy_bytes(&mut root, 0, message);
    let mut layer = 0;
    while layer < p.d {
        let base = TreeAddress { layer, tree };
        let pos = layer as usize * len;
        root = xmss_pk_from_sig(
            p,
            pk_seed,
            base,
            leaf,
            &root[..p.n],
            &signature[pos..pos + len],
        );
        leaf = tree as u32 & leaf_mask;
        tree >>= p.h_prime;
        layer += 1;
    }
    bytes_eq(&root[..p.n], expected_root)
}

// Algorithm 14.
fn fors_sk_gen(sk_seed: &[u8], pk_seed: &[u8], base: TreeAddress, key_pair: u32, i: u32) -> Node {
    hash_address(pk_seed, &address(base, FORS_PRF, key_pair, 0, i), sk_seed)
}

// Algorithm 15. Recursion depth is at most a, which is at most fourteen.
fn fors_node(
    p: Params,
    sk_seed: &[u8],
    pk_seed: &[u8],
    base: TreeAddress,
    key_pair: u32,
    i: u32,
    height: u32,
) -> Node {
    let adrs = address(base, FORS_TREE, key_pair, height, i);
    if height == 0 {
        let mut sk = fors_sk_gen(sk_seed, pk_seed, base, key_pair, i);
        let node = hash_address(pk_seed, &adrs, &sk[..p.n]);
        wipe_bytes(&mut sk);
        node
    } else {
        let left = fors_node(p, sk_seed, pk_seed, base, key_pair, 2 * i, height - 1);
        let right = fors_node(p, sk_seed, pk_seed, base, key_pair, 2 * i + 1, height - 1);
        hash_pair(pk_seed, &adrs, &left[..p.n], &right[..p.n])
    }
}

// Algorithm 16.
pub(super) fn fors_sign(
    p: Params,
    sk_seed: &[u8],
    pk_seed: &[u8],
    base: TreeAddress,
    key_pair: u32,
    digest: &[u8],
    signature: &mut [u8],
) {
    let n = p.n;
    let len = (1 + p.a as usize) * n;
    let mut indices = [0; 35];
    base_2b(digest, p.a as usize, &mut indices[..p.k]);
    let mut i = 0;
    while i < p.k {
        let pos = i * len;
        let index = ((i as u32) << p.a) + indices[i];
        let mut sk = fors_sk_gen(sk_seed, pk_seed, base, key_pair, index);
        copy_bytes(signature, pos, &sk[..n]);
        wipe_bytes(&mut sk);
        let mut j = 0;
        while j < p.a {
            let sibling = (index >> j) ^ 1;
            let node = fors_node(p, sk_seed, pk_seed, base, key_pair, sibling, j);
            copy_bytes(signature, pos + (1 + j as usize) * n, &node[..n]);
            j += 1;
        }
        i += 1;
    }
}

// Algorithm 17.
pub(super) fn fors_pk_from_sig(
    p: Params,
    pk_seed: &[u8],
    base: TreeAddress,
    key_pair: u32,
    digest: &[u8],
    signature: &[u8],
) -> Node {
    let n = p.n;
    let len = (1 + p.a as usize) * n;
    let mut indices = [0; 35];
    base_2b(digest, p.a as usize, &mut indices[..p.k]);
    let mut roots = [0; 35 * 32];
    let mut i = 0;
    while i < p.k {
        let pos = i * len;
        let index = ((i as u32) << p.a) + indices[i];
        let adrs = address(base, FORS_TREE, key_pair, 0, index);
        let node = hash_address(pk_seed, &adrs, &signature[pos..pos + n]);
        let root = auth_root(
            pk_seed,
            base,
            FORS_TREE,
            key_pair,
            index,
            node,
            &signature[pos + n..pos + len],
        );
        copy_bytes(&mut roots, i * n, &root[..n]);
        i += 1;
    }
    let adrs = address(base, FORS_ROOTS, key_pair, 0, 0);
    hash_address(pk_seed, &adrs, &roots[..p.k * n])
}
