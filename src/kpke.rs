//! K-PKE and the internal ML-KEM algorithms (FIPS 203 Algorithms 13–18),
//! shared by ML-KEM-768 and ML-KEM-1024.
//!
//! Like `ntt.rs`, this module is written in the Rust subset that Aeneas can
//! translate to Lean (plain loops and indexing). Hashes are in `keccak.rs`.

use crate::codec::{byte_decode, byte_encode, compress, decompress};
use crate::implicit_rejection::ct_select;
use crate::keccak::{g, h, j, prf, sample_ntt};
use crate::ntt::{N, Poly, multiply_ntts_dispatched, ntt, ntt_inv, poly_add, poly_sub};
use crate::primitives::{declassify, wipe_bytes, wipe_poly, wipe_polyvec, wipe32};
use crate::sampling::cbd;

pub(crate) const K: usize = 3;
/// η1 = η2 = 2 for both parameter sets.
pub(crate) const ETA: usize = 2;
pub(crate) const DU: u32 = 10;
pub(crate) const DV: u32 = 4;

pub(crate) const EK_LEN: usize = 384 * K + 32;
pub(crate) const DK_LEN: usize = 768 * K + 96;
pub(crate) const C1_LEN: usize = 32 * DU as usize * K;
pub(crate) const CT_LEN: usize = C1_LEN + 32 * DV as usize;
pub(crate) const DK_PKE_LEN: usize = 384 * K;

type PolyVec<const K: usize> = [Poly; K];
type Matrix<const K: usize> = [PolyVec<K>; K];

/// `dst[off..off + src.len()] ← src`.
pub(crate) fn copy_bytes(dst: &mut [u8], off: usize, src: &[u8]) {
    let mut k = 0;
    while k < src.len() {
        dst[off + k] = src[k];
        k += 1;
    }
}

/// `a == b`, for byte strings of equal length.
pub(crate) fn bytes_eq(a: &[u8], b: &[u8]) -> bool {
    let mut k = 0;
    while k < a.len() {
        if a[k] != b[k] {
            return false;
        }
        k += 1;
    }
    true
}

#[inline(never)]
fn compress_poly<const D: u32>(p: &mut Poly) {
    let mut k = 0;
    while k < N {
        p[k] = compress(D, p[k]);
        k += 1;
    }
}

fn decompress_poly(d: u32, p: &mut Poly) {
    let mut k = 0;
    while k < N {
        p[k] = decompress(d, p[k]);
        k += 1;
    }
}

/// Σ_i a[i] ∘ b[i] in the NTT domain.
fn dot<const K: usize>(a: &PolyVec<K>, b: &PolyVec<K>) -> Poly {
    let mut acc = [0u16; N];
    let mut i = 0;
    while i < K {
        let mut product = multiply_ntts_dispatched(&a[i], &b[i]);
        poly_add(&mut acc, &product);
        wipe_poly(&mut product);
        i += 1;
    }
    acc
}

/// Â[i][j] ← SampleNTT(ρ ‖ j ‖ i) (Algorithm 13, lines 3–7).
fn gen_matrix<const K: usize>(rho: &[u8; 32]) -> Matrix<K> {
    let mut a = [[[0u16; N]; K]; K];
    let mut i = 0;
    while i < K {
        let mut jj = 0;
        while jj < K {
            a[i][jj] = sample_ntt(rho, jj as u8, i as u8);
            jj += 1;
        }
        i += 1;
    }
    a
}

/// SamplePolyCBD_η(PRF_η(s, b)).
fn sample_cbd(s: &[u8; 32], b: u8) -> Poly {
    let mut buf = prf(s, b);
    let f = cbd(ETA, &buf);
    wipe_bytes(&mut buf);
    f
}

/// K-PKE.KeyGen (Algorithm 13).
// Stable Rust needs separate const parameters for array lengths derived from K
// and the compression widths. The two fixed-size instantiations supply them.
fn kpke_keygen<const K: usize, const EK_LEN: usize, const DK_PKE_LEN: usize>(
    d: &[u8; 32],
) -> ([u8; EK_LEN], [u8; DK_PKE_LEN]) {
    let mut gin = [0u8; 33];
    copy_bytes(&mut gin, 0, d);
    gin[32] = K as u8;
    let (rho, mut sigma) = g(&gin);
    wipe_bytes(&mut gin);
    declassify(&rho); // published in ek
    let a = gen_matrix::<K>(&rho);
    let mut s = [[0u16; N]; K];
    let mut e = [[0u16; N]; K];
    let mut i = 0;
    while i < K {
        s[i] = sample_cbd(&sigma, i as u8);
        ntt(&mut s[i]);
        i += 1;
    }
    i = 0;
    while i < K {
        e[i] = sample_cbd(&sigma, (K + i) as u8);
        ntt(&mut e[i]);
        i += 1;
    }
    wipe32(&mut sigma);

    let mut ek = [0u8; EK_LEN];
    let mut dk = [0u8; DK_PKE_LEN];
    i = 0;
    while i < K {
        let mut t = dot(&a[i], &s);
        poly_add(&mut t, &e[i]);
        byte_encode(12, &t, &mut ek[384 * i..384 * (i + 1)]);
        wipe_poly(&mut t);
        byte_encode(12, &s[i], &mut dk[384 * i..384 * (i + 1)]);
        i += 1;
    }
    copy_bytes(&mut ek, DK_PKE_LEN, &rho);
    wipe_polyvec(&mut s);
    wipe_polyvec(&mut e);
    (ek, dk)
}

/// K-PKE.Encrypt (Algorithm 14).
fn kpke_encrypt<
    const K: usize,
    const DU: u32,
    const DV: u32,
    const EK_LEN: usize,
    const DK_PKE_LEN: usize,
    const CT_LEN: usize,
>(
    ek: &[u8; EK_LEN],
    m: &[u8; 32],
    r: &[u8; 32],
) -> [u8; CT_LEN] {
    let mut t = [[0u16; N]; K];
    let mut i = 0;
    while i < K {
        t[i] = byte_decode(12, &ek[384 * i..384 * (i + 1)]);
        i += 1;
    }
    let mut rho = [0u8; 32];
    copy_bytes(&mut rho, 0, &ek[DK_PKE_LEN..EK_LEN]);
    let a = gen_matrix::<K>(&rho);

    let mut y = [[0u16; N]; K];
    i = 0;
    while i < K {
        y[i] = sample_cbd(r, i as u8);
        ntt(&mut y[i]);
        i += 1;
    }

    let u_bytes = 32 * DU as usize;
    let mut ct = [0u8; CT_LEN];
    i = 0;
    while i < K {
        // u[i] = NTT⁻¹(Σ_j Â[j][i] ∘ ŷ[j]) + e1[i]
        let mut u = [0u16; N];
        let mut jj = 0;
        while jj < K {
            let mut product = multiply_ntts_dispatched(&a[jj][i], &y[jj]);
            poly_add(&mut u, &product);
            wipe_poly(&mut product);
            jj += 1;
        }
        ntt_inv(&mut u);
        let mut e1 = sample_cbd(r, (K + i) as u8);
        poly_add(&mut u, &e1);
        wipe_poly(&mut e1);
        compress_poly::<DU>(&mut u);
        byte_encode(DU, &u, &mut ct[u_bytes * i..u_bytes * (i + 1)]);
        wipe_poly(&mut u);
        i += 1;
    }

    let mut v = dot(&t, &y);
    wipe_polyvec(&mut y);
    ntt_inv(&mut v);
    let mut e2 = sample_cbd(r, (2 * K) as u8);
    poly_add(&mut v, &e2);
    wipe_poly(&mut e2);
    let mut mu = byte_decode(1, m);
    decompress_poly(1, &mut mu);
    poly_add(&mut v, &mu);
    wipe_poly(&mut mu);
    compress_poly::<DV>(&mut v);
    byte_encode(DV, &v, &mut ct[u_bytes * K..CT_LEN]);
    wipe_poly(&mut v);
    ct
}

/// K-PKE.Decrypt (Algorithm 15).
fn kpke_decrypt<
    const K: usize,
    const DU: u32,
    const DV: u32,
    const DK_PKE_LEN: usize,
    const CT_LEN: usize,
>(
    dk: &[u8; DK_PKE_LEN],
    ct: &[u8; CT_LEN],
) -> [u8; 32] {
    let u_bytes = 32 * DU as usize;
    let mut u = [[0u16; N]; K];
    let mut i = 0;
    while i < K {
        u[i] = byte_decode(DU, &ct[u_bytes * i..u_bytes * (i + 1)]);
        decompress_poly(DU, &mut u[i]);
        ntt(&mut u[i]);
        i += 1;
    }
    let mut v = byte_decode(DV, &ct[u_bytes * K..CT_LEN]);
    decompress_poly(DV, &mut v);
    let mut s = [[0u16; N]; K];
    i = 0;
    while i < K {
        s[i] = byte_decode(12, &dk[384 * i..384 * (i + 1)]);
        i += 1;
    }
    let mut su = dot(&s, &u);
    wipe_polyvec(&mut s);
    ntt_inv(&mut su);
    let mut w = poly_sub(&v, &su);
    wipe_poly(&mut su);
    compress_poly::<1>(&mut w);
    let mut m = [0u8; 32];
    byte_encode(1, &w, &mut m);
    wipe_poly(&mut w);
    m
}

/// ML-KEM.KeyGen_internal (Algorithm 16): dk = dk_pke ‖ ek ‖ H(ek) ‖ z.
pub(crate) fn keygen_internal_for<
    const K: usize,
    const EK_LEN: usize,
    const DK_PKE_LEN: usize,
    const DK_LEN: usize,
>(
    d: &[u8; 32],
    z: &[u8; 32],
) -> ([u8; EK_LEN], [u8; DK_LEN]) {
    let (ek, mut dk_pke) = kpke_keygen::<K, EK_LEN, DK_PKE_LEN>(d);
    declassify(&ek); // the public key
    let mut dk = [0u8; DK_LEN];
    copy_bytes(&mut dk, 0, &dk_pke);
    wipe_bytes(&mut dk_pke);
    copy_bytes(&mut dk, DK_PKE_LEN, &ek);
    copy_bytes(&mut dk, DK_PKE_LEN + EK_LEN, &h(&ek));
    copy_bytes(&mut dk, DK_LEN - 32, z);
    (ek, dk)
}

/// Encapsulation key check (FIPS 203 §7.2): ByteEncode12(ByteDecode12(ek)) = ek,
/// i.e. every coefficient is below q.
pub(crate) fn check_ek<const K: usize, const EK_LEN: usize>(ek: &[u8; EK_LEN]) -> bool {
    let mut buf = [0u8; 384];
    let mut i = 0;
    while i < K {
        let chunk = &ek[384 * i..384 * (i + 1)];
        byte_encode(12, &byte_decode(12, chunk), &mut buf);
        if !bytes_eq(&buf, chunk) {
            return false;
        }
        i += 1;
    }
    true
}

/// ML-KEM.Encaps_internal (Algorithm 17), after the input check of §7.2.
/// Returns (K, c), or `None` if `ek` fails the check.
pub(crate) fn encaps_internal_for<
    const K: usize,
    const DU: u32,
    const DV: u32,
    const EK_LEN: usize,
    const DK_PKE_LEN: usize,
    const CT_LEN: usize,
>(
    ek: &[u8; EK_LEN],
    m: &[u8; 32],
) -> Option<([u8; 32], [u8; CT_LEN])> {
    if !check_ek::<K, EK_LEN>(ek) {
        return None;
    }
    let mut gin = [0u8; 64];
    copy_bytes(&mut gin, 0, m);
    copy_bytes(&mut gin, 32, &h(ek));
    let (key, mut r) = g(&gin);
    wipe_bytes(&mut gin);
    let ct = kpke_encrypt::<K, DU, DV, EK_LEN, DK_PKE_LEN, CT_LEN>(ek, m, &r);
    wipe32(&mut r);
    Some((key, ct))
}

/// ML-KEM.Decaps_internal (Algorithm 18), after the input check of §7.3
/// (H(ek) stored in dk is correct). Returns `None` if `dk` fails the check.
pub(crate) fn decaps_internal_for<
    const K: usize,
    const DU: u32,
    const DV: u32,
    const EK_LEN: usize,
    const DK_PKE_LEN: usize,
    const CT_LEN: usize,
    const DK_LEN: usize,
    const J_LEN: usize,
>(
    dk: &[u8; DK_LEN],
    ct: &[u8; CT_LEN],
) -> Option<[u8; 32]> {
    let mut dk_pke = [0u8; DK_PKE_LEN];
    let mut ek = [0u8; EK_LEN];
    let mut hh = [0u8; 32];
    let mut z = [0u8; 32];
    copy_bytes(&mut dk_pke, 0, &dk[0..DK_PKE_LEN]);
    copy_bytes(&mut ek, 0, &dk[DK_PKE_LEN..DK_PKE_LEN + EK_LEN]);
    copy_bytes(&mut hh, 0, &dk[DK_PKE_LEN + EK_LEN..DK_LEN - 32]);
    copy_bytes(&mut z, 0, &dk[DK_LEN - 32..DK_LEN]);
    if !bytes_eq(&h(&ek), &hh) {
        wipe_bytes(&mut dk_pke);
        wipe32(&mut z);
        return None;
    }

    let mut m = kpke_decrypt::<K, DU, DV, DK_PKE_LEN, CT_LEN>(&dk_pke, ct);
    wipe_bytes(&mut dk_pke);
    let mut gin = [0u8; 64];
    copy_bytes(&mut gin, 0, &m);
    copy_bytes(&mut gin, 32, &hh);
    let (mut key, mut r) = g(&gin);
    wipe_bytes(&mut gin);
    let mut jin = [0u8; J_LEN];
    copy_bytes(&mut jin, 0, &z);
    wipe32(&mut z);
    copy_bytes(&mut jin, 32, ct);
    let mut reject = j(&jin);
    wipe_bytes(&mut jin);
    let mut ct2 = kpke_encrypt::<K, DU, DV, EK_LEN, DK_PKE_LEN, CT_LEN>(&ek, &m, &r);
    wipe32(&mut m);
    wipe32(&mut r);
    let out = ct_select(&key, &reject, ct, &ct2);
    wipe_bytes(&mut ct2);
    wipe32(&mut key);
    wipe32(&mut reject);
    Some(out)
}

// The original ML-KEM-768 instantiation, also used by X-Wing.
#[inline]
pub(crate) fn keygen_internal(d: &[u8; 32], z: &[u8; 32]) -> ([u8; EK_LEN], [u8; DK_LEN]) {
    keygen_internal_for::<K, EK_LEN, DK_PKE_LEN, DK_LEN>(d, z)
}

#[inline]
pub(crate) fn encaps_internal(ek: &[u8; EK_LEN], m: &[u8; 32]) -> Option<([u8; 32], [u8; CT_LEN])> {
    encaps_internal_for::<K, DU, DV, EK_LEN, DK_PKE_LEN, CT_LEN>(ek, m)
}

#[inline]
pub(crate) fn decaps_internal(dk: &[u8; DK_LEN], ct: &[u8; CT_LEN]) -> Option<[u8; 32]> {
    decaps_internal_for::<K, DU, DV, EK_LEN, DK_PKE_LEN, CT_LEN, DK_LEN, { 32 + CT_LEN }>(dk, ct)
}
