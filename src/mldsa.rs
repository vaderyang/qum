//! Pure ML-DSA (FIPS 204), for byte messages and contexts of at most 255 bytes.
//!
//! The entry points use caller-owned buffers and work without an allocator.
//! Use key material from key generation or another trusted source. The caller
//! owns and is responsible for wiping the returned secret key and any seed
//! or randomness passed by reference.

mod arith;
mod codec;
mod sampling;

use self::arith::{
    N, Poly, add_product, add_q, high_bits, low_bits, make_hint, ntt, ntt_inv, outside_bound,
    power2round, product, sub_q, use_hint,
};
use self::codec::{
    bit_pack, bit_unpack, hint_bit_unpack, sig_encode, simple_bit_pack, simple_bit_unpack,
};
use self::sampling::{expand_a, expand_mask, expand_s, sample_in_ball};
use crate::keccak::{shake256, shake256_parts};
use crate::kpke::copy_bytes;
use crate::primitives::{declassify, wipe_bytes, wipe_dsa_poly};
#[cfg(feature = "rng")]
use crate::primitives::{random_fill, wipe32};

const MAX_K: usize = 8;
const MAX_L: usize = 7;
// Appendix C and NIST's July 2026 potential correction to its signing bound.
const SIGN_ATTEMPTS: usize = 821;
type Vector = [Poly; MAX_K];
type Matrix = [[Poly; MAX_L]; MAX_K];
type Hints = [[u8; N]; MAX_K];

/// FIPS 204 Table 1 parameter sets. Use the same set for the key and signature.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParameterSet {
    MlDsa44,
    MlDsa65,
    MlDsa87,
}

/// Failure to generate a key or signature.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// An input or output buffer has the wrong length for the parameter set.
    InvalidLength,
    /// A pure ML-DSA context exceeded 255 bytes.
    ContextTooLong,
    /// The configured random number generator failed.
    Rng,
    /// A sampler reached its FIPS 204 Appendix C limit.
    SamplingLimit,
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::InvalidLength => "invalid ML-DSA buffer length",
            Self::ContextTooLong => "ML-DSA context exceeds 255 bytes",
            Self::Rng => "system random number generator failed",
            Self::SamplingLimit => "ML-DSA sampling limit reached",
        })
    }
}

impl core::error::Error for Error {}

#[derive(Clone, Copy)]
struct Params {
    k: usize,
    l: usize,
    eta: u32,
    tau: usize,
    gamma1: u32,
    gamma2: u32,
    omega: usize,
    commitment_len: usize,
    eta_width: usize,
    z_width: usize,
    w1_width: usize,
}

impl ParameterSet {
    const fn params(self) -> Params {
        match self {
            Self::MlDsa44 => Params {
                k: 4,
                l: 4,
                eta: 2,
                tau: 39,
                gamma1: 1 << 17,
                gamma2: 95_232,
                omega: 80,
                commitment_len: 32,
                eta_width: 3,
                z_width: 18,
                w1_width: 6,
            },
            Self::MlDsa65 => Params {
                k: 6,
                l: 5,
                eta: 4,
                tau: 49,
                gamma1: 1 << 19,
                gamma2: 261_888,
                omega: 55,
                commitment_len: 48,
                eta_width: 4,
                z_width: 20,
                w1_width: 4,
            },
            Self::MlDsa87 => Params {
                k: 8,
                l: 7,
                eta: 2,
                tau: 60,
                gamma1: 1 << 19,
                gamma2: 261_888,
                omega: 75,
                commitment_len: 64,
                eta_width: 3,
                z_width: 20,
                w1_width: 4,
            },
        }
    }

    /// Encoded public key length in bytes.
    pub const fn public_key_len(self) -> usize {
        32 + 320 * self.params().k
    }

    /// Encoded secret key length in bytes.
    pub const fn secret_key_len(self) -> usize {
        let p = self.params();
        128 + 32 * ((p.k + p.l) * p.eta_width + 13 * p.k)
    }

    /// Encoded signature length in bytes.
    pub const fn signature_len(self) -> usize {
        let p = self.params();
        p.commitment_len + 32 * p.l * p.z_width + p.omega + p.k
    }
}

fn wipe_vector(v: &mut Vector) {
    let mut i = 0;
    while i < MAX_K {
        wipe_dsa_poly(&mut v[i]);
        i += 1;
    }
}

fn wipe_hints(h: &mut Hints) {
    let mut i = 0;
    while i < MAX_K {
        wipe_bytes(&mut h[i]);
        i += 1;
    }
}

fn ntt_vector(v: &mut Vector, rows: usize) {
    let mut i = 0;
    while i < rows {
        ntt(&mut v[i]);
        i += 1;
    }
}

#[inline(never)]
fn matrix_product_row(a_row: &[Poly; MAX_L], v: &Vector, cols: usize, out: &mut Poly) {
    *out = [0; N];
    let mut col = 0;
    while col < cols {
        add_product(&a_row[col], &v[col], out);
        col += 1;
    }
}

/// Algorithm 22.
fn pk_encode(p: Params, rho: &[u8], t1: &Vector, pk: &mut [u8]) {
    copy_bytes(pk, 0, rho);
    let mut i = 0;
    while i < p.k {
        let pos = 32 + 320 * i;
        simple_bit_pack(&t1[i], 10, &mut pk[pos..pos + 320]);
        i += 1;
    }
}

struct SecretPolys {
    s1: Vector,
    s2: Vector,
    t0: Vector,
}

fn wipe_secret_polys(s: &mut SecretPolys) {
    wipe_vector(&mut s.s1);
    wipe_vector(&mut s.s2);
    wipe_vector(&mut s.t0);
}

/// Algorithm 24.
fn sk_encode(p: Params, rho: &[u8], key: &[u8], tr: &[u8; 64], s: &SecretPolys, sk: &mut [u8]) {
    copy_bytes(sk, 0, rho);
    copy_bytes(sk, 32, key);
    copy_bytes(sk, 64, tr);
    let step = 32 * p.eta_width;
    let mut pos = 128;
    let mut i = 0;
    while i < p.l {
        bit_pack(
            &s.s1[i],
            p.eta_width,
            p.eta as i32,
            &mut sk[pos..pos + step],
        );
        pos += step;
        i += 1;
    }
    i = 0;
    while i < p.k {
        bit_pack(
            &s.s2[i],
            p.eta_width,
            p.eta as i32,
            &mut sk[pos..pos + step],
        );
        pos += step;
        i += 1;
    }
    i = 0;
    while i < p.k {
        bit_pack(&s.t0[i], 13, 4096, &mut sk[pos..pos + 416]);
        pos += 416;
        i += 1;
    }
}

/// Algorithm 25's polynomial fields. As specified in §7.2, the encoded key
/// must come from a trusted source.
fn sk_decode(p: Params, sk: &[u8], s: &mut SecretPolys) {
    let step = 32 * p.eta_width;
    let mut pos = 128;
    let mut i = 0;
    while i < p.l {
        bit_unpack(
            &sk[pos..pos + step],
            p.eta_width,
            p.eta as i32,
            &mut s.s1[i],
        );
        pos += step;
        i += 1;
    }
    i = 0;
    while i < p.k {
        bit_unpack(
            &sk[pos..pos + step],
            p.eta_width,
            p.eta as i32,
            &mut s.s2[i],
        );
        pos += step;
        i += 1;
    }
    i = 0;
    while i < p.k {
        bit_unpack(&sk[pos..pos + 416], 13, 4096, &mut s.t0[i]);
        pos += 416;
        i += 1;
    }
}

/// Derive a key pair from a 32-byte seed (Algorithm 6).
///
/// Use a uniformly random seed and protect it like the secret key. The
/// public and secret key buffers must have exactly the lengths for `set`.
pub fn keygen_internal(
    set: ParameterSet,
    xi: &[u8; 32],
    pk: &mut [u8],
    sk: &mut [u8],
) -> Result<(), Error> {
    if pk.len() != set.public_key_len() || sk.len() != set.secret_key_len() {
        return Err(Error::InvalidLength);
    }
    let p = set.params();
    let mut input = [0; 34];
    copy_bytes(&mut input, 0, xi);
    input[32] = p.k as u8;
    input[33] = p.l as u8;
    let mut expanded = [0; 128];
    shake256(&input, &mut expanded);
    wipe_bytes(&mut input);

    let mut a = [[[0; N]; MAX_L]; MAX_K];
    if !expand_a(p, &expanded[..32], &mut a) {
        wipe_bytes(&mut expanded);
        return Err(Error::SamplingLimit);
    }
    let mut s = SecretPolys {
        s1: [[0; N]; MAX_K],
        s2: [[0; N]; MAX_K],
        t0: [[0; N]; MAX_K],
    };
    if !expand_s(p, &expanded[32..96], &mut s.s1, &mut s.s2) {
        wipe_secret_polys(&mut s);
        wipe_bytes(&mut expanded);
        return Err(Error::SamplingLimit);
    }
    let mut s1_hat = s.s1;
    ntt_vector(&mut s1_hat, p.l);
    let mut t1 = [[0; N]; MAX_K];
    let mut row = 0;
    let mut t = [0; N];
    while row < p.k {
        matrix_product_row(&a[row], &s1_hat, p.l, &mut t);
        ntt_inv(&mut t);
        let mut j = 0;
        while j < N {
            let (high, low) = power2round(add_q(t[j], s.s2[row][j]));
            t1[row][j] = high;
            s.t0[row][j] = low;
            j += 1;
        }
        row += 1;
    }
    wipe_dsa_poly(&mut t);
    wipe_vector(&mut s1_hat);
    pk_encode(p, &expanded[..32], &t1, pk);
    let mut tr = [0; 64];
    shake256(pk, &mut tr);
    sk_encode(p, &expanded[..32], &expanded[96..], &tr, &s, sk);
    wipe_secret_polys(&mut s);
    wipe_bytes(&mut expanded);
    wipe_bytes(&mut tr);
    Ok(())
}

/// Generate a key pair with a fresh seed from the configured RNG (Algorithm 1).
#[cfg(feature = "rng")]
pub fn keygen(set: ParameterSet, pk: &mut [u8], sk: &mut [u8]) -> Result<(), Error> {
    let mut xi = [0; 32];
    let result = if random_fill(&mut xi) {
        keygen_internal(set, &xi, pk, sk)
    } else {
        Err(Error::Rng)
    };
    wipe32(&mut xi);
    result
}

fn message_hash(tr: &[u8], pure: bool, context: &[u8], message: &[u8], mu: &mut [u8; 64]) {
    let mut prefix = [0; 66];
    copy_bytes(&mut prefix, 0, tr);
    let len = if pure {
        prefix[65] = context.len() as u8;
        66
    } else {
        64
    };
    shake256_parts(&prefix[..len], context, message, mu);
    wipe_bytes(&mut prefix);
}

fn private_seed(key: &[u8], rnd: &[u8; 32], mu: &[u8; 64], seed: &mut [u8; 64]) {
    let mut input = [0; 128];
    copy_bytes(&mut input, 0, key);
    copy_bytes(&mut input, 32, rnd);
    copy_bytes(&mut input, 64, mu);
    shake256(&input, seed);
    wipe_bytes(&mut input);
}

/// Algorithm 28 and the hash of Algorithm 7 line 15.
fn commitment_hash(p: Params, mu: &[u8; 64], w1: &Vector, out: &mut [u8; 64]) {
    // Table 1 permits at most 8 * 128 bytes for the packed vector.
    let mut input = [0; 1088];
    copy_bytes(&mut input, 0, mu);
    let stride = 32 * p.w1_width;
    let mut row = 0;
    while row < p.k {
        let start = 64 + stride * row;
        simple_bit_pack(&w1[row], p.w1_width, &mut input[start..start + stride]);
        row += 1;
    }
    shake256(&input[..64 + p.k * stride], &mut out[..p.commitment_len]);
    wipe_bytes(&mut input);
}

struct Candidate {
    commitment: [u8; 64],
    z: Vector,
    h: Hints,
}

fn wipe_candidate(c: &mut Candidate) {
    wipe_bytes(&mut c.commitment);
    wipe_vector(&mut c.z);
    wipe_hints(&mut c.h);
}

fn high_bits_poly(w: &Poly, gamma2: u32, out: &mut Poly) {
    let mut j = 0;
    while j < N {
        out[j] = high_bits(w[j], gamma2);
        j += 1;
    }
}

fn norm_bad(poly: &Poly, bound: u32) -> u32 {
    let mut bad = 0;
    let mut j = 0;
    while j < N {
        bad |= outside_bound(poly[j], bound);
        j += 1;
    }
    bad
}

/// One iteration of Algorithm 7. Return [accept, exhausted]. All norm
/// checks and the hint weight contribute to the single accept bit.
fn sign_iteration(
    p: Params,
    a: &Matrix,
    s_hat: &SecretPolys,
    mu: &[u8; 64],
    seed: &[u8; 64],
    nonce: usize,
    candidate: &mut Candidate,
) -> [u8; 2] {
    expand_mask(p, seed, nonce, &mut candidate.z);
    let mut y_hat = candidate.z;
    ntt_vector(&mut y_hat, p.l);
    let mut w = [[0; N]; MAX_K];
    let mut w1 = [[0; N]; MAX_K];
    let mut row = 0;
    while row < p.k {
        matrix_product_row(&a[row], &y_hat, p.l, &mut w[row]);
        ntt_inv(&mut w[row]);
        high_bits_poly(&w[row], p.gamma2, &mut w1[row]);
        row += 1;
    }
    wipe_vector(&mut y_hat);
    commitment_hash(p, mu, &w1, &mut candidate.commitment);
    wipe_vector(&mut w1);

    let mut c = [0; N];
    let ball_ok = sample_in_ball(p.tau, &candidate.commitment[..p.commitment_len], &mut c);
    ntt(&mut c);
    let beta = p.tau as u32 * p.eta;
    let mut bad = 0;
    let mut cs = [0; N];
    row = 0;
    while row < p.l {
        product(&c, &s_hat.s1[row], &mut cs);
        ntt_inv(&mut cs);
        let mut j = 0;
        while j < N {
            let z = add_q(candidate.z[row][j], cs[j]);
            candidate.z[row][j] = z;
            bad |= outside_bound(z, p.gamma1 - beta);
            j += 1;
        }
        row += 1;
    }

    let mut ct0 = [0; N];
    let mut weight = 0;
    row = 0;
    while row < p.k {
        product(&c, &s_hat.s2[row], &mut cs);
        ntt_inv(&mut cs);
        // Compute these even when the first two norm tests fail.
        product(&c, &s_hat.t0[row], &mut ct0);
        ntt_inv(&mut ct0);
        let mut j = 0;
        while j < N {
            let r = sub_q(w[row][j], cs[j]);
            bad |= outside_bound(low_bits(r, p.gamma2), p.gamma2 - beta);
            bad |= outside_bound(ct0[j], p.gamma2);
            let hint = make_hint(sub_q(0, ct0[j]), add_q(r, ct0[j]), p.gamma2);
            candidate.h[row][j] = hint;
            weight += hint as usize;
            j += 1;
        }
        row += 1;
    }
    wipe_dsa_poly(&mut ct0);
    wipe_dsa_poly(&mut cs);
    wipe_dsa_poly(&mut c);
    wipe_vector(&mut w);
    bad |= (weight > p.omega) as u32;
    [(bad == 0) as u8 & ball_ok, 1 ^ ball_ok]
}

fn sign_loop(
    p: Params,
    a: &Matrix,
    s_hat: &SecretPolys,
    mu: &[u8; 64],
    seed: &[u8; 64],
    sig: &mut [u8],
) -> Result<(), Error> {
    let mut iteration = 0;
    let mut candidate = Candidate {
        commitment: [0; 64],
        z: [[0; N]; MAX_K],
        h: [[0; N]; MAX_K],
    };
    while iteration < SIGN_ATTEMPTS {
        let verdict = sign_iteration(p, a, s_hat, mu, seed, iteration * p.l, &mut candidate);
        declassify(&verdict);
        // Reload both verdict bits in the Memcheck build.
        #[cfg(qum_ctgrind)]
        let verdict = *core::hint::black_box(&verdict);
        if verdict[0] != 0 {
            // These rows are fully recoverable from the accepted signature.
            let mut row = 0;
            while row < p.k {
                declassify(&candidate.h[row]);
                row += 1;
            }
            #[cfg(qum_ctgrind)]
            let hints = core::hint::black_box(&candidate.h);
            #[cfg(not(qum_ctgrind))]
            let hints = &candidate.h;
            sig_encode(
                p,
                &candidate.commitment[..p.commitment_len],
                &candidate.z,
                hints,
                sig,
            );
            wipe_candidate(&mut candidate);
            return Ok(());
        }
        wipe_candidate(&mut candidate);
        if verdict[1] != 0 {
            break;
        }
        iteration += 1;
    }
    Err(Error::SamplingLimit)
}

fn sign_core(
    set: ParameterSet,
    sk: &[u8],
    message: &[u8],
    pure: bool,
    context: &[u8],
    rnd: &[u8; 32],
    sig: &mut [u8],
) -> Result<(), Error> {
    if sk.len() != set.secret_key_len() || sig.len() != set.signature_len() {
        return Err(Error::InvalidLength);
    }
    let p = set.params();
    let rho = &sk[..32];
    declassify(rho);
    let mut a = [[[0; N]; MAX_L]; MAX_K];
    if !expand_a(p, rho, &mut a) {
        return Err(Error::SamplingLimit);
    }
    let mut s = SecretPolys {
        s1: [[0; N]; MAX_K],
        s2: [[0; N]; MAX_K],
        t0: [[0; N]; MAX_K],
    };
    sk_decode(p, sk, &mut s);
    ntt_vector(&mut s.s1, p.l);
    ntt_vector(&mut s.s2, p.k);
    ntt_vector(&mut s.t0, p.k);
    let mut mu = [0; 64];
    message_hash(&sk[64..128], pure, context, message, &mut mu);
    let mut seed = [0; 64];
    private_seed(&sk[32..64], rnd, &mu, &mut seed);
    let result = sign_loop(p, &a, &s, &mu, &seed, sig);
    wipe_bytes(&mut seed);
    wipe_bytes(&mut mu);
    wipe_secret_polys(&mut s);
    result
}

/// Sign an already formatted byte message with explicit randomness (Algorithm 7).
///
/// The secret key must be from a trusted source. Use `sign` for ordinary pure
/// ML-DSA including domain separation and fresh randomness.
pub fn sign_internal(
    set: ParameterSet,
    sk: &[u8],
    message_prime: &[u8],
    rnd: &[u8; 32],
    sig: &mut [u8],
) -> Result<(), Error> {
    sign_core(set, sk, message_prime, false, &[], rnd, sig)
}

/// Sign a byte message with fresh randomness and an optional context (Algorithm 2).
/// Pass an empty slice when no context is needed. The key must be from a trusted source.
#[cfg(feature = "rng")]
pub fn sign(
    set: ParameterSet,
    sk: &[u8],
    message: &[u8],
    context: &[u8],
    sig: &mut [u8],
) -> Result<(), Error> {
    if context.len() > 255 {
        return Err(Error::ContextTooLong);
    }
    let mut rnd = [0; 32];
    let result = if random_fill(&mut rnd) {
        sign_core(set, sk, message, true, context, &rnd, sig)
    } else {
        Err(Error::Rng)
    };
    wipe32(&mut rnd);
    result
}

/// Sign using the deterministic variant of Algorithm 2, with `rnd = 0`.
/// The key must be from a trusted source.
pub fn sign_deterministic(
    set: ParameterSet,
    sk: &[u8],
    message: &[u8],
    context: &[u8],
    sig: &mut [u8],
) -> Result<(), Error> {
    if context.len() > 255 {
        return Err(Error::ContextTooLong);
    }
    sign_core(set, sk, message, true, context, &[0; 32], sig)
}

fn verify_commitment(
    p: Params,
    pk: &[u8],
    commitment: &[u8],
    mu: &[u8; 64],
    z: &mut Vector,
    h: &Hints,
) -> bool {
    let mut a = [[[0; N]; MAX_L]; MAX_K];
    if !expand_a(p, &pk[..32], &mut a) {
        return false;
    }
    let mut c = [0; N];
    if sample_in_ball(p.tau, commitment, &mut c) == 0 {
        wipe_dsa_poly(&mut c);
        return false;
    }
    ntt(&mut c);
    ntt_vector(z, p.l);
    let mut w1 = [[0; N]; MAX_K];
    let mut w = [0; N];
    let mut ct = [0; N];
    let mut row = 0;
    while row < p.k {
        let pos = 32 + 320 * row;
        simple_bit_unpack(&pk[pos..pos + 320], 10, &mut ct);
        let mut j = 0;
        while j < N {
            ct[j] <<= 13;
            j += 1;
        }
        ntt(&mut ct);
        matrix_product_row(&a[row], z, p.l, &mut w);
        j = 0;
        while j < N {
            w[j] = sub_q(w[j], arith::mul_q(ct[j], c[j]));
            j += 1;
        }
        ntt_inv(&mut w);
        j = 0;
        while j < N {
            w1[row][j] = use_hint(h[row][j], w[j], p.gamma2);
            j += 1;
        }
        row += 1;
    }
    wipe_dsa_poly(&mut c);
    wipe_dsa_poly(&mut ct);
    wipe_dsa_poly(&mut w);
    let mut expected = [0; 64];
    commitment_hash(p, mu, &w1, &mut expected);
    wipe_vector(&mut w1);
    let mut mismatch = 0;
    let mut i = 0;
    while i < p.commitment_len {
        mismatch |= expected[i] ^ commitment[i];
        i += 1;
    }
    wipe_bytes(&mut expected);
    mismatch == 0
}

fn verify_core(
    set: ParameterSet,
    pk: &[u8],
    message: &[u8],
    pure: bool,
    context: &[u8],
    sig: &[u8],
) -> bool {
    if pk.len() != set.public_key_len() || sig.len() != set.signature_len() {
        return false;
    }
    let p = set.params();
    let stride = 32 * p.z_width;
    let mut h = [[0; N]; MAX_K];
    if !hint_bit_unpack(p, &sig[p.commitment_len + p.l * stride..], &mut h) {
        wipe_hints(&mut h);
        return false;
    }
    let bound = p.gamma1 - p.eta * p.tau as u32;
    let mut z = [[0; N]; MAX_K];
    let mut bad = 0;
    let mut row = 0;
    while row < p.l {
        let pos = p.commitment_len + row * stride;
        bit_unpack(
            &sig[pos..pos + stride],
            p.z_width,
            p.gamma1 as i32,
            &mut z[row],
        );
        bad |= norm_bad(&z[row], bound);
        row += 1;
    }
    let mut valid = false;
    if bad == 0 {
        let mut tr = [0; 64];
        shake256(pk, &mut tr);
        let mut mu = [0; 64];
        message_hash(&tr, pure, context, message, &mut mu);
        wipe_bytes(&mut tr);
        valid = verify_commitment(p, pk, &sig[..p.commitment_len], &mu, &mut z, &h);
        wipe_bytes(&mut mu);
    }
    wipe_vector(&mut z);
    wipe_hints(&mut h);
    valid
}

/// Verify an already formatted byte message (Algorithm 8).
pub fn verify_internal(set: ParameterSet, pk: &[u8], message_prime: &[u8], sig: &[u8]) -> bool {
    verify_core(set, pk, message_prime, false, &[], sig)
}

/// Verify a pure ML-DSA signature (Algorithm 3). Returns false for a context
/// longer than 255 bytes or a key or signature of the wrong length.
pub fn verify(set: ParameterSet, pk: &[u8], message: &[u8], context: &[u8], sig: &[u8]) -> bool {
    context.len() <= 255 && verify_core(set, pk, message, true, context, sig)
}
