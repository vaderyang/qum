//! ML-KEM-768 (FIPS 203), implemented directly from the specification.
//!
//! Security level: NIST category 3 (roughly AES-192 against quantum and
//! classical attackers). The hardness assumption is Module-LWE, for which no
//! efficient quantum algorithm is known (Shor's algorithm does not apply).
//!
//! The algorithms themselves are in `kpke.rs` (verified in Lean); this module
//! is the public interface, with optional randomness from the configured system backend.

use crate::Error;
use crate::kpke;
#[cfg(feature = "rng")]
use crate::primitives::{random_fill, wipe_bytes, wipe32};

/// Encapsulation (public) key length in bytes.
pub const EK_LEN: usize = kpke::EK_LEN;
/// Decapsulation (secret) key length in bytes.
pub const DK_LEN: usize = kpke::DK_LEN;
/// Ciphertext length in bytes.
pub const CT_LEN: usize = kpke::CT_LEN;
/// Shared secret length in bytes.
pub const SS_LEN: usize = 32;

/// Deterministic key generation (Algorithm 16). `d` and `z` must be secret
/// and uniformly random.
pub fn keygen_internal(d: &[u8; 32], z: &[u8; 32]) -> ([u8; EK_LEN], [u8; DK_LEN]) {
    kpke::keygen_internal(d, z)
}

/// Key generation using the configured system RNG (Algorithm 19).
#[cfg(feature = "rng")]
pub fn keygen() -> Result<([u8; EK_LEN], [u8; DK_LEN]), Error> {
    let mut seed = [0u8; 64];
    if !random_fill(&mut seed) {
        wipe_bytes(&mut seed);
        return Err(Error::Rng);
    }
    let mut d = [0u8; 32];
    let mut z = [0u8; 32];
    kpke::copy_bytes(&mut d, 0, &seed[0..32]);
    kpke::copy_bytes(&mut z, 0, &seed[32..64]);
    wipe_bytes(&mut seed);
    let out = kpke::keygen_internal(&d, &z);
    wipe32(&mut d);
    wipe32(&mut z);
    Ok(out)
}

/// Deterministic encapsulation (Algorithm 17, with the input check of §7.2).
/// `m` must be secret and uniformly random. Fails with `InvalidKey` if `ek`
/// does not pass the check.
pub fn encaps_internal(
    ek: &[u8; EK_LEN],
    m: &[u8; 32],
) -> Result<([u8; SS_LEN], [u8; CT_LEN]), Error> {
    match kpke::encaps_internal(ek, m) {
        None => Err(Error::InvalidKey),
        Some(out) => Ok(out),
    }
}

/// Encapsulation using the configured system RNG (Algorithm 20).
/// Returns (shared secret, ciphertext).
#[cfg(feature = "rng")]
pub fn encaps(ek: &[u8; EK_LEN]) -> Result<([u8; SS_LEN], [u8; CT_LEN]), Error> {
    let mut m = [0u8; 32];
    let result = if random_fill(&mut m) {
        encaps_internal(ek, &m)
    } else {
        Err(Error::Rng)
    };
    wipe32(&mut m);
    result
}

/// Decapsulation (Algorithm 21, with the input check of §7.3). A tampered
/// ciphertext yields a pseudorandom key (implicit rejection), not an error;
/// `InvalidKey` means `dk` fails the hash check.
pub fn decaps(dk: &[u8; DK_LEN], ct: &[u8; CT_LEN]) -> Result<[u8; SS_LEN], Error> {
    match kpke::decaps_internal(dk, ct) {
        None => Err(Error::InvalidKey),
        Some(k) => Ok(k),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ntt::{N, Q, div_q, ntt, ntt_inv};

    #[test]
    fn div_q_is_exact() {
        for a in 0..1 << 26 {
            assert_eq!(div_q(a), a / Q);
        }
    }

    #[test]
    fn ntt_roundtrip() {
        let mut f = [0u16; N];
        for (i, x) in f.iter_mut().enumerate() {
            *x = (i as u32 * 77 % Q) as u16;
        }
        let orig = f;
        ntt(&mut f);
        ntt_inv(&mut f);
        assert_eq!(f, orig);
    }

    #[test]
    fn rejects_noncanonical_ek() {
        let (mut ek, _) = keygen_internal(&[1; 32], &[2; 32]);
        ek[0] = 0xff;
        ek[1] |= 0x0f; // first coefficient = 4095 >= q
        assert!(matches!(
            encaps_internal(&ek, &[3; 32]),
            Err(Error::InvalidKey)
        ));
    }
}

/// Kani proofs (`cargo kani`). Each harness is checked for *all* inputs that
/// satisfy its assumptions; Kani also checks every arithmetic operation for
/// overflow, every index for bounds, and every `debug_assert!` (in particular
/// `div_q`'s domain precondition) automatically.
///
/// Every function here except `sample_ntt` (rejection sampling on public
/// data) has data-independent control flow and indexing, so untrusted input
/// can only cause a panic through out-of-range values. The harnesses show
/// that decoding maps arbitrary bytes into the valid ranges and every
/// arithmetic step preserves them; chained together this gives
/// panic-freedom of `decaps` for arbitrary keys and ciphertexts.
///
/// Specifications avoid symbolic division (very expensive for SAT): instead
/// of `k == n / m` they assert the equivalent `k*m <= n < (k+1)*m`.
#[cfg(kani)]
mod proofs {
    use crate::codec::{byte_decode, byte_encode, compress, decompress};
    use crate::kpke::{DU, DV, ETA as ETA1};
    use crate::ntt::{
        GAMMAS, N, Poly, Q, ZETAS, base_case, ct_butterfly, div_q, gs_butterfly, modq,
        multiply_ntts, ntt, ntt_inv, poly_add, poly_sub,
    };
    use crate::sampling::cbd;

    fn any_coeff() -> u16 {
        let x: u16 = kani::any();
        kani::assume((x as u32) < Q);
        x
    }

    fn any_poly() -> Poly {
        let mut f = [0u16; N];
        for x in f.iter_mut() {
            *x = any_coeff();
        }
        f
    }

    /// div_q(a) == floor(a / q) and modq(a) == a mod q on the whole domain.
    /// Every other reduction in this module goes through these two.
    #[kani::proof]
    fn div_q_exact() {
        let a: u32 = kani::any();
        kani::assume(a < 1 << 26);
        let k = div_q(a) as u64;
        let (a, q) = (a as u64, Q as u64);
        assert!(k * q <= a && a < (k + 1) * q);
        assert_eq!(modq(a as u32) as u64, a - k * q);
    }

    fn check_compress(d: u32) {
        let x = any_coeff();
        let c = compress(d, x) as u64;
        // FIPS 203 (4.7): Compress_d(x) = round((2^d / q) * x) mod 2^d, with
        // round-half-up: k = floor((2^(d+1) x + q) / 2q), result k mod 2^d.
        let (n, m) = (((x as u64) << (d + 1)) + Q as u64, 2 * Q as u64);
        let k = div_q(((x as u32) << d) + Q / 2) as u64; // unmasked value
        assert!(k * m <= n && n < (k + 1) * m);
        assert_eq!(c, k & ((1 << d) - 1));

        // Decompress(Compress(x)) is within round(q / 2^(d+1)) of x, mod± q.
        let y = decompress(d, c as u16) as u32;
        assert!(y < Q);
        let diff = if y >= x as u32 {
            y - x as u32
        } else {
            y + Q - x as u32
        };
        let dist = diff.min(Q - diff);
        assert!(dist <= (Q + (1 << d)) >> (d + 1));
    }

    #[kani::proof]
    fn compress_1() {
        check_compress(1);
    }

    #[kani::proof]
    fn compress_du() {
        check_compress(DU);
    }

    #[kani::proof]
    fn compress_dv() {
        check_compress(DV);
    }

    /// Decompress of any d-bit value (e.g. straight from an attacker's
    /// ciphertext) is a valid coefficient, without overflow.
    #[kani::proof]
    fn decompress_any_input() {
        for d in [1, DV, DU] {
            let y: u16 = kani::any();
            kani::assume((y as u32) < 1 << d);
            assert!((decompress(d, y) as u32) < Q);
        }
    }

    /// Decoding arbitrary bytes always yields in-range coefficients.
    #[kani::proof]
    #[kani::unwind(385)]
    fn byte_decode_range() {
        let inp12: [u8; 384] = kani::any();
        assert!(byte_decode(12, &inp12).iter().all(|&x| (x as u32) < Q));
        let inp10: [u8; 320] = kani::any();
        assert!(byte_decode(10, &inp10).iter().all(|&x| x < 1 << 10));
        let inp4: [u8; 128] = kani::any();
        assert!(byte_decode(4, &inp4).iter().all(|&x| x < 1 << 4));
    }

    /// Decode is a left inverse of encode on in-range polynomials.
    /// (513: comparing two 512-byte coefficient arrays is a 512-step loop.)
    #[kani::proof]
    #[kani::unwind(513)]
    fn byte_encode_decode_roundtrip() {
        let f = any_poly();
        let mut buf = [0u8; 384];
        byte_encode(12, &f, &mut buf);
        assert_eq!(byte_decode(12, &buf), f);

        let mut g = [0u16; N];
        for x in g.iter_mut() {
            *x = kani::any();
            kani::assume(*x < 1 << DU);
        }
        let mut buf = [0u8; 320];
        byte_encode(DU, &g, &mut buf);
        assert_eq!(byte_decode(DU, &buf), g);
    }

    /// Encoding in-range values for the remaining widths (d = 1, d_v)
    /// cannot overflow; d = 12 and d_u are covered by the round-trip proof.
    #[kani::proof]
    #[kani::unwind(257)]
    fn byte_encode_small() {
        let mut g = [0u16; N];
        for x in g.iter_mut() {
            *x = kani::any();
            kani::assume(*x < 1 << DV);
        }
        let mut buf = [0u8; 32 * DV as usize];
        byte_encode(DV, &g, &mut buf);
        for x in g.iter_mut() {
            *x &= 1;
        }
        let mut buf = [0u8; 32];
        byte_encode(1, &g, &mut buf);
    }

    /// The butterflies used by `ntt` / `ntt_inv`, for any in-range inputs
    /// and every twiddle factor: no overflow, modq preconditions hold,
    /// outputs < q. Both NTTs only ever write coefficients through these
    /// (and `modq` for the final scaling), with data-independent loops whose
    /// bounds the unit tests exercise exactly, so by induction over the 7
    /// layers `ntt` and `ntt_inv` map in-range polynomials to in-range ones.
    #[kani::proof]
    fn butterflies() {
        let (a, b) = (any_coeff(), any_coeff());
        let zeta = ZETAS[kani::any::<usize>() % 128];
        let (x, y) = ct_butterfly(a, b, zeta);
        assert!((x as u32) < Q && (y as u32) < Q);
        let (x, y) = gs_butterfly(a, b, zeta);
        assert!((x as u32) < Q && (y as u32) < Q);
        assert!((modq(a as u32 * 3303) as u32) < Q);
    }

    /// Base-case multiplication for any in-range inputs and every gamma:
    /// no overflow, outputs < q. `multiply_ntts` is 128 independent calls.
    #[kani::proof]
    fn base_case_multiply() {
        let gamma = GAMMAS[kani::any::<usize>() % 128];
        let (c0, c1) = base_case(any_coeff(), any_coeff(), any_coeff(), any_coeff(), gamma);
        assert!((c0 as u32) < Q && (c1 as u32) < Q);
    }

    #[kani::proof]
    fn add_sub_range() {
        let mut x = [0u16; N];
        let mut y = [0u16; N];
        let i = kani::any::<usize>() % N;
        (x[i], y[i]) = (any_coeff(), any_coeff());
        assert!((poly_sub(&x, &y)[i] as u32) < Q);
        poly_add(&mut x, &y);
        assert!((x[i] as u32) < Q);
    }

    /// CBD coefficients on an arbitrary PRF output are in [-eta, eta] mod q.
    #[kani::proof]
    #[kani::unwind(257)]
    fn cbd_range() {
        let buf: [u8; 64 * ETA1] = kani::any();
        let f = cbd(ETA1, &buf);
        let c = f[kani::any::<usize>() % N] as u32;
        assert!(c <= ETA1 as u32 || c >= Q - ETA1 as u32);
    }
}
