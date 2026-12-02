//! Pure SLH-DSA with the six SHAKE parameter sets from FIPS 205.
//!
//! All entry points use caller-owned buffers. The signer treats the message
//! and context as public. The caller owns and should wipe secret keys, seeds,
//! and any randomness it supplies. Import private keys from a trusted source.

mod tree;
use self::tree::{TreeAddress, fors_pk_from_sig, fors_sign, ht_sign, ht_verify, xmss_node};
use crate::keccak::shake256_parts;
use crate::kpke::copy_bytes;
#[cfg(feature = "rng")]
use crate::primitives::random_fill;
use crate::primitives::{declassify, wipe_bytes};

/// Pure SLH-DSA parameter sets from FIPS 205 Table 2.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParameterSet {
    Shake128s,
    Shake128f,
    Shake192s,
    Shake192f,
    Shake256s,
    Shake256f,
}

/// A failure to generate a key or signature.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// A buffer has the wrong length for the parameter set.
    InvalidLength,
    /// A pure SLH-DSA context exceeded 255 bytes.
    ContextTooLong,
    /// The configured random number generator failed.
    Rng,
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::InvalidLength => "invalid SLH-DSA buffer length",
            Self::ContextTooLong => "SLH-DSA context exceeds 255 bytes",
            Self::Rng => "system random number generator failed",
        })
    }
}

impl core::error::Error for Error {}

#[derive(Clone, Copy)]
struct Params {
    n: usize,
    d: u32,
    h_prime: u32,
    a: u32,
    k: usize,
}

impl Params {
    const fn wots_len(self) -> usize {
        2 * self.n + 3
    }

    const fn xmss_sig_len(self) -> usize {
        self.n * (self.wots_len() + self.h_prime as usize)
    }

    const fn fors_sig_len(self) -> usize {
        self.n * self.k * (1 + self.a as usize)
    }

    const fn signature_len(self) -> usize {
        self.n + self.fors_sig_len() + self.d as usize * self.xmss_sig_len()
    }
}

impl ParameterSet {
    const fn params(self) -> Params {
        match self {
            Self::Shake128s => Params {
                n: 16,
                d: 7,
                h_prime: 9,
                a: 12,
                k: 14,
            },
            Self::Shake128f => Params {
                n: 16,
                d: 22,
                h_prime: 3,
                a: 6,
                k: 33,
            },
            Self::Shake192s => Params {
                n: 24,
                d: 7,
                h_prime: 9,
                a: 14,
                k: 17,
            },
            Self::Shake192f => Params {
                n: 24,
                d: 22,
                h_prime: 3,
                a: 8,
                k: 33,
            },
            Self::Shake256s => Params {
                n: 32,
                d: 8,
                h_prime: 8,
                a: 14,
                k: 22,
            },
            Self::Shake256f => Params {
                n: 32,
                d: 17,
                h_prime: 4,
                a: 9,
                k: 35,
            },
        }
    }

    /// Length of an encoded public key, PK.seed || PK.root.
    pub const fn public_key_len(self) -> usize {
        2 * self.params().n
    }

    /// Length of an encoded private key, SK.seed || SK.prf || PK.seed || PK.root.
    pub const fn secret_key_len(self) -> usize {
        4 * self.params().n
    }

    /// Number of random bytes required by [`keygen_from_seed`].
    pub const fn seed_len(self) -> usize {
        3 * self.params().n
    }

    /// Number of random bytes required by [`sign_with_randomness`].
    pub const fn randomness_len(self) -> usize {
        self.params().n
    }

    /// Length of an encoded signature.
    pub const fn signature_len(self) -> usize {
        self.params().signature_len()
    }
}

/// FIPS 205 Algorithm 18. Each seed must have [`ParameterSet::randomness_len`] bytes.
pub fn slh_keygen_internal(
    set: ParameterSet,
    sk_seed: &[u8],
    sk_prf: &[u8],
    pk_seed: &[u8],
    pk: &mut [u8],
    sk: &mut [u8],
) -> Result<(), Error> {
    let p = set.params();
    let n = p.n;
    if sk_seed.len() != n
        || sk_prf.len() != n
        || pk_seed.len() != n
        || pk.len() != 2 * n
        || sk.len() != 4 * n
    {
        return Err(Error::InvalidLength);
    }
    let tree = TreeAddress {
        layer: p.d - 1,
        tree: 0,
    };
    let root = xmss_node(p, sk_seed, pk_seed, tree, 0, p.h_prime);
    copy_bytes(pk, 0, pk_seed);
    copy_bytes(pk, n, &root[..n]);
    copy_bytes(sk, 0, sk_seed);
    copy_bytes(sk, n, sk_prf);
    copy_bytes(sk, 2 * n, pk);
    Ok(())
}

/// Generate a key pair using SK.seed || SK.prf || PK.seed supplied by the caller.
pub fn keygen_from_seed(
    set: ParameterSet,
    seed: &[u8],
    pk: &mut [u8],
    sk: &mut [u8],
) -> Result<(), Error> {
    if seed.len() != set.seed_len() {
        return Err(Error::InvalidLength);
    }
    let n = set.params().n;
    slh_keygen_internal(set, &seed[..n], &seed[n..2 * n], &seed[2 * n..], pk, sk)
}

/// Generate a key pair with fresh system randomness (FIPS 205 Algorithm 21).
#[cfg(feature = "rng")]
pub fn keygen(set: ParameterSet, pk: &mut [u8], sk: &mut [u8]) -> Result<(), Error> {
    if pk.len() != set.public_key_len() || sk.len() != set.secret_key_len() {
        return Err(Error::InvalidLength);
    }
    let mut seed = [0; 96];
    let result = if random_fill(&mut seed) {
        keygen_from_seed(set, &seed[..set.seed_len()], pk, sk)
    } else {
        Err(Error::Rng)
    };
    wipe_bytes(&mut seed);
    result
}

// Hash two or three n-byte fields and the message. Some(context) adds the
// pure interface's framing, even for an empty context.
fn hash_message(
    first: &[u8],
    rest: &[u8],
    context: Option<&[u8]>,
    message: &[u8],
    out: &mut [u8; 64],
) {
    let mut prefix = [0; 98];
    copy_bytes(&mut prefix, 0, first);
    copy_bytes(&mut prefix, first.len(), rest);
    let end = first.len() + rest.len();
    match context {
        Some(ctx) => {
            prefix[end + 1] = ctx.len() as u8;
            shake256_parts(&prefix[..end + 2], ctx, message, out);
        }
        None => shake256_parts(&prefix[..end], &[], message, out),
    }
    wipe_bytes(&mut prefix);
}

/// FIPS 205 Algorithm 2, for byte strings of at most eight bytes.
fn to_int(bytes: &[u8]) -> u64 {
    let mut x = 0;
    let mut i = 0;
    while i < bytes.len() {
        x = (x << 8) | bytes[i] as u64;
        i += 1;
    }
    x
}

// The three digest fields are independently rounded up to whole bytes.
#[allow(clippy::manual_div_ceil)] // Keep the rounding arithmetic directly extractable.
fn digest_indices(p: Params, digest: &[u8; 64]) -> (usize, u64, u32) {
    let md_len = (p.k * p.a as usize + 7) / 8;
    let tree_bits = (p.d - 1) * p.h_prime;
    let tree_end = md_len + (tree_bits as usize + 7) / 8;
    let leaf_end = tree_end + (p.h_prime as usize + 7) / 8;
    // 256f uses all 64 bits. Shifting an all-ones word works in that case too.
    let tree = to_int(&digest[md_len..tree_end]) & (u64::MAX >> (64 - tree_bits));
    let leaf = to_int(&digest[tree_end..leaf_end]) as u32 & ((1 << p.h_prime) - 1);
    (md_len, tree, leaf)
}

#[allow(clippy::collapsible_if)] // Keep the context and randomness cases explicit for extraction.
fn check_sign_inputs(
    set: ParameterSet,
    sk: &[u8],
    context: Option<&[u8]>,
    add_rand: Option<&[u8]>,
    signature: &[u8],
) -> Result<(), Error> {
    if let Some(ctx) = context {
        if ctx.len() > 255 {
            return Err(Error::ContextTooLong);
        }
    }
    if sk.len() != set.secret_key_len() || signature.len() != set.signature_len() {
        return Err(Error::InvalidLength);
    }
    if let Some(rand) = add_rand {
        if rand.len() != set.randomness_len() {
            return Err(Error::InvalidLength);
        }
    }
    Ok(())
}

fn sign_inner(
    set: ParameterSet,
    sk: &[u8],
    message: &[u8],
    context: Option<&[u8]>,
    add_rand: Option<&[u8]>,
    signature: &mut [u8],
) -> Result<(), Error> {
    check_sign_inputs(set, sk, context, add_rand, signature)?;
    let p = set.params();
    let n = p.n;
    let sk_seed = &sk[..n];
    let sk_prf = &sk[n..2 * n];
    let pk = &sk[2 * n..];
    let pk_seed = &pk[..n];
    let mut randomizer = [0; 64];
    match add_rand {
        Some(rand) => hash_message(sk_prf, rand, context, message, &mut randomizer),
        None => hash_message(sk_prf, pk_seed, context, message, &mut randomizer),
    }
    copy_bytes(signature, 0, &randomizer[..n]);
    wipe_bytes(&mut randomizer);

    // R is the first field of the signature. Its release makes the digest
    // and tree indices public given the message, context and public key.
    let r = &signature[..n];
    declassify(r);
    let mut digest = [0; 64];
    hash_message(r, pk, context, message, &mut digest);
    let (md_len, tree, leaf) = digest_indices(p, &digest);
    let md = &digest[..md_len];
    let base = TreeAddress { layer: 0, tree };
    let fors_end = n + p.fors_sig_len();
    let fors_sig = &mut signature[n..fors_end];
    fors_sign(p, sk_seed, pk_seed, base, leaf, md, fors_sig);
    let root = fors_pk_from_sig(p, pk_seed, base, leaf, md, fors_sig);
    ht_sign(
        p,
        sk_seed,
        pk_seed,
        tree,
        leaf,
        &root[..n],
        &mut signature[fors_end..],
    );
    Ok(())
}

/// FIPS 205 Algorithm 19 on an already formatted message.
///
/// Supply n fresh random bytes for hedged signing. Passing `None` uses
/// PK.seed in their place, as specified for deterministic signing.
pub fn slh_sign_internal(
    set: ParameterSet,
    sk: &[u8],
    message: &[u8],
    add_rand: Option<&[u8]>,
    signature: &mut [u8],
) -> Result<(), Error> {
    sign_inner(set, sk, message, None, add_rand, signature)
}

/// Pure SLH-DSA with caller-supplied hedging randomness.
pub fn sign_with_randomness(
    set: ParameterSet,
    sk: &[u8],
    message: &[u8],
    context: &[u8],
    add_rand: &[u8],
    signature: &mut [u8],
) -> Result<(), Error> {
    sign_inner(set, sk, message, Some(context), Some(add_rand), signature)
}

/// Pure SLH-DSA with the deterministic variant of FIPS 205 Algorithm 22.
pub fn sign_deterministic(
    set: ParameterSet,
    sk: &[u8],
    message: &[u8],
    context: &[u8],
    signature: &mut [u8],
) -> Result<(), Error> {
    sign_inner(set, sk, message, Some(context), None, signature)
}

/// Pure SLH-DSA with fresh system randomness (FIPS 205 Algorithm 22).
#[cfg(feature = "rng")]
pub fn sign(
    set: ParameterSet,
    sk: &[u8],
    message: &[u8],
    context: &[u8],
    signature: &mut [u8],
) -> Result<(), Error> {
    check_sign_inputs(set, sk, Some(context), None, signature)?;
    let mut rand = [0; 32];
    let result = if random_fill(&mut rand) {
        sign_with_randomness(
            set,
            sk,
            message,
            context,
            &rand[..set.randomness_len()],
            signature,
        )
    } else {
        Err(Error::Rng)
    };
    wipe_bytes(&mut rand);
    result
}

#[allow(clippy::collapsible_if)] // Keep the context case explicit for extraction.
fn verify_inner(
    set: ParameterSet,
    pk: &[u8],
    message: &[u8],
    context: Option<&[u8]>,
    signature: &[u8],
) -> bool {
    if let Some(ctx) = context {
        if ctx.len() > 255 {
            return false;
        }
    }
    let p = set.params();
    let n = p.n;
    if pk.len() != 2 * n || signature.len() != p.signature_len() {
        return false;
    }
    let pk_seed = &pk[..n];
    let mut digest = [0; 64];
    hash_message(&signature[..n], pk, context, message, &mut digest);
    let (md_len, tree, leaf) = digest_indices(p, &digest);
    let base = TreeAddress { layer: 0, tree };
    let fors_end = n + p.fors_sig_len();
    let root = fors_pk_from_sig(
        p,
        pk_seed,
        base,
        leaf,
        &digest[..md_len],
        &signature[n..fors_end],
    );
    ht_verify(
        p,
        pk_seed,
        tree,
        leaf,
        &root[..n],
        &signature[fors_end..],
        &pk[n..],
    )
}

/// FIPS 205 Algorithm 20 on an already formatted message.
pub fn slh_verify_internal(set: ParameterSet, pk: &[u8], message: &[u8], signature: &[u8]) -> bool {
    verify_inner(set, pk, message, None, signature)
}

/// Verify a pure SLH-DSA signature (FIPS 205 Algorithm 24).
///
/// Use the same parameter set and context as the signer. Contexts longer
/// than 255 bytes and keys or signatures of the wrong length are rejected.
pub fn verify(
    set: ParameterSet,
    pk: &[u8],
    message: &[u8],
    context: &[u8],
    signature: &[u8],
) -> bool {
    verify_inner(set, pk, message, Some(context), signature)
}
