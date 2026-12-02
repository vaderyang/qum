//! QPK and QSK version 1 key containers for QUM v3.

use alloc::{boxed::Box, vec, vec::Vec};

use crate::keccak::Sha3State;
use crate::kpke::{bytes_eq, check_ek, copy_bytes};
#[cfg(feature = "rng")]
use crate::primitives::random_fill;
use crate::primitives::{wipe_bytes, wipe_vec};
use crate::{Error, chacha, hybrid, mldsa, mlkem, mlkem1024, slhdsa};

const PUBLIC_MAGIC: &[u8; 4] = b"QPK\x01";
const SECRET_MAGIC: &[u8; 4] = b"QSK\x01";
const FP_LABEL: &[u8] = b"QUM public key fingerprint v1\0";
const SECRET_LABEL: &[u8] = b"QUM secret key v1\0";
const SECRET_HEADER_LEN: usize = 52;
const ML_DSA_SEED_LEN: usize = 32;
pub(crate) const COMPOSITE_ML: mldsa::ParameterSet = mldsa::ParameterSet::MlDsa87;
pub(crate) const COMPOSITE_SLH: slhdsa::ParameterSet = slhdsa::ParameterSet::Shake256s;
pub(crate) const MAX_SEED_LEN: usize = ML_DSA_SEED_LEN + COMPOSITE_SLH.seed_len();

/// Maximum size of a registered QPK v1 file.
pub const MAX_PUBLIC_FILE_LEN: usize =
    8 + COMPOSITE_ML.public_key_len() + COMPOSITE_SLH.public_key_len();
/// Maximum size of a registered QSK v1 file.
pub const MAX_SECRET_FILE_LEN: usize = SECRET_HEADER_LEN + MAX_SEED_LEN + 16;

#[derive(Clone, Copy, Eq, PartialEq)]
pub enum Algorithm {
    XWing,
    MlKem1024,
    MlDsa65,
    MlDsa87,
    SlhDsaShake128s,
    SlhDsaShake192s,
    SlhDsaShake256s,
    MlDsa87SlhDsaShake256s,
}

// The generated Debug formatter for this enum uses a Rust intrinsic that is
// unavailable in the extracted model.
impl core::fmt::Debug for Algorithm {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::XWing => "XWing",
            Self::MlKem1024 => "MlKem1024",
            Self::MlDsa65 => "MlDsa65",
            Self::MlDsa87 => "MlDsa87",
            Self::SlhDsaShake128s => "SlhDsaShake128s",
            Self::SlhDsaShake192s => "SlhDsaShake192s",
            Self::SlhDsaShake256s => "SlhDsaShake256s",
            Self::MlDsa87SlhDsaShake256s => "MlDsa87SlhDsaShake256s",
        })
    }
}

#[derive(Clone, Copy)]
pub(crate) enum SigningProfile {
    MlDsa(mldsa::ParameterSet),
    SlhDsa(slhdsa::ParameterSet),
    Composite,
}

impl Algorithm {
    pub const DEFAULT_SIGNING: Self = Self::MlDsa87;

    pub fn id(self) -> u16 {
        match self {
            Self::XWing => 1,
            Self::MlKem1024 => 2,
            Self::MlDsa65 => 0x0101,
            Self::MlDsa87 => 0x0102,
            Self::SlhDsaShake128s => 0x0103,
            Self::SlhDsaShake192s => 0x0104,
            Self::SlhDsaShake256s => 0x0105,
            Self::MlDsa87SlhDsaShake256s => 0x0106,
        }
    }

    pub fn from_id(id: u16) -> Option<Self> {
        match id {
            1 => Some(Self::XWing),
            2 => Some(Self::MlKem1024),
            0x0101 => Some(Self::MlDsa65),
            0x0102 => Some(Self::MlDsa87),
            0x0103 => Some(Self::SlhDsaShake128s),
            0x0104 => Some(Self::SlhDsaShake192s),
            0x0105 => Some(Self::SlhDsaShake256s),
            0x0106 => Some(Self::MlDsa87SlhDsaShake256s),
            _ => None,
        }
    }

    /// The parameter set of a standalone ML-DSA key.
    pub fn signature_set(self) -> Option<mldsa::ParameterSet> {
        match self {
            Self::MlDsa65 => Some(mldsa::ParameterSet::MlDsa65),
            Self::MlDsa87 => Some(mldsa::ParameterSet::MlDsa87),
            _ => None,
        }
    }

    pub(crate) fn signing_profile(self) -> Option<SigningProfile> {
        match self {
            Self::MlDsa65 => Some(SigningProfile::MlDsa(mldsa::ParameterSet::MlDsa65)),
            Self::MlDsa87 => Some(SigningProfile::MlDsa(mldsa::ParameterSet::MlDsa87)),
            Self::SlhDsaShake128s => Some(SigningProfile::SlhDsa(slhdsa::ParameterSet::Shake128s)),
            Self::SlhDsaShake192s => Some(SigningProfile::SlhDsa(slhdsa::ParameterSet::Shake192s)),
            Self::SlhDsaShake256s => Some(SigningProfile::SlhDsa(slhdsa::ParameterSet::Shake256s)),
            Self::MlDsa87SlhDsaShake256s => Some(SigningProfile::Composite),
            _ => None,
        }
    }

    /// The exact v3 trailer width for a signing key.
    #[allow(clippy::manual_map)] // Keep the extracted registry lookup first-order.
    pub fn signature_len(self) -> Option<usize> {
        match self.signing_profile() {
            Some(p) => Some(p.signature_len()),
            None => None,
        }
    }

    pub fn public_len(self) -> usize {
        match self {
            Self::XWing => hybrid::PUBLIC_KEY_LEN,
            Self::MlKem1024 => mlkem1024::EK_LEN,
            Self::MlDsa65 => mldsa::ParameterSet::MlDsa65.public_key_len(),
            Self::MlDsa87 => mldsa::ParameterSet::MlDsa87.public_key_len(),
            Self::SlhDsaShake128s => slhdsa::ParameterSet::Shake128s.public_key_len(),
            Self::SlhDsaShake192s => slhdsa::ParameterSet::Shake192s.public_key_len(),
            Self::SlhDsaShake256s => slhdsa::ParameterSet::Shake256s.public_key_len(),
            Self::MlDsa87SlhDsaShake256s => {
                COMPOSITE_ML.public_key_len() + COMPOSITE_SLH.public_key_len()
            }
        }
    }

    pub fn seed_len(self) -> usize {
        match self {
            Self::MlKem1024 => 64,
            Self::SlhDsaShake128s => slhdsa::ParameterSet::Shake128s.seed_len(),
            Self::SlhDsaShake192s => slhdsa::ParameterSet::Shake192s.seed_len(),
            Self::SlhDsaShake256s => slhdsa::ParameterSet::Shake256s.seed_len(),
            Self::MlDsa87SlhDsaShake256s => MAX_SEED_LEN,
            _ => 32,
        }
    }

    pub(crate) fn encapsulation_len(self) -> Option<usize> {
        match self {
            Self::XWing => Some(hybrid::CIPHERTEXT_LEN),
            Self::MlKem1024 => Some(mlkem1024::CT_LEN),
            _ => None,
        }
    }
}

impl SigningProfile {
    pub(crate) fn signature_len(self) -> usize {
        match self {
            Self::MlDsa(set) => set.signature_len(),
            Self::SlhDsa(set) => set.signature_len(),
            Self::Composite => COMPOSITE_ML.signature_len() + COMPOSITE_SLH.signature_len(),
        }
    }

    fn secret_len(self) -> usize {
        match self {
            Self::MlDsa(set) => set.secret_key_len(),
            Self::SlhDsa(set) => set.secret_key_len(),
            Self::Composite => COMPOSITE_ML.secret_key_len() + COMPOSITE_SLH.secret_key_len(),
        }
    }

    fn expand(self, seed: &[u8], pk: &mut [u8], sk: &mut [u8]) -> bool {
        match self {
            Self::MlDsa(set) => expand_ml_dsa(set, seed, pk, sk),
            Self::SlhDsa(set) => slhdsa::keygen_from_seed(set, seed, pk, sk).is_ok(),
            Self::Composite => {
                let pk_split = COMPOSITE_ML.public_key_len();
                let sk_split = COMPOSITE_ML.secret_key_len();
                expand_ml_dsa(
                    COMPOSITE_ML,
                    &seed[..ML_DSA_SEED_LEN],
                    &mut pk[..pk_split],
                    &mut sk[..sk_split],
                ) && slhdsa::keygen_from_seed(
                    COMPOSITE_SLH,
                    &seed[ML_DSA_SEED_LEN..],
                    &mut pk[pk_split..],
                    &mut sk[sk_split..],
                )
                .is_ok()
            }
        }
    }
}

fn expand_ml_dsa(set: mldsa::ParameterSet, seed: &[u8], pk: &mut [u8], sk: &mut [u8]) -> bool {
    let mut xi = fixed(seed);
    let result = mldsa::keygen_internal(set, &xi, pk, sk);
    wipe_bytes(&mut xi);
    result.is_ok()
}

pub(crate) fn fixed<const N: usize>(bytes: &[u8]) -> [u8; N] {
    let mut out = [0; N];
    copy_bytes(&mut out, 0, bytes);
    out
}

pub(crate) fn u16_at(input: &[u8], off: usize) -> u16 {
    u16::from_be_bytes([input[off], input[off + 1]])
}

pub(crate) fn u32_at(input: &[u8], off: usize) -> u32 {
    u32::from_be_bytes([input[off], input[off + 1], input[off + 2], input[off + 3]])
}

// Little-endian u < 2^255 - 19. The RFC 7748 ladder still receives the original bytes.
fn canonical_x(x: &[u8]) -> bool {
    if x[31] != 0x7f {
        return x[31] < 0x7f;
    }
    let mut i = 31;
    while i > 1 {
        i -= 1;
        if x[i] != 0xff {
            return true;
        }
    }
    x[0] < 0xed
}

fn valid_public(alg: Algorithm, raw: &[u8]) -> bool {
    if raw.len() != alg.public_len() {
        return false;
    }
    match alg {
        Algorithm::XWing => {
            canonical_x(&raw[mlkem::EK_LEN..])
                && check_ek::<3, { mlkem::EK_LEN }>(&fixed(&raw[..mlkem::EK_LEN]))
        }
        Algorithm::MlKem1024 => check_ek::<4, { mlkem1024::EK_LEN }>(&fixed(raw)),
        // ML-DSA's rho and packed ten-bit coefficients, and SLH-DSA's seed
        // and root, admit every bit pattern. Composite fields have fixed widths.
        _ => true,
    }
}

fn fingerprint(encoded: &[u8]) -> [u8; 64] {
    let mut h = Sha3State::new();
    h.update(FP_LABEL);
    h.update(encoded);
    h.finish()
}

/// An enrolled, canonically encoded public key and its full SHA3-512 fingerprint.
#[derive(Clone)]
pub struct PublicKey {
    alg: Algorithm,
    encoded: Vec<u8>,
    fp: [u8; 64],
}

impl PublicKey {
    fn from_raw(alg: Algorithm, raw: &[u8]) -> Result<Self, Error> {
        if !valid_public(alg, raw) {
            return Err(Error::InvalidKey);
        }
        Ok(Self::encode(alg, raw))
    }

    // Key generation already returns canonical public bytes for its parameter set.
    fn encode(alg: Algorithm, raw: &[u8]) -> Self {
        let mut encoded = Vec::with_capacity(8 + raw.len());
        encoded.extend_from_slice(PUBLIC_MAGIC);
        encoded.extend_from_slice(&alg.id().to_be_bytes());
        encoded.extend_from_slice(&(raw.len() as u16).to_be_bytes());
        encoded.extend_from_slice(raw);
        let fp = fingerprint(&encoded);
        Self { alg, encoded, fp }
    }

    pub fn parse(file: &[u8]) -> Result<Self, Error> {
        if file.len() < 8 || !bytes_eq(&file[..4], PUBLIC_MAGIC) {
            return Err(Error::InvalidKey);
        }
        let Some(alg) = Algorithm::from_id(u16_at(file, 4)) else {
            return Err(Error::InvalidKey);
        };
        if usize::from(u16_at(file, 6)) != alg.public_len() || file.len() != 8 + alg.public_len() {
            return Err(Error::InvalidKey);
        }
        Self::from_raw(alg, &file[8..])
    }

    /// Explicit import of a raw, canonical v2 X-Wing public key.
    pub fn import_v2(raw: &[u8]) -> Result<Self, Error> {
        Self::from_raw(Algorithm::XWing, raw)
    }

    pub fn algorithm(&self) -> Algorithm {
        self.alg
    }
    pub fn fingerprint(&self) -> &[u8; 64] {
        &self.fp
    }
    pub fn as_bytes(&self) -> &[u8] {
        &self.encoded
    }
    pub(crate) fn raw(&self) -> &[u8] {
        &self.encoded[8..]
    }
}

pub(crate) enum Expanded {
    XWing(Box<hybrid::SecretKey>),
    MlKem1024(Box<[u8; mlkem1024::DK_LEN]>),
    Signing(Vec<u8>),
}

/// An unlocked key. Its seed and expanded secret material are wiped on drop.
pub struct SecretKey {
    seed: Vec<u8>,
    public: PublicKey,
    pub(crate) expanded: Expanded,
}

impl Drop for Expanded {
    fn drop(&mut self) {
        match self {
            Self::XWing(_) => {}
            Self::MlKem1024(key) => wipe_bytes(&mut key[..]),
            Self::Signing(key) => wipe_vec(key),
        }
    }
}

impl Drop for SecretKey {
    fn drop(&mut self) {
        wipe_vec(&mut self.seed);
    }
}

impl SecretKey {
    pub fn public_key(&self) -> &PublicKey {
        &self.public
    }

    /// Expand the algorithm's secret seed. Input bytes remain owned by the caller.
    pub fn from_seed(alg: Algorithm, seed: &[u8]) -> Result<Self, Error> {
        if seed.len() != alg.seed_len() {
            return Err(Error::InvalidKey);
        }
        let (pk, expanded) = match alg {
            Algorithm::XWing => {
                let sk = match hybrid::SecretKey::from_bytes(seed) {
                    Ok(sk) => sk,
                    Err(e) => return Err(e),
                };
                (sk.public_key().to_bytes(), Expanded::XWing(Box::new(sk)))
            }
            Algorithm::MlKem1024 => {
                let mut d = fixed(&seed[..32]);
                let mut z = fixed(&seed[32..]);
                let (pk, mut sk) = mlkem1024::keygen_internal(&d, &z);
                wipe_bytes(&mut d);
                wipe_bytes(&mut z);
                let expanded = Expanded::MlKem1024(Box::new(sk));
                wipe_bytes(&mut sk);
                (pk.to_vec(), expanded)
            }
            _ => {
                let Some(profile) = alg.signing_profile() else {
                    return Err(Error::InvalidKey);
                };
                let mut pk = vec![0; alg.public_len()];
                let mut sk = vec![0; profile.secret_len()];
                if !profile.expand(seed, &mut pk, &mut sk) {
                    wipe_vec(&mut sk);
                    return Err(Error::InvalidKey);
                }
                (pk, Expanded::Signing(sk))
            }
        };
        Ok(Self {
            seed: seed.to_vec(),
            public: PublicKey::encode(alg, &pk),
            expanded,
        })
    }

    /// Explicit import of a raw 32-byte v2 X-Wing seed.
    pub fn import_v2(raw: &[u8]) -> Result<Self, Error> {
        Self::from_seed(Algorithm::XWing, raw)
    }

    #[cfg(feature = "rng")]
    pub fn generate(alg: Algorithm) -> Result<Self, Error> {
        let mut seed = [0; MAX_SEED_LEN];
        let result = if random_fill(&mut seed) {
            Self::from_seed(alg, &seed[..alg.seed_len()])
        } else {
            Err(Error::Rng)
        };
        wipe_bytes(&mut seed);
        result
    }

    /// Deterministic protection. The caller supplies independent, fresh salt and nonce.
    pub(super) fn lock_using<D: Derive>(
        &self,
        kdf: &mut D,
        passphrase: &[u8],
        params: Protection,
        salt: &[u8; 16],
        nonce: &[u8; 12],
    ) -> Result<Vec<u8>, Error> {
        if !params.valid() || !valid_passphrase(passphrase) {
            return Err(Error::InvalidKey);
        }
        let mut header = Vec::with_capacity(SECRET_HEADER_LEN + self.seed.len() + 16);
        header.extend_from_slice(SECRET_MAGIC);
        header.extend_from_slice(&self.public.algorithm().id().to_be_bytes());
        header.extend_from_slice(&1u16.to_be_bytes());
        header.extend_from_slice(&0x13u32.to_be_bytes());
        header.extend_from_slice(&params.memory_kib.to_be_bytes());
        header.extend_from_slice(&params.passes.to_be_bytes());
        header.extend_from_slice(&params.lanes.to_be_bytes());
        header.extend_from_slice(salt);
        header.extend_from_slice(nonce);
        let mut key = match kdf.derive(params, passphrase, salt) {
            Ok(k) => k,
            Err(e) => return Err(e),
        };
        let wrapped = chacha::aead_seal(&key, nonce, &secret_aad(&header), &self.seed);
        wipe_bytes(&mut key);
        header.extend_from_slice(&wrapped);
        Ok(header)
    }

    pub(super) fn unlock_using<D: Derive>(
        kdf: &mut D,
        file: &[u8],
        passphrase: &[u8],
    ) -> Result<Self, Error> {
        let (alg, params) = match secret_parameters(file) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        if !valid_passphrase(passphrase) {
            return Err(Error::InvalidKey);
        }
        let mut key = match kdf.derive(params, passphrase, &file[24..40]) {
            Ok(k) => k,
            Err(e) => return Err(e),
        };
        let nonce = fixed(&file[40..52]);
        let seed = chacha::aead_open(&key, &nonce, &secret_aad(&file[..52]), &file[52..]);
        wipe_bytes(&mut key);
        match seed {
            Some(mut seed) => {
                let result = Self::from_seed(alg, &seed);
                wipe_vec(&mut seed);
                result
            }
            None => Err(Error::Decryption),
        }
    }
}

fn valid_passphrase(passphrase: &[u8]) -> bool {
    !passphrase.is_empty() && passphrase.len() <= 1024
}

fn secret_aad(header: &[u8]) -> Vec<u8> {
    let mut aad = Vec::with_capacity(SECRET_LABEL.len() + SECRET_HEADER_LEN);
    aad.extend_from_slice(SECRET_LABEL);
    aad.extend_from_slice(header);
    aad
}

/// Total Argon2id memory in KiB, pass count, and logical lane count.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Protection {
    pub memory_kib: u32,
    pub passes: u32,
    pub lanes: u32,
}
impl Default for Protection {
    fn default() -> Self {
        Self {
            memory_kib: 65536,
            passes: 3,
            lanes: 4,
        }
    }
}
impl Protection {
    pub fn valid(self) -> bool {
        self.memory_kib >= 65536
            && self.memory_kib <= 262144
            && self.passes >= 3
            && self.passes <= 6
            && self.lanes >= 1
            && self.lanes <= 4
            && self.memory_kib.is_multiple_of(4 * self.lanes)
    }
}

/// Validate the complete QSK framing and all resource bounds before any allocation.
pub fn secret_parameters(file: &[u8]) -> Result<(Algorithm, Protection), Error> {
    if file.len() < SECRET_HEADER_LEN
        || !bytes_eq(&file[..4], SECRET_MAGIC)
        || u16_at(file, 6) != 1
        || u32_at(file, 8) != 0x13
    {
        return Err(Error::InvalidKey);
    }
    let Some(alg) = Algorithm::from_id(u16_at(file, 4)) else {
        return Err(Error::InvalidKey);
    };
    let params = Protection {
        memory_kib: u32_at(file, 12),
        passes: u32_at(file, 16),
        lanes: u32_at(file, 20),
    };
    if !params.valid() || file.len() != SECRET_HEADER_LEN + alg.seed_len() + 16 {
        return Err(Error::InvalidKey);
    }
    Ok((alg, params))
}

pub(super) trait Derive {
    fn derive(
        &mut self,
        params: Protection,
        passphrase: &[u8],
        salt: &[u8],
    ) -> Result<[u8; 32], Error>;
}

#[cfg(qum_ctgrind)]
impl SecretKey {
    /// Set signing input classifications after key expansion.
    #[doc(hidden)]
    pub fn ctcheck_signing_parts(&mut self, public: fn(&mut [u8]), secret: fn(&mut [u8])) {
        public(&mut self.public.encoded);
        public(&mut self.public.fp);
        let Expanded::Signing(sk) = &mut self.expanded else {
            return;
        };
        match self.public.alg.signing_profile() {
            Some(SigningProfile::SlhDsa(set)) => public(&mut sk[2 * set.randomness_len()..]),
            Some(SigningProfile::Composite) => {
                let ml_end = COMPOSITE_ML.secret_key_len();
                let offset = ml_end + 2 * COMPOSITE_SLH.randomness_len();
                secret(&mut sk[..ml_end]);
                secret(&mut self.seed[..ML_DSA_SEED_LEN]);
                public(&mut sk[offset..]);
            }
            _ => {}
        }
    }
}
