//! QUM v3 authenticated file encryption. Staged decryption publishes after EOF.
pub use crate::envelope::Policy;
use crate::keccak::Sha3State;
use crate::keys::{
    Algorithm, COMPOSITE_ML, COMPOSITE_SLH, Expanded, PublicKey, SecretKey, SigningProfile, u32_at,
};
#[cfg(feature = "rng")]
use crate::primitives::random_fill;
use crate::primitives::{try_reserve_private, wipe_bytes, wipe_vec};
use crate::{Error, chacha, envelope, format, mldsa, slhdsa};
use alloc::{vec, vec::Vec};

#[cfg(qum_ctgrind)]
#[doc(hidden)]
pub fn ctcheck_wrap_count() -> usize {
    envelope::take_wrap_count()
}

const LIMIT: u32 = 1 << 24;
const SIGN_CONTEXT: &[u8] = b"QUM-v3 file signature";
const COMPOSITE_CONTEXT: &[u8] = b"QUM-v3 composite signature";
const TRANSCRIPT: &[u8] = b"QUM-v3 payload transcript\0";

/// Input may yield short reads. Zero reports EOF.
pub trait Input {
    fn read(&mut self, dst: &mut [u8]) -> Result<usize, Error>;
}
/// Each write accepts all bytes or reports an error.
pub trait Output {
    fn write(&mut self, bytes: &[u8]) -> Result<(), Error>;
    fn flush(&mut self) -> Result<(), Error>;
}
/// The sink keeps staged bytes private. Commit publishes them. Abort discards staging.
pub trait Staging {
    fn stage(&mut self, bytes: &[u8]) -> Result<(), Error>;
    fn flush(&mut self) -> Result<(), Error>;
    fn commit(&mut self) -> Result<(), Error>;
    fn abort(&mut self);
}

#[derive(Debug, Clone, Eq, PartialEq)]
pub enum Sender {
    Unsigned,
    Verified([u8; 64]),
}

fn fill<I: Input>(input: &mut I, buf: &mut [u8]) -> Result<usize, Error> {
    let mut off = 0;
    while off < buf.len() {
        let n = match input.read(&mut buf[off..]) {
            Ok(n) => n,
            Err(e) => return Err(e),
        };
        if n == 0 {
            break;
        }
        if n > buf.len() - off {
            return Err(Error::Format);
        }
        off += n;
    }
    Ok(off)
}

fn exact<I: Input>(input: &mut I, buf: &mut [u8]) -> Result<(), Error> {
    match fill(input, buf) {
        Ok(n) if n == buf.len() => Ok(()),
        Ok(_) => Err(Error::Format),
        Err(e) => Err(e),
    }
}

fn frame(index: u32, len: u32) -> Result<bool, Error> {
    if len > 65536 || index >= LIMIT || (index == LIMIT - 1 && len == 65536) {
        Err(Error::Format)
    } else {
        Ok(len < 65536)
    }
}

fn record_aad(header_hash: &[u8; 64], prefix: &[u8; 4]) -> [u8; 68] {
    let mut bytes = [0; 68];
    bytes[..64].copy_from_slice(header_hash);
    bytes[64..].copy_from_slice(prefix);
    bytes
}

fn signed_message(header_hash: &[u8; 64], transcript: &[u8; 64]) -> Vec<u8> {
    let mut m = Vec::with_capacity(151);
    m.extend_from_slice(b"QUM-v3 signed envelope\0");
    m.extend_from_slice(header_hash);
    m.extend_from_slice(transcript);
    m
}

fn composite_message(message: &[u8]) -> Vec<u8> {
    let mut combined = Vec::with_capacity(COMPOSITE_CONTEXT.len() + 3 + message.len());
    combined.extend_from_slice(COMPOSITE_CONTEXT);
    combined.push(0);
    combined.extend_from_slice(&Algorithm::MlDsa87SlhDsaShake256s.id().to_be_bytes());
    combined.extend_from_slice(message);
    combined
}

fn sign_ml_dsa(
    set: mldsa::ParameterSet,
    sk: &[u8],
    message: &[u8],
    ctx: &[u8],
    hedge: &[u8; 32],
    sig: &mut [u8],
) -> bool {
    // FIPS 204 Algorithm 2 passes 0 || ctx_len || ctx || message to Sign_internal.
    let mut prepared = Vec::with_capacity(2 + ctx.len() + message.len());
    prepared.extend_from_slice(&[0, ctx.len() as u8]);
    prepared.extend_from_slice(ctx);
    prepared.extend_from_slice(message);
    mldsa::sign_internal(set, sk, &prepared, hedge, sig).is_ok()
}

fn sign_composite(
    sk: &[u8],
    message: &[u8],
    hedge: &[u8; 32],
    slh_hedge: &[u8; 32],
    sig: &mut [u8],
) -> bool {
    let message = composite_message(message);
    let sk_split = COMPOSITE_ML.secret_key_len();
    let sig_split = COMPOSITE_ML.signature_len();
    if !sign_ml_dsa(
        COMPOSITE_ML,
        &sk[..sk_split],
        &message,
        COMPOSITE_CONTEXT,
        hedge,
        &mut sig[..sig_split],
    ) {
        return false;
    }
    slhdsa::sign_with_randomness(
        COMPOSITE_SLH,
        &sk[sk_split..],
        &message,
        COMPOSITE_CONTEXT,
        slh_hedge,
        &mut sig[sig_split..],
    )
    .is_ok()
}

fn sign_trailer(
    signer: &SecretKey,
    message: &[u8],
    hedge: &[u8; 32],
    composite_hedge: Option<&[u8; 32]>,
) -> Result<Vec<u8>, Error> {
    let Expanded::Signing(sk) = &signer.expanded else {
        return Err(Error::InvalidKey);
    };
    let Some(profile) = signer.public_key().algorithm().signing_profile() else {
        return Err(Error::InvalidKey);
    };
    let mut sig = vec![0; profile.signature_len()];
    let signed = match profile {
        SigningProfile::MlDsa(set) => sign_ml_dsa(set, sk, message, SIGN_CONTEXT, hedge, &mut sig),
        SigningProfile::SlhDsa(set) => slhdsa::sign_with_randomness(
            set,
            sk,
            message,
            SIGN_CONTEXT,
            &hedge[..set.randomness_len()],
            &mut sig,
        )
        .is_ok(),
        SigningProfile::Composite => {
            let Some(slh_hedge) = composite_hedge else {
                return Err(Error::InvalidKey);
            };
            sign_composite(sk, message, hedge, slh_hedge, &mut sig)
        }
    };
    if signed {
        Ok(sig)
    } else {
        Err(Error::InvalidKey)
    }
}

// The pin and exact trailer width have already been checked.
fn verify_trailer(pin: &PublicKey, message: &[u8], sig: &[u8]) -> bool {
    let pk = pin.raw();
    match pin.algorithm().signing_profile() {
        Some(SigningProfile::MlDsa(set)) => mldsa::verify(set, pk, message, SIGN_CONTEXT, sig),
        Some(SigningProfile::SlhDsa(set)) => slhdsa::verify(set, pk, message, SIGN_CONTEXT, sig),
        Some(SigningProfile::Composite) => {
            let message = composite_message(message);
            let pk_split = COMPOSITE_ML.public_key_len();
            let sig_split = COMPOSITE_ML.signature_len();
            mldsa::verify(
                COMPOSITE_ML,
                &pk[..pk_split],
                &message,
                COMPOSITE_CONTEXT,
                &sig[..sig_split],
            ) & slhdsa::verify(
                COMPOSITE_SLH,
                &pk[pk_split..],
                &message,
                COMPOSITE_CONTEXT,
                &sig[sig_split..],
            )
        }
        None => false,
    }
}

struct PrivateBuffer(Vec<u8>);
impl Drop for PrivateBuffer {
    fn drop(&mut self) {
        self.abort();
    }
}

/// Test or embedded caller randomness. Every field must be fresh and secret except the file ID.
/// X-Wing uses all 64 bytes per entry and ML-KEM-1024 uses the first 32.
/// Standalone SLH-DSA uses the first n hedging bytes. The composite uses all 32
/// for ML-DSA and takes independent SLH-DSA randomness via the composite entry point.
pub struct Coins {
    pub file_key: [u8; 32],
    pub file_id: [u8; 32],
    pub encapsulation: Vec<[u8; 64]>,
    pub hedging: [u8; 32],
}
impl Drop for Coins {
    fn drop(&mut self) {
        wipe_bytes(&mut self.file_key);
        wipe_bytes(&mut self.hedging);
        let mut i = 0;
        while i < self.encapsulation.len() {
            wipe_bytes(&mut self.encapsulation[i]);
            i += 1;
        }
    }
}

#[cfg(feature = "rng")]
fn random_coins(count: usize, signed: bool) -> Result<Coins, Error> {
    if count == 0 || count > envelope::MAX_RECIPIENTS {
        return Err(Error::InvalidKey);
    }
    let mut coins = Coins {
        file_key: [0; 32],
        file_id: [0; 32],
        encapsulation: vec![[0; 64]; count],
        hedging: [0; 32],
    };
    if !random_fill(&mut coins.file_key) || !random_fill(&mut coins.file_id) {
        return Err(Error::Rng);
    }
    let mut i = 0;
    while i < count {
        if !random_fill(&mut coins.encapsulation[i]) {
            break;
        }
        i += 1;
    }
    if i != count {
        return Err(Error::Rng);
    }
    if signed && !random_fill(&mut coins.hedging) {
        return Err(Error::Rng);
    }
    Ok(coins)
}

fn transcript_start() -> Sha3State {
    let mut hash = Sha3State::new();
    hash.update(TRANSCRIPT);
    hash
}

fn write_record<I: Input, O: Output>(
    key: &envelope::HeaderKey,
    index: u32,
    signed: bool,
    hash: &mut Sha3State,
    buf: &mut [u8],
    input: &mut I,
    output: &mut O,
) -> Result<bool, Error> {
    let n = match fill(input, buf) {
        Ok(n) => n,
        Err(e) => return Err(e),
    };
    let last = match frame(index, n as u32) {
        Ok(last) => last,
        Err(e) => return Err(e),
    };
    let prefix = (n as u32).to_be_bytes();
    let ct = chacha::aead_seal(
        &key.payload,
        &format::nonce(u64::from(index), last),
        &record_aad(&key.hash, &prefix),
        &buf[..n],
    );
    if let Err(e) = output.write(&prefix) {
        return Err(e);
    }
    if let Err(e) = output.write(&ct) {
        return Err(e);
    }
    if signed {
        hash.update(&prefix);
        hash.update(&ct);
    }
    Ok(last)
}

fn write_loop<I: Input, O: Output>(
    key: &envelope::HeaderKey,
    signed: bool,
    hash: &mut Sha3State,
    buf: &mut [u8],
    input: &mut I,
    output: &mut O,
) -> Result<(), Error> {
    let mut index = 0;
    loop {
        match write_record(key, index, signed, hash, buf, input, output) {
            Ok(true) => break Ok(()),
            Ok(false) => index += 1,
            Err(e) => break Err(e),
        }
    }
}

fn write_records<I: Input, O: Output>(
    key: &envelope::HeaderKey,
    signed: bool,
    input: &mut I,
    output: &mut O,
) -> Result<Sha3State, Error> {
    let mut hash = transcript_start();
    let mut plain = PrivateBuffer(vec![0; format::CHUNK_LEN]);
    match write_loop(key, signed, &mut hash, &mut plain.0, input, output) {
        Ok(()) => Ok(hash),
        Err(e) => Err(e),
    }
}

/// Encrypt with caller-supplied randomness and an optional standalone signer.
pub fn encrypt_derand<I: Input, O: Output>(
    recipients: &[PublicKey],
    signer: Option<&SecretKey>,
    coins: &Coins,
    input: &mut I,
    output: &mut O,
) -> Result<(), Error> {
    encrypt_using(recipients, signer, coins, None, input, output)
}

/// Encrypt with a composite key and caller-supplied randomness.
///
/// Supply fresh secret SLH-DSA hedging bytes independent of `coins.hedging`.
pub fn encrypt_derand_with_composite_hedging<I: Input, O: Output>(
    recipients: &[PublicKey],
    signer: &SecretKey,
    coins: &Coins,
    slh_hedging: &[u8; 32],
    input: &mut I,
    output: &mut O,
) -> Result<(), Error> {
    encrypt_using(
        recipients,
        Some(signer),
        coins,
        Some(slh_hedging),
        input,
        output,
    )
}

fn is_composite(signer: &SecretKey) -> bool {
    signer.public_key().algorithm() == Algorithm::MlDsa87SlhDsaShake256s
}

#[allow(clippy::manual_map)] // Aeneas needs this borrow made explicit.
fn encrypt_using<I: Input, O: Output>(
    recipients: &[PublicKey],
    signer: Option<&SecretKey>,
    coins: &Coins,
    composite_hedging: Option<&[u8; 32]>,
    input: &mut I,
    output: &mut O,
) -> Result<(), Error> {
    let composite = match signer {
        Some(s) => is_composite(s),
        None => false,
    };
    if composite != composite_hedging.is_some() {
        return Err(Error::InvalidKey);
    }
    let sender = match signer {
        Some(s) => Some(s.public_key()),
        None => None,
    };
    let (header, key) = match envelope::seal_header(
        recipients,
        sender,
        &coins.file_key,
        &coins.file_id,
        &coins.encapsulation,
    ) {
        Ok(pair) => pair,
        Err(e) => return Err(e),
    };
    if let Err(e) = output.write(&header) {
        return Err(e);
    }
    let hash = match write_records(&key, signer.is_some(), input, output) {
        Ok(h) => h,
        Err(e) => return Err(e),
    };
    if let Some(s) = signer {
        let message = signed_message(&key.hash, &hash.finish());
        let sig = sign_trailer(s, &message, &coins.hedging, composite_hedging)?;
        if let Err(e) = output.write(&sig) {
            return Err(e);
        }
    }
    output.flush()
}

#[cfg(feature = "rng")]
pub fn encrypt<I: Input, O: Output>(
    recipients: &[PublicKey],
    signer: Option<&SecretKey>,
    input: &mut I,
    output: &mut O,
) -> Result<(), Error> {
    let coins = random_coins(recipients.len(), signer.is_some())?;
    if let Some(s) = signer
        && is_composite(s)
    {
        let mut slh_hedging = [0; 32];
        let result = if random_fill(&mut slh_hedging) {
            encrypt_derand_with_composite_hedging(
                recipients,
                s,
                &coins,
                &slh_hedging,
                input,
                output,
            )
        } else {
            Err(Error::Rng)
        };
        wipe_bytes(&mut slh_hedging);
        result
    } else {
        encrypt_derand(recipients, signer, &coins, input, output)
    }
}

// Select the record sink at the API boundary. A normal Output can only receive
// plaintext through decrypt_unsigned_online, after the header rejects signed files.
trait Delivery<S> {
    fn deliver(sink: &mut S, bytes: &[u8]) -> Result<(), Error>;
}
struct StagedDelivery;
impl<S: Staging> Delivery<S> for StagedDelivery {
    fn deliver(sink: &mut S, bytes: &[u8]) -> Result<(), Error> {
        sink.stage(bytes)
    }
}
struct OnlineDelivery;
impl<O: Output> Delivery<O> for OnlineDelivery {
    fn deliver(sink: &mut O, bytes: &[u8]) -> Result<(), Error> {
        sink.write(bytes)
    }
}

fn read_record<I: Input, S, D: Delivery<S>>(
    key: &envelope::HeaderKey,
    index: u32,
    signed: bool,
    hash: &mut Sha3State,
    buf: &mut [u8],
    input: &mut I,
    sink: &mut S,
) -> Result<bool, Error> {
    let mut prefix = [0; 4];
    if let Err(e) = exact(input, &mut prefix) {
        return Err(e);
    }
    let len = u32_at(&prefix, 0);
    let last = match frame(index, len) {
        Ok(last) => last,
        Err(e) => return Err(e),
    };
    let part = &mut buf[..len as usize + 16];
    if let Err(e) = exact(input, part) {
        return Err(e);
    }
    let Some(mut pt) = chacha::aead_open(
        &key.payload,
        &format::nonce(u64::from(index), last),
        &record_aad(&key.hash, &prefix),
        part,
    ) else {
        return Err(Error::Decryption);
    };
    let res = D::deliver(sink, &pt);
    wipe_vec(&mut pt);
    if let Err(e) = res {
        return Err(e);
    }
    if signed {
        hash.update(&prefix);
        hash.update(part);
    }
    Ok(last)
}

fn read_loop<I: Input, S, D: Delivery<S>>(
    key: &envelope::HeaderKey,
    signed: bool,
    hash: &mut Sha3State,
    buf: &mut [u8],
    input: &mut I,
    sink: &mut S,
) -> Result<(), Error> {
    let mut index = 0;
    loop {
        match read_record::<I, S, D>(key, index, signed, hash, buf, input, sink) {
            Ok(true) => break Ok(()),
            Ok(false) => index += 1,
            Err(e) => break Err(e),
        }
    }
}

fn read_records<I: Input, S, D: Delivery<S>>(
    key: &envelope::HeaderKey,
    signed: bool,
    input: &mut I,
    sink: &mut S,
) -> Result<Sha3State, Error> {
    let mut hash = transcript_start();
    let mut ct = vec![0; format::CHUNK_LEN + 16];
    match read_loop::<I, S, D>(key, signed, &mut hash, &mut ct, input, sink) {
        Ok(()) => Ok(hash),
        Err(e) => Err(e),
    }
}

fn open_records<I: Input, S, D: Delivery<S>>(
    sk: &SecretKey,
    policy: &Policy,
    input: &mut I,
    sink: &mut S,
    allow_prefix: bool,
    prefix: &[u8; 4],
) -> Result<Sender, Error> {
    if prefix != envelope::MAGIC {
        return Err(Error::Format);
    }
    let mut pre = [0; envelope::PREAMBLE];
    pre[..4].copy_from_slice(prefix);
    if let Err(e) = exact(input, &mut pre[4..]) {
        return Err(e);
    }
    let size = match envelope::declared_header_len(&pre) {
        Ok(n) => n,
        Err(e) => return Err(e),
    };
    let mut header = vec![0; size];
    header[..pre.len()].copy_from_slice(&pre);
    if let Err(e) = exact(input, &mut header[pre.len()..]) {
        return Err(e);
    }
    let pin = match envelope::sender_pin(&header, policy) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    if allow_prefix && pin.is_some() {
        return Err(Error::Decryption);
    }
    let key = match envelope::open_header(sk, &header, policy) {
        Ok(k) => k,
        Err(e) => return Err(e),
    };
    let hash = match read_records::<I, S, D>(&key, pin.is_some(), input, sink) {
        Ok(h) => h,
        Err(e) => return Err(e),
    };
    let mut sig = Vec::new();
    if let Some(pin_index) = pin {
        let pk = &policy.senders[pin_index];
        let Some(len) = pk.algorithm().signature_len() else {
            return Err(Error::InvalidKey);
        };
        sig = vec![0; len];
        if let Err(e) = exact(input, &mut sig) {
            return Err(e);
        }
    }
    match fill(input, &mut [0; 1]) {
        Ok(0) => {}
        Ok(_) => return Err(Error::Format),
        Err(e) => return Err(e),
    }
    match pin {
        Some(pin_index) => {
            let pk = &policy.senders[pin_index];
            if !verify_trailer(pk, &signed_message(&key.hash, &hash.finish()), &sig) {
                return Err(Error::Decryption);
            }
            Ok(Sender::Verified(*pk.fingerprint()))
        }
        None => Ok(Sender::Unsigned),
    }
}

fn publish<S: Staging>(status: Result<Sender, Error>, sink: &mut S) -> Result<Sender, Error> {
    let result = match status {
        Ok(sender) => match sink.flush() {
            Ok(()) => match sink.commit() {
                Ok(()) => Ok(sender),
                Err(e) => Err(e),
            },
            Err(e) => Err(e),
        },
        Err(e) => Err(e),
    };
    match result {
        Ok(s) => Ok(s),
        Err(e) => {
            sink.abort();
            Err(e)
        }
    }
}

/// Read the magic once, enforce version policy, stage privately, then publish.
pub fn decrypt_staged<I: Input, S: Staging>(
    sk: &SecretKey,
    policy: &Policy,
    input: &mut I,
    sink: &mut S,
) -> Result<Sender, Error> {
    let status = dispatch::<I, S, StagedDelivery>(sk, policy, input, sink, false);
    publish(status, sink)
}

fn dispatch<I: Input, S, D: Delivery<S>>(
    sk: &SecretKey,
    policy: &Policy,
    input: &mut I,
    sink: &mut S,
    allow_prefix: bool,
) -> Result<Sender, Error> {
    let mut magic = [0; 4];
    if let Err(e) = exact(input, &mut magic) {
        return Err(e);
    }
    if magic == *envelope::MAGIC {
        return open_records::<I, S, D>(sk, policy, input, sink, allow_prefix, &magic);
    }
    if magic != format::MAGIC || !policy.permits_v2() {
        return Err(Error::Format);
    }
    let Expanded::XWing(key) = &sk.expanded else {
        return Err(Error::InvalidKey);
    };
    open_v2::<I, S, D>(key, input, sink)
}

fn open_v2<I: Input, S, D: Delivery<S>>(
    sk: &crate::hybrid::SecretKey,
    input: &mut I,
    sink: &mut S,
) -> Result<Sender, Error> {
    let mut enc = [0; crate::hybrid::CIPHERTEXT_LEN];
    if let Err(e) = exact(input, &mut enc) {
        return Err(e);
    }
    let mut ss = match crate::hybrid::decapsulate(sk, &enc) {
        Ok(s) => s,
        Err(e) => return Err(e),
    };
    let mut key = format::payload_key(&ss);
    wipe_bytes(&mut ss);
    let aad = crate::keccak::h(&format::make_header(&enc));
    let mut buf = vec![0; format::CHUNK_LEN + 16];
    let mut counter = 0u64;
    let result = loop {
        let n = match fill(input, &mut buf) {
            Ok(n) => n,
            Err(e) => break Err(e),
        };
        let last = n < buf.len();
        let Some(mut pt) = format::open_chunk(&key, &aad, counter, last, &buf[..n]) else {
            break Err(Error::Decryption);
        };
        let result = D::deliver(sink, &pt);
        wipe_vec(&mut pt);
        if let Err(e) = result {
            break Err(e);
        }
        if last {
            break Ok(Sender::Unsigned);
        }
        let Some(next) = counter.checked_add(1) else {
            break Err(Error::Format);
        };
        counter = next;
    };
    wipe_bytes(&mut key);
    result
}

/// Explicitly release each authenticated unsigned record. Later errors can follow output.
pub fn decrypt_unsigned_online<I: Input, O: Output>(
    sk: &SecretKey,
    policy: &Policy,
    input: &mut I,
    output: &mut O,
) -> Result<(), Error> {
    match dispatch::<I, O, OnlineDelivery>(sk, policy, input, output, true) {
        Ok(_) => output.flush(),
        Err(e) => Err(e),
    }
}

pub struct SliceInput<'a> {
    bytes: &'a [u8],
    pos: usize,
}
impl<'a> SliceInput<'a> {
    pub fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }
}
impl Input for SliceInput<'_> {
    fn read(&mut self, dst: &mut [u8]) -> Result<usize, Error> {
        let n = dst.len().min(self.bytes.len() - self.pos);
        dst[..n].copy_from_slice(&self.bytes[self.pos..self.pos + n]);
        self.pos += n;
        Ok(n)
    }
}
impl Output for Vec<u8> {
    fn write(&mut self, bytes: &[u8]) -> Result<(), Error> {
        self.extend_from_slice(bytes);
        Ok(())
    }
    fn flush(&mut self) -> Result<(), Error> {
        Ok(())
    }
}
impl Staging for PrivateBuffer {
    fn stage(&mut self, bytes: &[u8]) -> Result<(), Error> {
        if !try_reserve_private(&mut self.0, bytes.len()) {
            return Err(Error::Allocation);
        }
        self.0.extend_from_slice(bytes);
        Ok(())
    }
    fn flush(&mut self) -> Result<(), Error> {
        Ok(())
    }
    fn commit(&mut self) -> Result<(), Error> {
        Ok(())
    }
    fn abort(&mut self) {
        if !self.0.is_empty() {
            wipe_vec(&mut self.0);
        }
    }
}

pub fn encrypt_bytes_derand(
    recipients: &[PublicKey],
    signer: Option<&SecretKey>,
    coins: &Coins,
    plaintext: &[u8],
) -> Result<Vec<u8>, Error> {
    let mut out = Vec::new();
    match encrypt_derand(
        recipients,
        signer,
        coins,
        &mut SliceInput::new(plaintext),
        &mut out,
    ) {
        Ok(()) => Ok(out),
        Err(e) => Err(e),
    }
}

/// In-memory composite encryption with independently supplied hedging bytes.
pub fn encrypt_bytes_derand_with_composite_hedging(
    recipients: &[PublicKey],
    signer: &SecretKey,
    coins: &Coins,
    slh_hedging: &[u8; 32],
    plaintext: &[u8],
) -> Result<Vec<u8>, Error> {
    let mut out = Vec::new();
    encrypt_derand_with_composite_hedging(
        recipients,
        signer,
        coins,
        slh_hedging,
        &mut SliceInput::new(plaintext),
        &mut out,
    )?;
    Ok(out)
}

#[cfg(feature = "rng")]
pub fn encrypt_bytes(
    recipients: &[PublicKey],
    signer: Option<&SecretKey>,
    plaintext: &[u8],
) -> Result<Vec<u8>, Error> {
    let mut out = Vec::new();
    encrypt(
        recipients,
        signer,
        &mut SliceInput::new(plaintext),
        &mut out,
    )?;
    Ok(out)
}
/// Buffer authenticated records privately and return them after staged decryption succeeds.
#[allow(clippy::mem_replace_with_default)] // The extracted model supports replace on Vec.
pub fn decrypt_bytes(
    sk: &SecretKey,
    policy: &Policy,
    file: &[u8],
) -> Result<(Sender, Vec<u8>), Error> {
    let mut sink = PrivateBuffer(Vec::new());
    match decrypt_staged(sk, policy, &mut SliceInput::new(file), &mut sink) {
        Ok(sender) => Ok((sender, core::mem::replace(&mut sink.0, Vec::new()))),
        Err(e) => Err(e),
    }
}

#[cfg(feature = "std")]
pub use crate::v3_io::{Reader, Writer};

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn last_allowed_record() {
        for n in [0, 1, 65535] {
            assert!(frame(LIMIT - 1, n).unwrap());
        }
        assert!(frame(LIMIT - 1, 65536).is_err());
        assert!(!frame(LIMIT - 2, 65536).unwrap());
        for i in [LIMIT, u32::MAX] {
            for n in [0, 65536] {
                assert!(frame(i, n).is_err());
            }
        }
        assert!(frame(0, 65537).is_err());
    }
}
