//! QUM v3 suite 1 header encoding and recipient authentication.
use crate::keccak::{Sha3State, hmac_sha3_512};
use crate::keys::{Algorithm, Expanded, PublicKey, SecretKey, fixed, u16_at, u32_at};
use crate::primitives::{declassify, wipe_bytes, wipe_vec};
use crate::{Error, chacha, hybrid, mlkem1024};
use alloc::vec::Vec;

pub(crate) const MAGIC: &[u8; 4] = b"QUM\x03";
pub(crate) const PREAMBLE: usize = 174;
pub(crate) const MAX_HEADER: usize = 65536;
pub(crate) const MAX_RECIPIENTS: usize = 32;
const ZERO_NONCE: [u8; 12] = [0; 12];

/// Read policy. Algorithm IDs in every stanza must be permitted by the caller.
///
/// Enrolling any sender pin requires a signature by one of those senders and
/// rejects unsigned v3 and all v2 files. Every signed envelope needs a matching
/// pin. Leave `senders` empty to accept unsigned input with a policy that
/// permits it. Such a policy provides no sender authentication.
///
/// The default accepts unsigned v3. Setting `require_signature` with an empty
/// pin set is a configuration error that causes every read to fail.
pub struct Policy {
    pub minimum_version: u8,
    pub suites: Vec<u16>,
    pub kems: Vec<u16>,
    pub require_signature: bool,
    pub senders: Vec<PublicKey>,
}

impl Default for Policy {
    fn default() -> Self {
        Self {
            minimum_version: 3,
            suites: alloc::vec![1],
            kems: alloc::vec![1, 2],
            require_signature: false,
            senders: Vec::new(),
        }
    }
}

fn permits(ids: &[u16], id: u16) -> bool {
    let mut i = 0;
    while i < ids.len() {
        if ids[i] == id {
            return true;
        }
        i += 1;
    }
    false
}

impl Policy {
    /// Require a signature from one of these sender pins under the default version
    /// and algorithm policy. An empty pin set rejects every envelope.
    pub fn require_sender(senders: Vec<PublicKey>) -> Self {
        Self {
            require_signature: true,
            senders,
            ..Self::default()
        }
    }

    fn requires_signature(&self) -> bool {
        self.require_signature || !self.senders.is_empty()
    }

    pub(crate) fn permits_v2(&self) -> bool {
        self.minimum_version <= 2 && !self.requires_signature() && permits(&self.kems, 1)
    }
}

pub(crate) struct HeaderKey {
    pub(crate) payload: [u8; 32],
    pub(crate) hash: [u8; 64],
}

impl Drop for HeaderKey {
    fn drop(&mut self) {
        wipe_bytes(&mut self.payload);
    }
}

struct SharedSecrets(Vec<[u8; 32]>);
impl Drop for SharedSecrets {
    fn drop(&mut self) {
        let mut i = 0;
        while i < self.0.len() {
            wipe_bytes(&mut self.0[i]);
            i += 1;
        }
    }
}

fn digest(label: &[u8], bytes: &[u8]) -> [u8; 64] {
    let mut hash = Sha3State::new();
    hash.update(label);
    hash.update(bytes);
    hash.finish()
}

fn commitment(file_id: &[u8], file_key: &[u8; 32]) -> [u8; 64] {
    let mut hash = Sha3State::new();
    hash.update(b"QUM-v3 file key commitment\0");
    hash.update(&1u16.to_be_bytes());
    hash.update(file_id);
    hash.update(file_key);
    hash.finish()
}

fn labelled(label: &[u8], data: &[u8]) -> Vec<u8> {
    let mut bytes = Vec::with_capacity(label.len() + data.len());
    bytes.extend_from_slice(label);
    bytes.extend_from_slice(data);
    bytes
}

fn derived(key: &[u8; 32], label: &[u8], context: &[u8]) -> [u8; 32] {
    let mut full = hmac_sha3_512(key, &labelled(label, context));
    let result = fixed(&full[..32]);
    wipe_bytes(&mut full);
    result
}

fn finish_header(file_key: &[u8; 32], header: &[u8]) -> HeaderKey {
    let hash = digest(b"QUM-v3 header hash\0", header);
    let payload = derived(file_key, b"QUM-v3 payload key\0", &hash);
    HeaderKey { payload, hash }
}

fn stanza_context(core_digest: &[u8; 64], i: usize, pk: &PublicKey) -> Vec<u8> {
    let mut context = Vec::with_capacity(132);
    context.extend_from_slice(core_digest);
    context.extend_from_slice(&(i as u16).to_be_bytes());
    context.extend_from_slice(&pk.algorithm().id().to_be_bytes());
    context.extend_from_slice(pk.fingerprint());
    context
}

fn encaps(pk: &PublicKey, coins: &[u8; 64]) -> Result<([u8; 32], Vec<u8>), Error> {
    match pk.algorithm() {
        Algorithm::XWing => {
            let key = match hybrid::PublicKey::from_bytes(pk.raw()) {
                Ok(k) => k,
                Err(e) => return Err(e),
            };
            match hybrid::encapsulate_derand(&key, coins) {
                Ok((ss, ct)) => Ok((ss, ct.to_vec())),
                Err(e) => Err(e),
            }
        }
        Algorithm::MlKem1024 => {
            let mut m = fixed(&coins[..32]);
            let result = mlkem1024::encaps_internal(&fixed(pk.raw()), &m);
            wipe_bytes(&mut m);
            match result {
                Ok((ss, ct)) => Ok((ss, ct.to_vec())),
                Err(e) => Err(e),
            }
        }
        _ => Err(Error::InvalidKey),
    }
}

fn decaps(sk: &SecretKey, ct: &[u8]) -> Result<[u8; 32], Error> {
    match &sk.expanded {
        Expanded::XWing(k) => hybrid::decapsulate(k, &fixed(ct)),
        Expanded::MlKem1024(k) => mlkem1024::decaps(k, &fixed(ct)),
        _ => Err(Error::InvalidKey),
    }
}

fn contains_recipient(recipients: &[PublicKey], fp: &[u8; 64]) -> bool {
    let mut i = 0;
    let mut found = false;
    while i < recipients.len() {
        if crate::kpke::bytes_eq(recipients[i].fingerprint(), fp) {
            found = true;
        }
        i += 1;
    }
    found
}

fn header_size(recipients: &[PublicKey]) -> Result<usize, Error> {
    let count = recipients.len();
    if count == 0 || count > MAX_RECIPIENTS {
        return Err(Error::InvalidKey);
    }
    let mut len = PREAMBLE + 16 + 64;
    let mut i = 0;
    loop {
        if i == count {
            break if len <= MAX_HEADER {
                Ok(len)
            } else {
                Err(Error::InvalidKey)
            };
        }
        let Some(n) = recipients[i].algorithm().encapsulation_len() else {
            break Err(Error::InvalidKey);
        };
        if n > u16::MAX as usize {
            break Err(Error::InvalidKey);
        }
        if contains_recipient(&recipients[..i], recipients[i].fingerprint()) {
            break Err(Error::InvalidKey);
        }
        // Each stanza adds its descriptor, wrap and one audience entry.
        let Some(next) = len.checked_add(4 + n + 48 + 64) else {
            break Err(Error::InvalidKey);
        };
        len = next;
        i += 1;
    }
}

pub(crate) fn seal_header(
    recipients: &[PublicKey],
    sender: Option<&PublicKey>,
    file_key: &[u8; 32],
    file_id: &[u8; 32],
    coins: &[[u8; 64]],
) -> Result<(Vec<u8>, HeaderKey), Error> {
    let len = match header_size(recipients) {
        Ok(n) => n,
        Err(e) => return Err(e),
    };
    if coins.len() != recipients.len() {
        return Err(Error::InvalidKey);
    }
    let mut header = Vec::with_capacity(len);
    header.extend_from_slice(MAGIC);
    header.extend_from_slice(&1u16.to_be_bytes());
    header.extend_from_slice(&(len as u32).to_be_bytes());
    header.extend_from_slice(&(recipients.len() as u16).to_be_bytes());
    let (sig_alg, sender_fp) = match sender {
        Some(pk) if pk.algorithm().signature_len().is_some() => {
            (pk.algorithm().id(), *pk.fingerprint())
        }
        Some(_) => return Err(Error::InvalidKey),
        None => (0, [0; 64]),
    };
    header.extend_from_slice(&sig_alg.to_be_bytes());
    header.extend_from_slice(file_id);
    header.extend_from_slice(&sender_fp);
    header.extend_from_slice(&commitment(file_id, file_key));
    complete_header(header, recipients, file_key, coins)
}

struct Descriptors {
    header: Vec<u8>,
    hash: Sha3State,
    shared: SharedSecrets,
    offsets: [usize; MAX_RECIPIENTS],
}

impl Descriptors {
    fn append(&mut self, i: usize, pk: &PublicKey, coins: &[u8; 64]) -> Result<(), Error> {
        let (mut ss, ct) = match encaps(pk, coins) {
            Ok(pair) => pair,
            Err(e) => return Err(e),
        };
        let encoded_width = match pk.algorithm().encapsulation_len() {
            Some(n) if n == ct.len() && n <= u16::MAX as usize => n as u16,
            _ => {
                wipe_bytes(&mut ss);
                return Err(Error::InvalidKey);
            }
        };
        self.shared.0.push(ss);
        wipe_bytes(&mut ss);
        let start = self.header.len();
        self.header
            .extend_from_slice(&pk.algorithm().id().to_be_bytes());
        self.header.extend_from_slice(&encoded_width.to_be_bytes());
        self.header.extend_from_slice(&ct);
        self.hash.update(&self.header[start..]);
        self.offsets[i] = self.header.len();
        self.header.extend_from_slice(&[0; 48]);
        Ok(())
    }

    fn append_all(&mut self, recipients: &[PublicKey], coins: &[[u8; 64]]) -> Result<(), Error> {
        let mut i = 0;
        loop {
            if i == recipients.len() {
                break Ok(());
            }
            match self.append(i, &recipients[i], &coins[i]) {
                Ok(()) => {}
                Err(e) => break Err(e),
            }
            i += 1;
        }
    }
}

fn complete_header(
    header: Vec<u8>,
    recipients: &[PublicKey],
    file_key: &[u8; 32],
    coins: &[[u8; 64]],
) -> Result<(Vec<u8>, HeaderKey), Error> {
    let mut hash = Sha3State::new();
    hash.update(b"QUM-v3 header core\0");
    hash.update(&header);
    let mut desc = Descriptors {
        header,
        hash,
        shared: SharedSecrets(Vec::with_capacity(recipients.len())),
        offsets: [0; MAX_RECIPIENTS],
    };
    if let Err(e) = desc.append_all(recipients, coins) {
        return Err(e);
    }
    let core_digest = desc.hash.finish();
    let mut header = desc.header;
    let mut audience = Vec::with_capacity(64 * recipients.len());
    let mut i = 0;
    while i < recipients.len() {
        let context = stanza_context(&core_digest, i, &recipients[i]);
        let mut wrap_key = derived(&desc.shared.0[i], b"QUM-v3 stanza key\0", &context);
        let wrap = chacha::aead_seal(
            &wrap_key,
            &ZERO_NONCE,
            &labelled(b"QUM-v3 stanza aad\0", &context),
            file_key,
        );
        wipe_bytes(&mut wrap_key);
        header[desc.offsets[i]..desc.offsets[i] + 48].copy_from_slice(&wrap);
        audience.extend_from_slice(recipients[i].fingerprint());
        i += 1;
    }
    let mut key = derived(file_key, b"QUM-v3 audience key\0", &core_digest);
    let sealed = chacha::aead_seal(
        &key,
        &ZERO_NONCE,
        &labelled(b"QUM-v3 audience aad\0", &core_digest),
        &audience,
    );
    wipe_bytes(&mut key);
    wipe_vec(&mut audience);
    header.extend_from_slice(&sealed);
    let mac = hmac_sha3_512(file_key, &labelled(b"QUM-v3 header mac\0", &header));
    header.extend_from_slice(&mac);
    let key = finish_header(file_key, &header);
    Ok((header, key))
}

struct Stanza {
    alg: Algorithm,
    start: usize,
    wrap: usize,
}
struct Layout {
    stanzas: Vec<Stanza>,
    core_digest: [u8; 64],
    audience: usize,
}

pub(crate) fn declared_header_len(p: &[u8]) -> Result<usize, Error> {
    if p.len() < 14 || !crate::kpke::bytes_eq(&p[..4], MAGIC) || u16_at(p, 4) != 1 {
        return Err(Error::Format);
    }
    let n = u16_at(p, 10);
    let size = u32_at(p, 6);
    if n == 0
        || usize::from(n) > MAX_RECIPIENTS
        || size < PREAMBLE as u32
        || size > MAX_HEADER as u32
    {
        return Err(Error::Format);
    }
    Ok(size as usize)
}

fn layout(header: &[u8], policy: &Policy) -> Result<Layout, Error> {
    if policy.minimum_version > 3 || !permits(&policy.suites, 1) {
        return Err(Error::Format);
    }
    let size = match declared_header_len(header) {
        Ok(n) => n,
        Err(e) => return Err(e),
    };
    if header.len() != size {
        return Err(Error::Format);
    }
    let count = usize::from(u16_at(header, 10));
    let mut stanzas = Vec::with_capacity(count);
    let mut pos = PREAMBLE;
    let mut hash = Sha3State::new();
    hash.update(b"QUM-v3 header core\0");
    hash.update(&header[..pos]);
    let mut i = 0;
    let parsed = loop {
        if i == count {
            break Ok(());
        }
        if header.len() - pos < 4 {
            break Err(Error::Format);
        }
        let id = u16_at(header, pos);
        let Some(alg) = Algorithm::from_id(id) else {
            break Err(Error::Format);
        };
        let Some(n) = alg.encapsulation_len() else {
            break Err(Error::Format);
        };
        if !permits(&policy.kems, id)
            || usize::from(u16_at(header, pos + 2)) != n
            || header.len() - pos < 4 + n + 48
        {
            break Err(Error::Format);
        }
        let wrap = pos + 4 + n;
        hash.update(&header[pos..wrap]);
        stanzas.push(Stanza {
            alg,
            start: pos + 4,
            wrap,
        });
        pos = wrap + 48;
        i += 1;
    };
    if let Err(e) = parsed {
        return Err(e);
    }
    if header.len() - pos != 64 * count + 16 + 64 {
        return Err(Error::Format);
    }
    Ok(Layout {
        stanzas,
        core_digest: hash.finish(),
        audience: pos,
    })
}

/// Validate signature metadata against trusted public keys, before scanning stanzas.
pub(crate) fn sender_pin(header: &[u8], policy: &Policy) -> Result<Option<usize>, Error> {
    if header.len() < PREAMBLE {
        return Err(Error::Format);
    }
    let id = u16_at(header, 12);
    if id == 0 {
        if !crate::kpke::bytes_eq(&header[46..110], &[0; 64]) {
            return Err(Error::Format);
        }
        return if policy.requires_signature() {
            Err(Error::Decryption)
        } else {
            Ok(None)
        };
    }
    let Some(alg) = Algorithm::from_id(id) else {
        return Err(Error::Format);
    };
    if alg.signature_len().is_none() {
        return Err(Error::Format);
    }
    let mut i = 0;
    while i < policy.senders.len() {
        let pk = &policy.senders[i];
        if pk.algorithm() == alg && crate::kpke::bytes_eq(&header[46..110], pk.fingerprint()) {
            return Ok(Some(i));
        }
        i += 1;
    }
    Err(Error::Decryption)
}

// All callers supply equal public widths.
pub(crate) fn eq_mask(a: &[u8], b: &[u8]) -> u8 {
    let mut diff = 0u8;
    let mut i = 0;
    while i < a.len() {
        diff |= a[i] ^ b[i];
        i += 1;
    }
    zero_mask(diff)
}

fn zero_mask(x: u8) -> u8 {
    (((x as u32).wrapping_sub(1)) >> 8) as u8
}

#[inline(never)]
fn select_key(selected: &mut [u8; 32], candidate: &[u8; 32], mask: u8) {
    let mut j = 0;
    while j < 32 {
        selected[j] ^= (candidate[j] ^ selected[j]) & mask;
        j += 1;
    }
}

fn audience_mask(entries: &[u8], count: usize, index: u8, fp: &[u8; 64]) -> u8 {
    let mut matched = 0;
    let mut unique = 0xff;
    let mut i = 0;
    while i < count {
        let entry = &entries[i * 64..i * 64 + 64];
        matched |= zero_mask(i as u8 ^ index) & eq_mask(entry, fp);
        let mut j = 0;
        while j < i {
            unique &= !eq_mask(entry, &entries[j * 64..j * 64 + 64]);
            j += 1;
        }
        i += 1;
    }
    matched & unique
}

struct Selection {
    key: [u8; 32],
    index: u8,
    matches: u8,
}
impl Drop for Selection {
    fn drop(&mut self) {
        wipe_bytes(&mut self.key);
    }
}

fn decaps_candidate(sk: &SecretKey, ct: &[u8]) -> ([u8; 32], u8) {
    match decaps(sk, ct) {
        Ok(ss) => (ss, 0xff),
        Err(_) => ([0; 32], 0),
    }
}

// The ctgrind build counts each compatible wrap before the fixed-width work starts.
#[cfg(qum_ctgrind)]
static CHECKED_WRAPS: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);

#[cfg(qum_ctgrind)]
pub(crate) fn take_wrap_count() -> usize {
    CHECKED_WRAPS.swap(0, core::sync::atomic::Ordering::Relaxed)
}

struct Candidate {
    key: [u8; 32],
    mask: u8,
}
impl Drop for Candidate {
    fn drop(&mut self) {
        wipe_bytes(&mut self.key);
    }
}

// The fixed-width KEM and AEAD work is independent of the accumulated selection.
#[inline(never)]
fn open_candidate(
    sk: &SecretKey,
    core_digest: &[u8; 64],
    i: usize,
    enc: &[u8],
    wrap: &[u8],
) -> Candidate {
    #[cfg(qum_ctgrind)]
    CHECKED_WRAPS.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
    let (mut ss, kem_valid) = decaps_candidate(sk, enc);
    let context = stanza_context(core_digest, i, sk.public_key());
    let mut wrap_key = derived(&ss, b"QUM-v3 stanza key\0", &context);
    wipe_bytes(&mut ss);
    let (mut plain, tag_valid) = chacha::open_masked(
        &wrap_key,
        &ZERO_NONCE,
        &labelled(b"QUM-v3 stanza aad\0", &context),
        wrap,
    );
    wipe_bytes(&mut wrap_key);
    let candidate = Candidate {
        key: fixed(&plain),
        mask: kem_valid & tag_valid,
    };
    wipe_vec(&mut plain);
    candidate
}

#[inline(never)]
fn scan_stanza(
    result: &mut Selection,
    sk: &SecretKey,
    header: &[u8],
    shape: &Layout,
    i: usize,
    alg: Algorithm,
) {
    let stanza = &shape.stanzas[i];
    if stanza.alg == alg {
        let candidate = open_candidate(
            sk,
            &shape.core_digest,
            i,
            &header[stanza.start..stanza.wrap],
            &header[stanza.wrap..stanza.wrap + 48],
        );
        let mask = candidate.mask;
        select_key(&mut result.key, &candidate.key, mask);
        result.index ^= (result.index ^ i as u8) & mask;
        result.matches += mask & 1;
    }
}

#[inline(never)]
fn scan(sk: &SecretKey, header: &[u8], shape: &Layout) -> Selection {
    let mut result = Selection {
        key: [0; 32],
        index: 0,
        matches: 0,
    };
    let alg = sk.public_key().algorithm();
    let mut i = 0;
    while i < shape.stanzas.len() {
        scan_stanza(&mut result, sk, header, shape, i, alg);
        i += 1;
    }
    result
}

pub(crate) fn open_header(
    sk: &SecretKey,
    header: &[u8],
    policy: &Policy,
) -> Result<HeaderKey, Error> {
    let shape = match layout(header, policy) {
        Ok(s) => s,
        Err(e) => return Err(e),
    };
    if let Err(e) = sender_pin(header, policy) {
        return Err(e);
    }
    let pk = sk.public_key();
    if pk.algorithm().encapsulation_len().is_none() {
        return Err(Error::InvalidKey);
    }
    let selected = scan(sk, header, &shape);
    let mac_pos = header.len() - 64;
    let mut mac = hmac_sha3_512(
        &selected.key,
        &labelled(b"QUM-v3 header mac\0", &header[..mac_pos]),
    );
    let mut commit = commitment(&header[14..46], &selected.key);
    let mut audience_key = derived(&selected.key, b"QUM-v3 audience key\0", &shape.core_digest);
    let (mut audience, valid) = chacha::open_masked(
        &audience_key,
        &ZERO_NONCE,
        &labelled(b"QUM-v3 audience aad\0", &shape.core_digest),
        &header[shape.audience..mac_pos],
    );
    wipe_bytes(&mut audience_key);
    let mask = zero_mask(selected.matches ^ 1)
        & eq_mask(&mac, &header[mac_pos..])
        & eq_mask(&commit, &header[110..174])
        & valid
        & audience_mask(
            &audience,
            shape.stanzas.len(),
            selected.index,
            pk.fingerprint(),
        );
    wipe_vec(&mut audience);
    wipe_bytes(&mut mac);
    wipe_bytes(&mut commit);
    let verdict = [mask & 1];
    declassify(&verdict);
    #[cfg(qum_ctgrind)]
    let verdict = *core::hint::black_box(&verdict);
    if verdict[0] != 0 {
        Ok(finish_header(&selected.key, header))
    } else {
        Err(Error::Decryption)
    }
}

#[cfg(test)]
mod tests;
