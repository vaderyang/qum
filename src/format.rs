//! The QUM file format on in-memory data (see `stream.rs` for the format and
//! the streaming interface, which uses the per-chunk functions below).
//!
//! Like `kpke.rs`, this module is written in the Rust subset that Aeneas can
//! translate to Lean. SHA3-256 is extracted from `keccak.rs`; ChaCha20-Poly1305
//! is extracted from `chacha.rs` and `poly1305.rs`.

use alloc::vec::Vec;

use crate::Error;
use crate::chacha::{aead_open, aead_seal};
use crate::hybrid::{self, CIPHERTEXT_LEN, PublicKey, SecretKey};
use crate::keccak::h;
use crate::kpke::{bytes_eq, copy_bytes};
#[cfg(feature = "rng")]
use crate::primitives::random_fill;
use crate::primitives::{wipe_bytes, wipe_vec, wipe32};

/// `"QUM\x02"`.
pub const MAGIC: [u8; 4] = [0x51, 0x55, 0x4d, 0x02];
/// Plaintext bytes per chunk (all chunks but the last are full).
pub const CHUNK_LEN: usize = 64 * 1024;
/// Poly1305 tag length.
pub(crate) const TAG_LEN: usize = 16;
/// MAGIC || X-Wing ciphertext.
pub(crate) const HEADER_LEN: usize = 4 + CIPHERTEXT_LEN;

/// `"QUM-v1 payload key"`.
const KEY_LABEL: [u8; 18] = [
    b'Q', b'U', b'M', b'-', b'v', b'1', b' ', b'p', b'a', b'y', b'l', b'o', b'a', b'd', b' ', b'k',
    b'e', b'y',
];

/// Payload key = SHA3-256("QUM-v1 payload key" || ss).
pub(crate) fn payload_key(ss: &[u8; 32]) -> [u8; 32] {
    let mut buf = [0u8; 50];
    copy_bytes(&mut buf, 0, &KEY_LABEL);
    copy_bytes(&mut buf, 18, ss);
    let key = h(&buf);
    wipe_bytes(&mut buf);
    key
}

/// nonce_i = 0x000000 || u64_be(i) || last_flag.
pub(crate) fn nonce(counter: u64, last: bool) -> [u8; 12] {
    let mut n = [0u8; 12];
    let mut k: u32 = 0;
    while k < 8 {
        n[3 + k as usize] = (counter >> (56 - 8 * k)) as u8;
        k += 1;
    }
    n[11] = if last { 1 } else { 0 };
    n
}

/// MAGIC || enc.
pub(crate) fn make_header(enc: &[u8; CIPHERTEXT_LEN]) -> [u8; HEADER_LEN] {
    let mut header = [0u8; HEADER_LEN];
    copy_bytes(&mut header, 0, &MAGIC);
    copy_bytes(&mut header, 4, enc);
    header
}

/// Chunk `counter` of the payload.
pub(crate) fn seal_chunk(
    key: &[u8; 32],
    aad: &[u8; 32],
    counter: u64,
    last: bool,
    msg: &[u8],
) -> Vec<u8> {
    aead_seal(key, &nonce(counter, last), aad, msg)
}

/// Opens chunk `counter`; `None` if it does not authenticate.
pub(crate) fn open_chunk(
    key: &[u8; 32],
    aad: &[u8; 32],
    counter: u64,
    last: bool,
    ct: &[u8],
) -> Option<Vec<u8>> {
    aead_open(key, &nonce(counter, last), aad, ct)
}

/// Every full chunk has a tag, as does the (possibly empty) final chunk.
fn encrypted_len(pt_len: usize) -> usize {
    HEADER_LEN + pt_len + TAG_LEN * (pt_len / CHUNK_LEN + 1)
}

/// Encrypts `pt` for the holder of `pk`, with the X-Wing encapsulation
/// randomness `eseed`. Use fresh, independent, uniformly random secret bytes
/// for every file. Reusing `eseed` with the same recipient repeats the payload
/// key and nonce sequence.
pub fn encrypt_bytes_derand(pk: &PublicKey, eseed: &[u8; 64], pt: &[u8]) -> Result<Vec<u8>, Error> {
    match hybrid::encapsulate_derand(pk, eseed) {
        Err(e) => Err(e),
        Ok((mut ss, enc)) => {
            let mut key = payload_key(&ss);
            wipe32(&mut ss);
            let header = make_header(&enc);
            let aad = h(&header);
            let mut out = Vec::with_capacity(encrypted_len(pt.len()));
            out.extend_from_slice(&header);
            let mut off = 0;
            let mut counter: u64 = 0;
            let mut done = false;
            while !done {
                let rest = pt.len() - off;
                let n = if rest < CHUNK_LEN { rest } else { CHUNK_LEN };
                let last = n < CHUNK_LEN;
                let ct = seal_chunk(&key, &aad, counter, last, &pt[off..off + n]);
                out.extend_from_slice(&ct);
                if last {
                    done = true;
                } else {
                    off += n;
                    counter += 1;
                }
            }
            wipe32(&mut key);
            Ok(out)
        }
    }
}

/// Encrypts a complete QUM file using fresh system randomness. Returns
/// [`Error::Rng`] if the RNG cannot fill the encapsulation seed.
#[cfg(feature = "rng")]
pub fn encrypt_bytes(pk: &PublicKey, pt: &[u8]) -> Result<Vec<u8>, Error> {
    let mut eseed = [0u8; 64];
    let res = if random_fill(&mut eseed) {
        encrypt_bytes_derand(pk, &eseed, pt)
    } else {
        Err(Error::Rng)
    };
    wipe_bytes(&mut eseed);
    res
}

/// Decrypts and authenticates every chunk of the payload `ct`.
fn decrypt_chunks(key: &[u8; 32], aad: &[u8; 32], ct: &[u8]) -> Result<Vec<u8>, Error> {
    // Each opened chunk loses its tag, so all plaintext fits in this allocation.
    // Growing a plaintext Vec could leave unwiped bytes in its old allocation.
    let mut out = Vec::with_capacity(ct.len());
    #[cfg(test)]
    let allocation = (out.as_ptr(), out.capacity());
    let mut off = 0;
    let mut counter: u64 = 0;
    loop {
        let rest = ct.len() - off;
        if rest < TAG_LEN {
            wipe_vec(&mut out);
            return Err(Error::Decryption);
        }
        let n = if rest < CHUNK_LEN + TAG_LEN { rest } else { CHUNK_LEN + TAG_LEN };
        let last = n < CHUNK_LEN + TAG_LEN;
        match open_chunk(key, aad, counter, last, &ct[off..off + n]) {
            None => {
                wipe_vec(&mut out);
                return Err(Error::Decryption);
            }
            Some(mut pt) => {
                out.extend_from_slice(&pt);
                wipe_vec(&mut pt);
                #[cfg(test)]
                assert_eq!((out.as_ptr(), out.capacity()), allocation);
            }
        }
        if last {
            return Ok(out);
        }
        off += n;
        counter += 1;
    }
}

/// Decrypts a QUM file held in memory. `Format` indicates an invalid header.
/// `InvalidKey` indicates a failed integrity check on the decapsulation key.
/// A modified X-Wing ciphertext proceeds through implicit rejection to chunk
/// authentication. `Decryption` indicates an authentication failure or a
/// truncated or extended payload.
pub fn decrypt_bytes(sk: &SecretKey, data: &[u8]) -> Result<Vec<u8>, Error> {
    if data.len() < HEADER_LEN {
        return Err(Error::Format);
    }
    let mut header = [0u8; HEADER_LEN];
    copy_bytes(&mut header, 0, &data[0..HEADER_LEN]);
    if !bytes_eq(&header[0..4], &MAGIC) {
        return Err(Error::Format);
    }
    let mut enc = [0u8; CIPHERTEXT_LEN];
    copy_bytes(&mut enc, 0, &header[4..HEADER_LEN]);
    match hybrid::decapsulate(sk, &enc) {
        Err(e) => Err(e),
        Ok(mut ss) => {
            let mut key = payload_key(&ss);
            wipe32(&mut ss);
            let aad = h(&header);
            let res = decrypt_chunks(&key, &aad, &data[HEADER_LEN..data.len()]);
            wipe32(&mut key);
            res
        }
    }
}
