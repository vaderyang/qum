//! Streaming public-key file encryption.
//!
//! Format:
//! ```text
//! "QUM\x02" || X-Wing ciphertext (1120 B) || chunk_0 || ... || chunk_n
//! chunk_i = ChaCha20-Poly1305(key, nonce_i, aad = SHA3-256(header), plaintext_i)
//! key     = SHA3-256("QUM-v1 payload key" || X-Wing shared secret)
//! nonce_i = 0x000000 || u64_be(i) || last_flag
//! ```
//! Every chunk except the last carries exactly `CHUNK_LEN` plaintext bytes; the
//! last carries fewer (possibly zero) and has `last_flag = 1`. With an
//! authenticated cipher and unique nonces, reordering, truncation and
//! appending are therefore all detected.
//!
//! The extracted streaming driver is in `stream_core.rs`. This adapter forwards
//! individual I/O calls and classifies interrupted reads.

use std::io::{Read, Write};

use crate::Error;
use crate::hybrid::{PublicKey, SecretKey};
use crate::stream_core::{self, Device, ReadStep};

pub use crate::format::{CHUNK_LEN, MAGIC, decrypt_bytes, encrypt_bytes, encrypt_bytes_derand};

struct Io<R, W>(R, W);

impl<R: Read, W: Write> Device for Io<R, W> {
    fn read(&mut self, dst: &mut [u8]) -> ReadStep {
        match self.0.read(dst) {
            Ok(n) if n > dst.len() => ReadStep::Failed(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                "reader returned more bytes than the supplied buffer can hold",
            )),
            Ok(n) => ReadStep::Count(n),
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => ReadStep::Interrupted,
            Err(e) => ReadStep::Failed(e),
        }
    }

    fn write(&mut self, src: &[u8]) -> std::io::Result<()> {
        self.1.write_all(src)
    }

    fn flush(&mut self) -> std::io::Result<()> {
        self.1.flush()
    }
}

/// Encrypt everything from `input` to `output` for the holder of `pk`.
///
/// The caller is responsible for wiping plaintext retained by its I/O buffers,
/// including a [`BufReader`](std::io::BufReader) wrapping the input.
pub fn encrypt<R: Read, W: Write>(pk: &PublicKey, input: R, output: W) -> Result<(), Error> {
    stream_core::encrypt(pk, &mut Io(input, output))
}

/// Deterministic entry point for the cargo-fuzz comparison with the in-memory format.
#[cfg(fuzzing)]
#[doc(hidden)]
pub fn fuzz_encrypt_derand<R: Read, W: Write>(
    pk: &PublicKey,
    eseed: &[u8; 64],
    input: R,
    output: W,
) -> Result<(), Error> {
    stream_core::encrypt_derand(pk, eseed, &mut Io(input, output))
}

/// Decrypt a stream produced by [`encrypt`].
///
/// # Plaintext release
///
/// The writer receives each authenticated chunk before later chunks are checked.
/// A truncated stream or a bad final tag can therefore leave a plaintext prefix
/// in `output`. To publish a complete file, write to a temporary file, discard
/// it on error, and rename it into place only after this function returns `Ok(())`.
/// The caller is responsible for wiping plaintext retained by its I/O buffers,
/// including a [`BufWriter`](std::io::BufWriter) wrapping the output.
pub fn decrypt<R: Read, W: Write>(sk: &SecretKey, input: R, output: W) -> Result<(), Error> {
    stream_core::decrypt(sk, &mut Io(input, output))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn data(n: usize) -> Vec<u8> {
        (0..n).map(|i| (i * 131 + 7) as u8).collect()
    }

    /// The streaming interface produces and accepts exactly the bytes of the
    /// (Lean-verified) in-memory functions, at and around every chunk boundary.
    #[test]
    fn streaming_matches_in_memory() {
        let sk = SecretKey::from_seed(&[7u8; 32]);
        let pk = sk.public_key();
        let eseed = [9u8; 64];
        for n in [
            0, 1, 100, CHUNK_LEN - 1, CHUNK_LEN, CHUNK_LEN + 1, 2 * CHUNK_LEN, 3 * CHUNK_LEN + 5,
        ] {
            let pt = data(n);
            let mut streamed = Vec::new();
            stream_core::encrypt_derand(pk, &eseed, &mut Io(&pt[..], &mut streamed)).unwrap();
            let in_memory = encrypt_bytes_derand(pk, &eseed, &pt).unwrap();
            assert_eq!(streamed, in_memory, "encrypt, n = {n}");

            let mut out = Vec::new();
            decrypt(&sk, &streamed[..], &mut out).unwrap();
            assert_eq!(out, pt, "decrypt, n = {n}");
            assert_eq!(decrypt_bytes(&sk, &streamed).unwrap(), pt, "decrypt_bytes, n = {n}");

            // truncation, extension and a flipped bit: both reject
            for bad in [
                streamed[..streamed.len() - 1].to_vec(),
                [&streamed[..], &[0u8]].concat(),
                {
                    let mut b = streamed.clone();
                    let i = b.len() - 1;
                    b[i] ^= 1;
                    b
                },
            ] {
                assert!(decrypt(&sk, &bad[..], &mut Vec::new()).is_err(), "n = {n}");
                assert!(decrypt_bytes(&sk, &bad).is_err(), "n = {n}");
            }
        }
    }

    #[test]
    fn randomized_bytes_roundtrip() {
        let sk = SecretKey::from_seed(&[7; 32]);
        for len in [0, CHUNK_LEN, 2 * CHUNK_LEN + 7] {
            let pt = data(len);
            let file = encrypt_bytes(sk.public_key(), &pt).unwrap();
            assert_ne!(file, encrypt_bytes(sk.public_key(), &pt).unwrap());
            // Unit builds also check the output allocation after each opened chunk.
            assert_eq!(decrypt_bytes(&sk, &file).unwrap(), pt);
            let mut streamed = Vec::new();
            decrypt(&sk, &file[..], &mut streamed).unwrap();
            assert_eq!(streamed, pt);
        }
    }
}
