#![no_main]

use std::mem::discriminant;

use chacha20poly1305::aead::{Aead, KeyInit, Payload};
use chacha20poly1305::{ChaCha20Poly1305, Nonce};
use libfuzzer_sys::fuzz_target;
use qum::hybrid::{self, CIPHERTEXT_LEN};
use qum::stream::{self, CHUNK_LEN, MAGIC};
use qum_fuzz::{FILE_KEY, file_input};
use sha3::{Digest, Sha3_256};

/// Authenticate a completion of the original ciphertext prefix. The in-memory
/// decryptor then serves as a plaintext oracle even after the original failed.
fn check_written_prefix(file: &[u8], written: &[u8]) {
    assert!(written.len().is_multiple_of(CHUNK_LEN));
    let count = written.len() / CHUNK_LEN;
    let header_len = MAGIC.len() + CIPHERTEXT_LEN;
    let header = &file[..header_len];
    let enc = header[MAGIC.len()..].try_into().unwrap();
    let ss = hybrid::decapsulate(&FILE_KEY, enc).unwrap();
    let key = Sha3_256::new()
        .chain_update(b"QUM-v1 payload key")
        .chain_update(ss)
        .finalize();
    let aad = Sha3_256::digest(header);
    let mut nonce = Nonce::default();
    nonce[3..11].copy_from_slice(&(count as u64).to_be_bytes());
    nonce[11] = 1;
    let tag = ChaCha20Poly1305::new(&key)
        .encrypt(
            &nonce,
            Payload {
                msg: &[],
                aad: &aad,
            },
        )
        .unwrap();

    let mut completed = file[..header_len + count * (CHUNK_LEN + tag.len())].to_vec();
    completed.extend_from_slice(&tag);
    let expected = stream::decrypt_bytes(&FILE_KEY, &completed).unwrap();
    assert!(
        written == expected,
        "stream emitted unauthenticated plaintext"
    );
}

fuzz_target!(|input: &[u8]| {
    let (file, reader) = file_input(input);
    let expected = stream::decrypt_bytes(&FILE_KEY, file);
    let mut written = Vec::new();
    match (expected, stream::decrypt(&FILE_KEY, reader, &mut written)) {
        (Ok(pt), Ok(())) => assert!(pt == written, "plaintext mismatch"),
        (Err(a), Err(b)) => {
            assert_eq!(discriminant(&a), discriminant(&b));
            if !written.is_empty() {
                check_written_prefix(file, &written);
            }
        }
        _ => panic!("decryptors disagree on acceptance"),
    }
});
