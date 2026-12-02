//! Exercise the public in-memory interface with either allocating feature profile.
#![cfg(feature = "alloc")]

use qum::{Error, SecretKey, stream};
use sha3::{Digest, Sha3_256};

#[test]
fn deterministic_full_chunk() {
    let sk = SecretKey::from_seed(&[7; 32]);
    let plaintext = vec![0x42; stream::CHUNK_LEN];
    let mut file = stream::encrypt_bytes_derand(sk.public_key(), &[9; 64], &plaintext).unwrap();
    assert_eq!(file.len(), 1124 + plaintext.len() + 2 * 16);
    // Digest of the same deterministic file from the original std implementation.
    assert_eq!(
        Sha3_256::digest(&file).as_slice(),
        &[
            0x27, 0xcf, 0x9d, 0xc7, 0xb8, 0x21, 0x6b, 0x0f, 0xe4, 0xf3, 0xdb, 0x02, 0xe6, 0x14,
            0x64, 0xc8, 0x8d, 0xb6, 0xd2, 0x53, 0xed, 0x03, 0x03, 0xa3, 0xb7, 0x1a, 0xb8, 0x79,
            0x34, 0x07, 0x1c, 0xf4
        ]
    );
    assert_eq!(stream::decrypt_bytes(&sk, &file).unwrap(), plaintext);
    *file.last_mut().unwrap() ^= 1;
    assert!(matches!(
        stream::decrypt_bytes(&sk, &file),
        Err(Error::Decryption)
    ));
}
