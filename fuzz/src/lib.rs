use std::io::{self, Read};
use std::sync::LazyLock;

use qum::{Error, SecretKey, mlkem::EK_LEN};

pub const SK_SEED: [u8; 32] = [7; 32];
pub const ESEED: [u8; 64] = [9; 64];
pub static FILE_KEY: LazyLock<SecretKey> = LazyLock::new(|| SecretKey::from_seed(&SK_SEED));

/// A length byte, a cyclic sequence of read limits, then the actual input.
/// Only EOF (or an empty destination) may produce a zero-length read.
pub fn file_input(input: &[u8]) -> (&[u8], ShortReads<'_>) {
    let (&count, rest) = input.split_first().unwrap_or((&0, &[]));
    let (limits, data) = rest.split_at(usize::from(count).min(rest.len()));
    (
        data,
        ShortReads {
            data,
            limits,
            index: 0,
            retry: false,
        },
    )
}

pub struct ShortReads<'a> {
    data: &'a [u8],
    limits: &'a [u8],
    index: usize,
    retry: bool,
}

impl Read for ShortReads<'_> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let mut len = buf.len();
        if !self.limits.is_empty() {
            let limit = usize::from(self.limits[self.index]);
            // Interrupt once at this slot, then allow a read on retry even
            // when the entire cyclic schedule consists of 255s.
            if limit == 255 && !self.retry {
                self.retry = true;
                return Err(io::ErrorKind::Interrupted.into());
            }
            self.retry = false;
            self.index = (self.index + 1) % self.limits.len();
            if (1..255).contains(&limit) {
                len = len.min(limit * limit);
            }
        }
        self.data.read(&mut buf[..len])
    }
}

/// Fixed-width KEM arguments. Short inputs leave the suffix zero-filled.
pub fn field<const N: usize>(input: &mut &[u8]) -> [u8; N] {
    let (field, rest) = input.split_at(input.len().min(N));
    let mut bytes = [0; N];
    bytes[..field.len()].copy_from_slice(field);
    *input = rest;
    bytes
}

/// Each three-byte pair packs two little-endian 12-bit coefficients. The
/// trailing 32-byte matrix seed is unrestricted (FIPS 203 §7.2).
pub fn valid_ek(ek: &[u8]) -> bool {
    assert_eq!(ek.len(), EK_LEN);
    ek[..EK_LEN - 32].chunks_exact(3).all(|p| {
        let lo = u16::from(p[0]) | (u16::from(p[1] & 15) << 8);
        let hi = u16::from(p[1] >> 4) | (u16::from(p[2]) << 4);
        lo < 3329 && hi < 3329
    })
}

/// Check both acceptance and the precise error variant for a rejected key.
pub fn check_key<T>(result: Result<T, Error>, valid: bool) -> Option<T> {
    match result {
        Ok(value) => {
            assert!(valid, "invalid key accepted");
            Some(value)
        }
        Err(Error::InvalidKey) => {
            assert!(!valid, "valid key rejected");
            None
        }
        Err(e) => panic!("unexpected key error: {e}"),
    }
}
