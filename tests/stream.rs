#![cfg(feature = "std")]

use qum::stream::{self, CHUNK_LEN};
use qum::{Error, SecretKey, hybrid};

fn encrypt(sk: &SecretKey, data: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    stream::encrypt(sk.public_key(), data, &mut out).unwrap();
    out
}

fn decrypt(sk: &SecretKey, data: &[u8]) -> Result<Vec<u8>, Error> {
    let mut out = Vec::new();
    stream::decrypt(sk, data, &mut out).map(|_| out)
}

#[test]
fn hybrid_roundtrip() {
    let sk = SecretKey::generate().unwrap();
    let (ss, ct) = hybrid::encapsulate(sk.public_key()).unwrap();
    assert_eq!(hybrid::decapsulate(&sk, &ct).unwrap(), ss);
}

#[test]
fn key_serialization() {
    let sk = SecretKey::generate().unwrap();
    let sk2 = SecretKey::from_bytes(&*sk.to_bytes()).unwrap();
    let pk = qum::PublicKey::from_bytes(&sk.public_key().to_bytes()).unwrap();
    assert_eq!(pk.to_bytes(), sk2.public_key().to_bytes());
    let ct = encrypt(&sk, b"hello");
    assert_eq!(decrypt(&sk2, &ct).unwrap(), b"hello");
}

#[test]
fn roundtrip_various_sizes() {
    let sk = SecretKey::generate().unwrap();
    for len in [
        0,
        1,
        1000,
        CHUNK_LEN - 1,
        CHUNK_LEN,
        CHUNK_LEN + 1,
        3 * CHUNK_LEN + 7,
    ] {
        let data: Vec<u8> = (0..len).map(|i| (i * 31 % 251) as u8).collect();
        let ct = encrypt(&sk, &data);
        assert_eq!(decrypt(&sk, &ct).unwrap(), data, "len {len}");
    }
}

#[test]
fn encryption_is_randomized() {
    let sk = SecretKey::generate().unwrap();
    assert_ne!(encrypt(&sk, b"same"), encrypt(&sk, b"same"));
}

#[test]
fn wrong_key_fails() {
    let sk = SecretKey::generate().unwrap();
    let other = SecretKey::generate().unwrap();
    let ct = encrypt(&sk, b"secret");
    assert!(matches!(decrypt(&other, &ct), Err(Error::Decryption)));
}

#[test]
fn any_bit_flip_is_detected() {
    let sk = SecretKey::generate().unwrap();
    let ct = encrypt(&sk, b"attack at dawn");
    // magic, ML-KEM ciphertext, X25519 key, payload, tag
    for pos in [0, 10, 1100, 1123, 1124, 1130, ct.len() - 1] {
        let mut bad = ct.clone();
        bad[pos] ^= 0x01;
        assert!(decrypt(&sk, &bad).is_err(), "flip at {pos} not detected");
    }
}

#[test]
fn truncation_and_extension_detected() {
    let sk = SecretKey::generate().unwrap();
    let data = vec![7u8; 2 * CHUNK_LEN + 5];
    let ct = encrypt(&sk, &data);
    let chunk = CHUNK_LEN + 16;
    let header = 4 + hybrid::CIPHERTEXT_LEN;
    // Drop the last chunk: the new last chunk was not flagged as final.
    assert!(decrypt(&sk, &ct[..header + 2 * chunk]).is_err());
    assert!(decrypt(&sk, &ct[..ct.len() - 1]).is_err());
    assert!(decrypt(&sk, &ct[..header]).is_err());
    let mut ext = ct.clone();
    ext.push(0);
    assert!(decrypt(&sk, &ext).is_err());
}

#[test]
fn garbage_rejected() {
    let sk = SecretKey::generate().unwrap();
    assert!(matches!(
        decrypt(&sk, b"not a qum file"),
        Err(Error::Format)
    ));
}

/// Alternates Interrupted with short reads. The terminal read can return a
/// distinctive I/O error instead of EOF.
struct Fragmented<'a> {
    bytes: &'a [u8],
    interrupt: bool,
    terminal_error: Option<std::io::Error>,
}

impl std::io::Read for Fragmented<'_> {
    fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
        self.interrupt = !self.interrupt;
        if self.interrupt {
            return Err(std::io::ErrorKind::Interrupted.into());
        }
        if self.bytes.is_empty()
            && let Some(error) = self.terminal_error.take()
        {
            return Err(error);
        }
        let len = buf.len().min(37);
        self.bytes.read(&mut buf[..len])
    }
}

struct FailingWriter {
    bytes: Vec<u8>,
    limit: usize,
}

impl std::io::Write for FailingWriter {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        let n = bytes.len().min(self.limit - self.bytes.len());
        if n == 0 && !bytes.is_empty() {
            return Err(std::io::Error::other("partial write"));
        }
        self.bytes.extend_from_slice(&bytes[..n]);
        Ok(n)
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Err(std::io::Error::other("flush"))
    }
}

#[test]
fn fragmented_io_and_authenticated_prefix() {
    let sk = SecretKey::from_seed(&[7; 32]);
    let pt: Vec<_> = (0..CHUNK_LEN + 23).map(|n| n as u8).collect();
    let reader = |bytes| Fragmented {
        bytes,
        interrupt: false,
        terminal_error: None,
    };
    let mut ct = Vec::new();
    stream::encrypt(sk.public_key(), reader(&pt), &mut ct).unwrap();
    let mut out = Vec::new();
    stream::decrypt(&sk, reader(&ct), &mut out).unwrap();
    assert_eq!(out, pt);

    for limit in [3, CHUNK_LEN, CHUNK_LEN + 7, usize::MAX] {
        let mut w = FailingWriter {
            bytes: Vec::new(),
            limit,
        };
        let err = stream::decrypt(&sk, &ct[..], &mut w).unwrap_err();
        let message = if limit < pt.len() {
            "partial write"
        } else {
            "flush"
        };
        assert!(matches!(err, Error::Io(e) if e.to_string() == message));
        assert_eq!(w.bytes, pt[..limit.min(pt.len())]);
    }

    let header = 4 + hybrid::CIPHERTEXT_LEN;
    for end in [3, header + 2, header + CHUNK_LEN + 16 + 2] {
        let failing = Fragmented {
            bytes: &ct[..end],
            interrupt: false,
            terminal_error: Some(std::io::Error::other("read")),
        };
        out.clear();
        let err = stream::decrypt(&sk, failing, &mut out).unwrap_err();
        assert!(matches!(err, Error::Io(e) if e.to_string() == "read"));
        let finished = (end.saturating_sub(header) / (CHUNK_LEN + 16)) * CHUNK_LEN;
        assert_eq!(out, pt[..finished]);
    }

    *ct.last_mut().unwrap() ^= 1;
    out.clear();
    assert!(matches!(
        stream::decrypt(&sk, &ct[..], &mut out),
        Err(Error::Decryption)
    ));
    assert_eq!(out, pt[..CHUNK_LEN]);
}

#[test]
fn encryption_propagates_header_and_payload_io_errors() {
    let sk = SecretKey::from_seed(&[7; 32]);
    let header = 4 + hybrid::CIPHERTEXT_LEN;
    for limit in [5, header + 3, usize::MAX] {
        let mut w = FailingWriter {
            bytes: Vec::new(),
            limit,
        };
        let err = stream::encrypt(sk.public_key(), &b"secret"[..], &mut w).unwrap_err();
        if limit == usize::MAX {
            assert!(matches!(err, Error::Io(e) if e.to_string() == "flush"));
            assert_eq!(stream::decrypt_bytes(&sk, &w.bytes).unwrap(), b"secret");
        } else {
            assert!(matches!(err, Error::Io(e) if e.to_string() == "partial write"));
            assert_eq!(w.bytes.len(), limit);
        }
    }

    let failing = Fragmented {
        bytes: b"unfinished chunk",
        interrupt: false,
        terminal_error: Some(std::io::Error::other("read")),
    };
    let mut ct = Vec::new();
    let err = stream::encrypt(sk.public_key(), failing, &mut ct).unwrap_err();
    assert!(matches!(err, Error::Io(e) if e.to_string() == "read"));
    assert_eq!(ct.len(), header);
}

#[test]
fn oversized_read_counts_return_invalid_data() {
    use std::io::{self, Read};

    // First supply real bytes, then over-report when asked for the remaining space.
    struct Overreport<'a>(&'a [u8]);
    impl Read for Overreport<'_> {
        fn read(&mut self, dst: &mut [u8]) -> io::Result<usize> {
            if self.0.is_empty() {
                Ok(dst.len() + 1)
            } else {
                self.0.read(dst)
            }
        }
    }

    let sk = SecretKey::from_seed(&[7; 32]);
    let file = encrypt(&sk, b"message");
    for result in [
        stream::encrypt(sk.public_key(), Overreport(b"partial"), io::sink()),
        stream::decrypt(&sk, Overreport(&file[..3]), io::sink()),
        stream::decrypt(&sk, Overreport(&file), io::sink()),
    ] {
        assert!(matches!(result, Err(Error::Io(e)) if e.kind() == io::ErrorKind::InvalidData));
    }
}
