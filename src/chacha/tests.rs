use alloc::{vec, vec::Vec};
use super::{aead_open, aead_seal};
use chacha20poly1305::{
    ChaCha20Poly1305,
    aead::{Aead, KeyInit, Payload},
};

#[test]
fn differential_aead() {
    let mut lengths = vec![
        0, 1, 15, 16, 17, 63, 64, 65, 1023, 1024, 1025, 2047, 2048, 2049, 65535, 65536, 65537,
        131071, 131072, 131073,
    ];
    for _ in 0..80 {
        let mut b = [0; 4];
        getrandom::fill(&mut b).unwrap();
        lengths.push(u32::from_le_bytes(b) as usize % 131074);
    }
    for (i, len) in lengths.into_iter().enumerate() {
        let mut key = [0; 32];
        let mut nonce = [0; 12];
        let mut aad = vec![0; [0, 1, 15, 16, 17, 32, 65][i % 7]];
        let mut m = vec![0; len];
        for b in [&mut key[..], &mut nonce, &mut aad, &mut m] {
            getrandom::fill(b).unwrap();
        }
        let reference = ChaCha20Poly1305::new((&key).into());
        let mut c = reference
            .encrypt((&nonce).into(), Payload { msg: &m, aad: &aad })
            .unwrap();
        assert_eq!(aead_seal(&key, &nonce, &aad, &m), c, "seal len={len}");
        assert_eq!(aead_open(&key, &nonce, &aad, &c), Some(m), "open len={len}");
        c[len + i % 16] ^= 1;
        assert_eq!(aead_open(&key, &nonce, &aad, &c), None);
        assert_eq!(aead_open(&key, &nonce, &aad, &c[..i % 16]), None);
    }
}

#[test]
fn rfc8439_aead() {
    fn bytes(hex: &str) -> Vec<u8> {
        (0..hex.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap())
            .collect()
    }

    let mut count = 0;
    for row in include_str!("../../tests/data/rfc8439.txt").lines() {
        let fields: Vec<_> = row.split_whitespace().collect();
        if fields.first() != Some(&"aead") {
            continue;
        }
        let [_, id, k, n, a, m, c, t] = fields.as_slice() else {
            panic!("malformed AEAD vector {row}");
        };
        let key = bytes(k).try_into().unwrap();
        let nonce = bytes(n).try_into().unwrap();
        let aad = bytes(a);
        let msg = bytes(m);
        let mut sealed = bytes(c);
        sealed.extend(bytes(t));
        assert_eq!(aead_seal(&key, &nonce, &aad, &msg), sealed, "{id}");
        assert_eq!(aead_open(&key, &nonce, &aad, &sealed), Some(msg), "{id}");
        *sealed.last_mut().unwrap() ^= 1;
        assert_eq!(aead_open(&key, &nonce, &aad, &sealed), None, "{id}");
        count += 1;
    }
    assert_eq!(count, 2);
}
