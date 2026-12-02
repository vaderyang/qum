#![no_main]

use libfuzzer_sys::fuzz_target;
use qum::hybrid::{self, PUBLIC_KEY_LEN, PublicKey, SECRET_KEY_LEN, SecretKey};
use qum::mlkem::{self, CT_LEN, EK_LEN};
use qum_fuzz::{check_key, field, valid_ek};
use sha3::{Digest, Sha3_256};
use x25519_dalek::{X25519_BASEPOINT_BYTES, x25519};

fuzz_target!(|input: &[u8]| {
    let Some((&mode, mut bytes)) = input.split_first() else {
        return;
    };
    if mode & 1 == 0 {
        let coins = field(&mut bytes);
        let parsed = PublicKey::from_bytes(bytes);
        if let Some(pk) = check_key(parsed, bytes.len() == PUBLIC_KEY_LEN) {
            assert_eq!(pk.encode().as_slice(), bytes);
            let result = std::hint::black_box(hybrid::encapsulate_derand(&pk, &coins));
            if let Some((ss, ct)) = check_key(result, valid_ek(&bytes[..EK_LEN])) {
                let scalar = coins[32..].try_into().unwrap();
                let pk_x = bytes[EK_LEN..].try_into().unwrap();
                let ct_x = x25519(scalar, X25519_BASEPOINT_BYTES);
                assert_eq!(ct[CT_LEN..], ct_x);
                let (ss_m, _) = mlkem::encaps_internal(
                    bytes[..EK_LEN].try_into().unwrap(),
                    coins[..32].try_into().unwrap(),
                )
                .unwrap();
                let expected = Sha3_256::new()
                    .chain_update(ss_m)
                    .chain_update(x25519(scalar, pk_x))
                    .chain_update(ct_x)
                    .chain_update(pk_x)
                    .chain_update([0x5c, 0x2e, 0x2f, 0x2f, 0x5e, 0x5c])
                    .finalize();
                assert_eq!(ss.as_slice(), expected.as_slice());
            }
        }
    } else {
        let ct = field(&mut bytes);
        let parsed = SecretKey::from_bytes(bytes);
        if let Some(sk) = check_key(parsed, bytes.len() == SECRET_KEY_LEN) {
            assert_eq!(sk.to_bytes().as_slice(), bytes);
            std::hint::black_box(hybrid::decapsulate(&sk, &ct).unwrap());
        }
    }
});
