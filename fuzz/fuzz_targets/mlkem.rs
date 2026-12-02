#![no_main]

use libfuzzer_sys::fuzz_target;
use qum::mlkem::{self, DK_LEN, EK_LEN};
use qum_fuzz::{check_key, field, valid_ek};
use sha3::{Digest, Sha3_256};

fuzz_target!(|input: &[u8]| {
    let Some((&mode, mut bytes)) = input.split_first() else {
        return;
    };
    if mode & 1 == 0 {
        let ek = field::<EK_LEN>(&mut bytes);
        let m = field(&mut bytes);
        let result = std::hint::black_box(mlkem::encaps_internal(&ek, &m));
        check_key(result, valid_ek(&ek));
    } else {
        let mut dk = field::<DK_LEN>(&mut bytes);
        let ct = field(&mut bytes);
        let hash_offset = DK_LEN - 64;
        let hash = Sha3_256::digest(&dk[hash_offset - EK_LEN..hash_offset]);
        // Keep the arithmetic reachable when mutations alter the embedded ek.
        if mode & 2 != 0 {
            dk[hash_offset..hash_offset + 32].copy_from_slice(&hash);
        }
        let valid = hash[..] == dk[hash_offset..hash_offset + 32];
        let result = std::hint::black_box(mlkem::decaps(&dk, &ct));
        check_key(result, valid);
    }
});
