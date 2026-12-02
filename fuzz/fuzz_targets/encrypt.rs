#![no_main]

use libfuzzer_sys::fuzz_target;
use qum::stream;
use qum_fuzz::{ESEED, FILE_KEY, file_input};

fuzz_target!(|input: &[u8]| {
    let (plaintext, reader) = file_input(input);
    let pk = FILE_KEY.public_key();
    let expected = stream::encrypt_bytes_derand(pk, &ESEED, plaintext).unwrap();
    let mut actual = Vec::new();
    stream::fuzz_encrypt_derand(pk, &ESEED, reader, &mut actual).unwrap();
    assert!(
        actual == expected,
        "stream encryption differs from in-memory encryption"
    );
});
