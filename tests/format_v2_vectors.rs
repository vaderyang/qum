//! Generate and check the canonical interoperability JSON without a test-only JSON dependency.
#![cfg(feature = "alloc")]

use std::fmt::Write;

use qum::{Error, PublicKey, SecretKey, stream};

const HEADER: usize = 1124;
const CHUNK: usize = 65536;
const SEALED_CHUNK: usize = CHUNK + 16;
const MULTI: usize = 2 * CHUNK + 7;
const LENGTHS: [usize; 6] = [0, 1, CHUNK - 1, CHUNK, CHUNK + 1, MULTI];

#[derive(Clone, Copy)]
enum Mutation {
    Xor { offset: usize, mask: u8 },
    Truncate { length: usize },
    Append { byte: u8 },
}

impl Mutation {
    fn apply(self, file: &mut Vec<u8>) {
        match self {
            Self::Xor { offset, mask } => file[offset] ^= mask,
            Self::Truncate { length } => {
                assert!(length < file.len());
                file.truncate(length);
            }
            Self::Append { byte } => file.push(byte),
        }
    }

    fn json(self) -> String {
        match self {
            Self::Xor { offset, mask } => {
                format!(r#"{{"op": "xor", "offset": {offset}, "mask": {mask}}}"#)
            }
            Self::Truncate { length } => format!(r#"{{"op": "truncate", "length": {length}}}"#),
            Self::Append { byte } => format!(r#"{{"op": "append", "byte": {byte}}}"#),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Expected {
    Format,
    Decryption,
}

struct InvalidCase {
    id: &'static str,
    base: usize,
    mutation: Mutation,
    error: Expected,
    prefix: usize,
}

const INVALID: [InvalidCase; 10] = [
    InvalidCase {
        id: "legacy-version",
        base: 0,
        mutation: Mutation::Xor { offset: 3, mask: 3 },
        error: Expected::Format,
        prefix: 0,
    },
    InvalidCase {
        id: "unsupported-version",
        base: 0,
        mutation: Mutation::Xor { offset: 3, mask: 1 },
        error: Expected::Format,
        prefix: 0,
    },
    InvalidCase {
        id: "short-header",
        base: 0,
        mutation: Mutation::Truncate { length: HEADER - 1 },
        error: Expected::Format,
        prefix: 0,
    },
    InvalidCase {
        id: "short-tag",
        base: 0,
        mutation: Mutation::Truncate {
            length: HEADER + 15,
        },
        error: Expected::Decryption,
        prefix: 0,
    },
    InvalidCase {
        id: "kem-ciphertext-tampered",
        base: 1,
        mutation: Mutation::Xor { offset: 4, mask: 1 },
        error: Expected::Decryption,
        prefix: 0,
    },
    InvalidCase {
        id: "first-chunk-tag-tampered",
        base: MULTI,
        mutation: Mutation::Xor {
            offset: HEADER + CHUNK,
            mask: 1,
        },
        error: Expected::Decryption,
        prefix: 0,
    },
    InvalidCase {
        id: "second-chunk-tag-tampered",
        base: MULTI,
        mutation: Mutation::Xor {
            offset: HEADER + SEALED_CHUNK + CHUNK,
            mask: 1,
        },
        error: Expected::Decryption,
        prefix: CHUNK,
    },
    InvalidCase {
        id: "final-chunk-tag-tampered",
        base: MULTI,
        mutation: Mutation::Xor {
            offset: HEADER + 2 * SEALED_CHUNK + 7,
            mask: 1,
        },
        error: Expected::Decryption,
        prefix: 2 * CHUNK,
    },
    InvalidCase {
        id: "missing-empty-final-chunk",
        base: CHUNK,
        mutation: Mutation::Truncate {
            length: HEADER + SEALED_CHUNK,
        },
        error: Expected::Decryption,
        prefix: CHUNK,
    },
    InvalidCase {
        id: "trailing-byte",
        base: MULTI,
        mutation: Mutation::Append { byte: 0 },
        error: Expected::Decryption,
        prefix: 2 * CHUNK,
    },
];

fn hex(bytes: &[u8]) -> String {
    let mut encoded = String::with_capacity(2 * bytes.len());
    for byte in bytes {
        write!(encoded, "{byte:02x}").unwrap();
    }
    encoded
}

fn check_error<T>(id: &str, result: Result<T, Error>, expected: Expected) {
    let actual = match result {
        Err(Error::Format) => Expected::Format,
        Err(Error::Decryption) => Expected::Decryption,
        Err(err) => panic!("{id}: unexpected error {err:?}"),
        Ok(_) => panic!("{id}: accepted invalid file"),
    };
    assert_eq!(actual, expected, "{id}");
}

#[test]
fn format_v2_vectors() {
    let seed: [u8; 32] = std::array::from_fn(|i| i as u8);
    let eseed: [u8; 64] = std::array::from_fn(|i| (i + 32) as u8);
    let sk = SecretKey::from_bytes(&seed).unwrap();
    let public = sk.public_key().encode();
    let pk = PublicKey::from_bytes(&public).unwrap();
    assert_eq!(*sk.to_bytes(), seed);
    let multiplier = 131;
    let addend = 7;
    let modulus = 256;

    let mut json = format!(
        concat!(
            "{{\n  \"format_version\": 2,\n",
            "  \"recipient_seed_hex\": \"{}\",\n",
            "  \"recipient_public_key_hex\": \"{}\",\n",
            "  \"eseed_hex\": \"{}\",\n",
            "  \"plaintext_pattern\": {{\"multiplier\": {}, \"addend\": {}, \"modulus\": {}}},\n",
            "  \"valid\": [\n"
        ),
        hex(&seed),
        hex(&public),
        hex(&eseed),
        multiplier,
        addend,
        modulus
    );

    let plaintext: Vec<u8> = (0..MULTI)
        .map(|i| ((multiplier * i + addend) % modulus) as u8)
        .collect();
    let files = LENGTHS.map(|len| {
        let data = &plaintext[..len];
        let file = stream::encrypt_bytes_derand(&pk, &eseed, data).unwrap();
        assert_eq!(file.len(), HEADER + len + 16 * (len / CHUNK + 1));
        assert_eq!(
            stream::decrypt_bytes(&sk, &file).unwrap(),
            data,
            "len = {len}"
        );
        #[cfg(feature = "std")]
        {
            let mut output = Vec::new();
            stream::decrypt(&sk, &file[..], &mut output).unwrap();
            assert_eq!(output, data, "len = {len}");
        }

        writeln!(
            json,
            "    {{\"plaintext_len\": {len}, \"ciphertext_hex\": ["
        )
        .unwrap();
        for (index, line) in file.chunks(128).enumerate() {
            let comma = if (index + 1) * 128 < file.len() {
                ","
            } else {
                ""
            };
            writeln!(json, "      \"{}\"{comma}", hex(line)).unwrap();
        }
        let comma = if len == MULTI { "" } else { "," };
        writeln!(json, "    ]}}{comma}").unwrap();
        file
    });

    json.push_str("  ],\n  \"invalid\": [\n");
    for (index, case) in INVALID.iter().enumerate() {
        let base = LENGTHS.iter().position(|&len| len == case.base).unwrap();
        let mut file = files[base].clone();
        case.mutation.apply(&mut file);
        check_error(case.id, stream::decrypt_bytes(&sk, &file), case.error);
        #[cfg(feature = "std")]
        {
            let mut output = Vec::new();
            check_error(
                case.id,
                stream::decrypt(&sk, &file[..], &mut output),
                case.error,
            );
            assert_eq!(output, &plaintext[..case.prefix], "{}", case.id);
        }
        let comma = if index + 1 < INVALID.len() { "," } else { "" };
        writeln!(
            json,
            concat!(
                "    {{\"id\": \"{}\", \"base_plaintext_len\": {}, \"mutation\": {}, ",
                "\"expected_error\": \"{:?}\", \"authenticated_prefix_len\": {}}}{}"
            ),
            case.id,
            case.base,
            case.mutation.json(),
            case.error,
            case.prefix,
            comma
        )
        .unwrap();
    }
    json.push_str("  ]\n}\n");

    let fixture = include_str!("data/format-v2-vectors.json");
    if std::env::var("QUM_UPDATE_FORMAT_V2_VECTORS").as_deref() == Ok("1") {
        std::fs::write(
            concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/tests/data/format-v2-vectors.json"
            ),
            json,
        )
        .unwrap();
    } else if json != fixture {
        let first_difference = json
            .bytes()
            .zip(fixture.bytes())
            .position(|(actual, expected)| actual != expected)
            .unwrap_or_else(|| json.len().min(fixture.len()));
        panic!("format v2 fixture differs at JSON byte {first_difference}");
    }
}
