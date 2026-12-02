//! Official NIST ACVP test vectors for ML-KEM-768 and ML-KEM-1024 (usnistgov/ACVP-Server,
//! gen-val/json-files/ML-KEM-*-FIPS203/internalProjection.json).

use qum::{Error, mlkem, mlkem1024};

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

fn arr<const L: usize>(s: &str) -> [u8; L] {
    unhex(s).try_into().unwrap()
}

fn check_acvp<const EK: usize, const DK: usize, const CT: usize>(
    vectors: &str,
    keygen: impl Fn(&[u8; 32], &[u8; 32]) -> ([u8; EK], [u8; DK]),
    encaps: impl Fn(&[u8; EK], &[u8; 32]) -> Result<([u8; 32], [u8; CT]), Error>,
    decaps: impl Fn(&[u8; DK], &[u8; CT]) -> Result<[u8; 32], Error>,
) {
    let mut counts = [0usize; 5];
    for (lineno, line) in vectors.lines().enumerate() {
        let f: Vec<&str> = line.split(' ').collect();
        let ctx = format!("line {}", lineno + 1);
        match f[0] {
            "keygen" => {
                let (ek, dk) = keygen(&arr(f[1]), &arr(f[2]));
                assert_eq!(ek.to_vec(), unhex(f[3]), "{ctx}");
                assert_eq!(dk.to_vec(), unhex(f[4]), "{ctx}");
                counts[0] += 1;
            }
            "encap" => {
                let (ek, dk) = (arr(f[1]), arr(f[2]));
                let (k, c) = encaps(&ek, &arr(f[3])).unwrap();
                assert_eq!(c.to_vec(), unhex(f[4]), "{ctx}");
                assert_eq!(k.to_vec(), unhex(f[5]), "{ctx}");
                assert_eq!(decaps(&dk, &c).unwrap(), k, "{ctx}");
                counts[1] += 1;
            }
            "decap" => {
                let k = decaps(&arr(f[1]), &arr(f[2])).unwrap();
                assert_eq!(k.to_vec(), unhex(f[3]), "{ctx}");
                counts[2] += 1;
            }
            "ekcheck" => {
                let ek = unhex(f[1]);
                let ok = <[u8; EK]>::try_from(ek.as_slice())
                    .map(|ek| encaps(&ek, &[0; 32]).is_ok())
                    .unwrap_or(false);
                assert_eq!(ok, f[2] == "1", "{ctx}");
                counts[3] += 1;
            }
            "dkcheck" => {
                let dk = unhex(f[1]);
                let ok = <[u8; DK]>::try_from(dk.as_slice())
                    .map(|dk| !matches!(decaps(&dk, &[0; CT]), Err(Error::InvalidKey)))
                    .unwrap_or(false);
                assert_eq!(ok, f[2] == "1", "{ctx}");
                counts[4] += 1;
            }
            other => panic!("unknown vector type {other}"),
        }
    }
    assert_eq!(counts, [25, 25, 10, 10, 10]);
}

#[test]
fn acvp_ml_kem_768() {
    check_acvp(
        include_str!("data/acvp_mlkem768.txt"),
        mlkem::keygen_internal,
        mlkem::encaps_internal,
        mlkem::decaps,
    );
}

#[test]
fn acvp_ml_kem_1024() {
    check_acvp(
        include_str!("data/acvp_mlkem1024.txt"),
        mlkem1024::keygen_internal,
        mlkem1024::encaps_internal,
        mlkem1024::decaps,
    );
}
