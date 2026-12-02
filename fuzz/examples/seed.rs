//! Generate deterministic KEM pairs and file fixtures into a libFuzzer corpus.
use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use qum::hybrid;
use qum::mlkem;
use qum::stream::{CHUNK_LEN, encrypt_bytes_derand};
use qum_fuzz::{ESEED, FILE_KEY, SK_SEED};

fn seed(root: &Path, target: &str, name: &str, parts: &[&[u8]]) -> io::Result<()> {
    let dir = root.join(target);
    fs::create_dir_all(&dir)?;
    fs::write(dir.join(format!("{name}.seed")), parts.concat())
}

fn main() -> io::Result<()> {
    let root = std::env::args_os()
        .nth(1)
        .map(PathBuf::from)
        .unwrap_or_else(|| Path::new(env!("CARGO_MANIFEST_DIR")).join("corpus"));
    let pk = FILE_KEY.public_key();
    // Single byte, interrupted read followed by a full read, then 16 KiB.
    let schedule = [3, 1, 255, 128];
    for (name, len) in [
        ("empty", 0),
        ("short", 31),
        ("exact", CHUNK_LEN),
        ("multi", 2 * CHUNK_LEN + 5),
    ] {
        let pt: Vec<_> = (0..len).map(|i| (i * 131 + 7) as u8).collect();
        let mut file = encrypt_bytes_derand(pk, &ESEED, &pt).unwrap();
        seed(&root, "encrypt", name, &[&schedule, &pt])?;
        seed(&root, "decrypt", name, &[&schedule, &file])?;
        if name == "multi" {
            *file.last_mut().unwrap() ^= 1;
            seed(&root, "decrypt", "bad-final-tag", &[&schedule, &file])?;
        }
    }

    let (ek, dk) = mlkem::keygen_internal(&[1; 32], &[2; 32]);
    let m = [3; 32];
    let (_, ct) = mlkem::encaps_internal(&ek, &m).unwrap();
    seed(&root, "mlkem", "encaps", &[&[0], &ek, &m])?;
    seed(&root, "mlkem", "decaps", &[&[1], &dk, &ct])?;

    let (_, ct) = hybrid::encapsulate_derand(pk, &ESEED).unwrap();
    seed(&root, "xwing", "public", &[&[0], &ESEED, &pk.encode()])?;
    seed(&root, "xwing", "secret", &[&[1], &ct, &SK_SEED])
}
