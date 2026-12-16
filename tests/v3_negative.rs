#![cfg(feature = "std")]
use qum::{
    keys::{Algorithm, SecretKey},
    v3::{self, Coins, Policy, Reader, Writer},
};
use std::io::{self, Read, Write};

#[cfg(target_os = "linux")]
#[test]
fn large_non_qum_input_rejects_without_input_sized_allocation() {
    use std::{env, process::Command};

    const CHILD: &str = "QUM_TEST_V3_ALLOCATION_CHILD";
    if env::var_os(CHILD).is_some() {
        let sk = key(Algorithm::XWing, 7);
        let file = vec![0x42; 64 * 1024 * 1024];
        assert!(matches!(
            v3::decrypt_bytes(&sk, &Policy::default(), &file),
            Err(qum::Error::Format)
        ));
        return;
    }

    // The 112 MiB address-space limit leaves room for the input and the test
    // runtime, but an additional 64 MiB plaintext reservation must fail.
    let result = Command::new("sh")
        .args([
            "-c",
            r#"ulimit -c 0 && ulimit -v 114688 && exec "$0" --exact large_non_qum_input_rejects_without_input_sized_allocation --test-threads=1"#,
        ])
        .arg(env::current_exe().unwrap())
        .env(CHILD, "1")
        .env("MALLOC_ARENA_MAX", "1")
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "{}\n{}",
        String::from_utf8_lossy(&result.stdout),
        String::from_utf8_lossy(&result.stderr)
    );
}

fn key(alg: Algorithm, byte: u8) -> SecretKey {
    SecretKey::from_seed(alg, &vec![byte; alg.seed_len()]).unwrap()
}
fn coins() -> Coins {
    Coins {
        file_key: [1; 32],
        file_id: [2; 32],
        encapsulation: vec![[3; 64], [4; 64]],
        hedging: [5; 32],
    }
}

#[test]
fn oversized_standard_read_is_an_io_error() {
    struct Oversized;
    impl Read for Oversized {
        fn read(&mut self, out: &mut [u8]) -> io::Result<usize> {
            Ok(out.len() + 1)
        }
    }
    let key = key(Algorithm::XWing, 7);
    let mut randomness = coins();
    randomness.encapsulation.truncate(1);
    let error = v3::encrypt_derand(
        std::slice::from_ref(key.public_key()),
        None,
        &randomness,
        &mut Reader(Oversized),
        &mut Writer(Vec::new()),
    )
    .unwrap_err();
    assert!(matches!(error, qum::Error::Io(e) if e.kind() == io::ErrorKind::InvalidData));
}

#[test]
fn all_field_boundaries_and_well_framed_header_edits_reject() {
    let a = key(Algorithm::XWing, 0x29);
    let b = key(Algorithm::MlKem1024, 0x25);
    let s = key(Algorithm::MlDsa65, 0x22);
    let recipients = [a.public_key().clone(), b.public_key().clone()];
    let policy = Policy {
        require_signature: true,
        senders: vec![s.public_key().clone()],
        ..Policy::default()
    };
    let file =
        v3::encrypt_bytes_derand(&recipients, Some(&s), &coins(), &vec![0xab; 65537]).unwrap();
    let hdr = u32::from_be_bytes(file[6..10].try_into().unwrap()) as usize;
    let r1 = hdr + 4 + 65536 + 16;
    let trailer = r1 + 4 + 1 + 16;
    // Truncate inside and exactly after each scalar, byte string, tag, wrap, and trailer.
    for end in [
        4,
        6,
        10,
        12,
        14,
        46,
        110,
        174,
        176,
        178,
        1298,
        1330,
        1346,
        1348,
        1350,
        2918,
        2950,
        2966,
        2966 + 128,
        2966 + 128 + 16,
        hdr,
        hdr + 4,
        hdr + 4 + 65536,
        r1,
        r1 + 4,
        r1 + 5,
        trailer,
        file.len(),
    ] {
        for cut in [end - 1, end].into_iter().filter(|n| *n < file.len()) {
            assert!(
                v3::decrypt_bytes(&a, &policy, &file[..cut]).is_err(),
                "truncation at {cut}"
            );
        }
    }
    let mut stripped = file.clone();
    // Keep the second stanza and remove the first stanza and its 64-byte audience entry.
    stripped.drain(174..1346);
    stripped.drain(174 + 1620..174 + 1620 + 64);
    stripped[6..10].copy_from_slice(&((hdr - 1172 - 64) as u32).to_be_bytes());
    stripped[10..12].copy_from_slice(&1u16.to_be_bytes());
    assert!(v3::decrypt_bytes(&b, &policy, &stripped).is_err());
    let mut wrong_len = file.clone();
    wrong_len[hdr..hdr + 4].copy_from_slice(&65537u32.to_be_bytes());
    assert!(v3::decrypt_bytes(&a, &policy, &wrong_len).is_err());
    let mut reordered = file[..hdr].to_vec();
    reordered.extend_from_slice(&file[r1..trailer]);
    reordered.extend_from_slice(&file[hdr..r1]);
    reordered.extend_from_slice(&file[trailer..]);
    assert!(v3::decrypt_bytes(&a, &policy, &reordered).is_err());
    let mut unsigned = file[..trailer].to_vec();
    unsigned[12..14].fill(0);
    unsigned[46..110].fill(0);
    assert!(v3::decrypt_bytes(&a, &Policy::default(), &unsigned).is_err());
    for garbage in [vec![0], vec![0; 3309]] {
        let mut extra = file.clone();
        extra.extend(garbage);
        assert!(v3::decrypt_bytes(&a, &policy, &extra).is_err());
    }
}

struct Fragmented<'a> {
    bytes: &'a [u8],
    step: usize,
    interrupt: bool,
}
impl Read for Fragmented<'_> {
    fn read(&mut self, out: &mut [u8]) -> io::Result<usize> {
        self.interrupt = !self.interrupt;
        if self.interrupt {
            return Err(io::ErrorKind::Interrupted.into());
        }
        let n = out.len().min(self.step).min(self.bytes.len());
        out[..n].copy_from_slice(&self.bytes[..n]);
        self.bytes = &self.bytes[n..];
        Ok(n)
    }
}
#[derive(Default)]
struct Partial(Vec<u8>);
impl Write for Partial {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        let n = 13.min(bytes.len());
        self.0.extend_from_slice(&bytes[..n]);
        Ok(n)
    }
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}
#[test]
fn arbitrary_read_and_write_fragmentation_has_the_same_bytes() {
    let a = key(Algorithm::MlKem1024, 7);
    let b = key(Algorithm::XWing, 8);
    let s = key(Algorithm::MlDsa87, 9);
    let r = [a.public_key().clone(), b.public_key().clone()];
    let data = (0..65538).map(|i| i as u8).collect::<Vec<_>>();
    let expected = v3::encrypt_bytes_derand(&r, Some(&s), &coins(), &data).unwrap();
    for step in [1, 71, 8192, 65536] {
        let mut out = Partial::default();
        v3::encrypt_derand(
            &r,
            Some(&s),
            &coins(),
            &mut Reader(Fragmented {
                bytes: &data,
                step,
                interrupt: false,
            }),
            &mut Writer(&mut out),
        )
        .unwrap();
        assert!(out.0 == expected);
    }
}
