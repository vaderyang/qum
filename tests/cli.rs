#![cfg(feature = "std")]

use std::{fs, path::Path, process::Command};

use qum::{SecretKey, stream};

const PLAINTEXT: &[u8] = &[0x42; stream::CHUNK_LEN + 1];

#[test]
fn version_matches_the_crate() {
    let result = Command::new(env!("CARGO_BIN_EXE_qum"))
        .arg("--version")
        .output()
        .unwrap();
    assert!(result.status.success());
    assert_eq!(
        result.stdout,
        concat!("qum ", env!("CARGO_PKG_VERSION"), "\n").as_bytes()
    );
    assert!(result.stderr.is_empty());
}

fn with_dir(test: impl FnOnce(&Path)) {
    let dir =
        Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("cli-{}", getrandom::u64().unwrap()));
    fs::create_dir(&dir).unwrap();
    fs::write(dir.join("pass"), b"test password").unwrap();
    test(&dir);
    fs::remove_dir_all(dir).unwrap();
}

fn with_ciphertext(test: impl FnOnce(&Path)) {
    with_dir(|dir| {
        let seed = [7; 32];
        let sk = SecretKey::from_seed(&seed);
        let ciphertext =
            stream::encrypt_bytes_derand(sk.public_key(), &[9; 64], PLAINTEXT).unwrap();
        fs::write(dir.join("key.sec"), seed).unwrap();
        fs::write(dir.join("ciphertext"), ciphertext).unwrap();
        test(dir);
    });
}

#[test]
fn keygen_preserves_existing_public_key() {
    with_dir(|dir| {
        let public = dir.join("key.pub");
        fs::write(&public, b"keep me").unwrap();
        let result = Command::new(env!("CARGO_BIN_EXE_qum"))
            .current_dir(dir)
            .args(["keygen", "--passphrase-file", "pass", "key"])
            .output()
            .unwrap();
        assert!(!result.status.success());
        assert_eq!(fs::read(public).unwrap(), b"keep me");
        assert!(!dir.join("key.sec").try_exists().unwrap());
    });
}

#[cfg(target_os = "linux")]
#[test]
fn keygen_removes_both_keys_after_partial_write() {
    with_dir(|dir| {
        // Allow the wrapped seed but only the first part of its QPK file.
        // Ignoring SIGXFSZ makes the next write return EFBIG to the CLI.
        let result = Command::new("sh")
            .current_dir(dir)
            .args([
                "-c",
                r#"ulimit -f 1 && trap '' XFSZ && exec "$0" keygen --passphrase-file pass key"#,
            ])
            .arg(env!("CARGO_BIN_EXE_qum"))
            .output()
            .unwrap();
        assert_eq!(result.status.code(), Some(1));
        assert!(
            String::from_utf8_lossy(&result.stderr).contains("os error 27"),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        assert!(!dir.join("key.sec").try_exists().unwrap());
        assert!(!dir.join("key.pub").try_exists().unwrap());
    });
}

fn decrypt(dir: &Path) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_qum"))
        .current_dir(dir)
        .args(["decrypt", "--allow-v2", "key.sec", "ciphertext", "out"])
        .output()
        .unwrap()
}

#[test]
fn v3_signing_default_and_maximum_key_file_sizes() {
    use qum::keys::{
        Algorithm, MAX_PUBLIC_FILE_LEN, MAX_SECRET_FILE_LEN, PublicKey, secret_parameters,
    };
    with_dir(|dir| {
        let run = |args: &[&str]| {
            Command::new(env!("CARGO_BIN_EXE_qum"))
                .current_dir(dir)
                .args(args)
                .output()
                .unwrap()
        };
        let success = |args: &[&str]| {
            let result = run(args);
            assert!(
                result.status.success(),
                "{}",
                String::from_utf8_lossy(&result.stderr)
            );
        };
        success(&["keygen", "--sign", "--passphrase-file", "pass", "default"]);
        let default = fs::read(dir.join("default.sign.pub")).unwrap();
        assert_eq!(
            PublicKey::parse(&default).unwrap().algorithm(),
            Algorithm::MlDsa87
        );
        success(&[
            "keygen",
            "--sign",
            "mldsa87+slhdsa256s",
            "--passphrase-file",
            "pass",
            "pair",
        ]);
        let qsk = fs::read(dir.join("pair.sign.sec")).unwrap();
        let qpk = fs::read(dir.join("pair.sign.pub")).unwrap();
        assert_eq!(qsk.len(), MAX_SECRET_FILE_LEN);
        assert_eq!(qpk.len(), MAX_PUBLIC_FILE_LEN);
        assert_eq!(
            secret_parameters(&qsk).unwrap().0,
            Algorithm::MlDsa87SlhDsaShake256s
        );
        fs::write(dir.join("plain"), b"composite CLI").unwrap();
        success(&[
            "encrypt",
            "-r",
            "pair.pub",
            "--sign",
            "pair.sign.sec",
            "--passphrase-file",
            "pass",
            "plain",
            "file",
        ]);
        success(&[
            "decrypt",
            "--require-signer",
            "pair.sign.pub",
            "--passphrase-file",
            "pass",
            "pair.sec",
            "file",
            "opened",
        ]);
        assert_eq!(fs::read(dir.join("opened")).unwrap(), b"composite CLI");
        for (path, key) in [("big.sec", qsk), ("big.pub", qpk)] {
            fs::write(dir.join(path), [key.as_slice(), &[0]].concat()).unwrap();
        }
        let oversized_seed = run(&[
            "encrypt",
            "-r",
            "pair.pub",
            "--sign",
            "big.sec",
            "--passphrase-file",
            "pass",
            "plain",
            "rejected",
        ]);
        let oversized_pin = run(&[
            "decrypt",
            "--require-signer",
            "big.pub",
            "--passphrase-file",
            "pass",
            "pair.sec",
            "file",
            "rejected",
        ]);
        for result in [oversized_seed, oversized_pin] {
            assert!(!result.status.success());
            assert!(
                String::from_utf8_lossy(&result.stderr).contains("input exceeds its format limit")
            );
        }
        assert!(!dir.join("rejected").exists());
    });
}

#[test]
fn existing_partial_survives_failed_creation() {
    with_ciphertext(|dir| {
        let partial = dir.join("out.partial");
        fs::write(&partial, b"keep me").unwrap();
        assert!(!decrypt(dir).status.success());
        assert_eq!(fs::read(partial).unwrap(), b"keep me");
        assert!(!dir.join("out").try_exists().unwrap());
    });
}

#[test]
fn existing_output_survives_failed_reservation() {
    with_ciphertext(|dir| {
        let output = dir.join("out");
        fs::write(&output, b"keep me").unwrap();
        assert!(!decrypt(dir).status.success());
        assert_eq!(fs::read(output).unwrap(), b"keep me");
        assert!(!dir.join("out.partial").try_exists().unwrap());
    });
}

#[test]
fn bad_final_tag_removes_both_created_files() {
    with_ciphertext(|dir| {
        let input = dir.join("ciphertext");
        let mut ciphertext = fs::read(&input).unwrap();
        *ciphertext.last_mut().unwrap() ^= 1;
        fs::write(input, ciphertext).unwrap();
        assert!(!decrypt(dir).status.success());
        assert!(!dir.join("out").try_exists().unwrap());
        assert!(!dir.join("out.partial").try_exists().unwrap());
    });
}

#[test]
fn successful_decryption_installs_complete_output() {
    with_ciphertext(|dir| {
        let result = decrypt(dir);
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        assert_eq!(fs::read(dir.join("out")).unwrap(), PLAINTEXT);
        assert!(!dir.join("out.partial").try_exists().unwrap());
    });
}

#[test]
fn legacy_decryption_requires_explicit_policy() {
    with_ciphertext(|dir| {
        let out = Command::new(env!("CARGO_BIN_EXE_qum"))
            .current_dir(dir)
            .args(["decrypt", "key.sec", "ciphertext", "out"])
            .output()
            .unwrap();
        assert!(!out.status.success());
        assert!(!dir.join("out").exists());
    });
}

#[test]
fn signed_envelope_stages_file_and_stdout() {
    with_dir(|dir| {
        let run = |args: &[&str]| {
            Command::new(env!("CARGO_BIN_EXE_qum"))
                .current_dir(dir)
                .args(args)
                .output()
                .unwrap()
        };
        let ok = |args: &[&str]| {
            let o = run(args);
            assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
            o
        };
        ok(&[
            "keygen",
            "--alg",
            "xwing",
            "--sign",
            "mldsa65",
            "--passphrase-file",
            "pass",
            "a",
        ]);
        ok(&[
            "keygen",
            "--alg",
            "mlkem1024",
            "--passphrase-file",
            "pass",
            "b",
        ]);
        fs::write(dir.join("plain"), PLAINTEXT).unwrap();
        ok(&[
            "encrypt",
            "-r",
            "a.pub",
            "-r",
            "b.pub",
            "--sign",
            "a.sign.sec",
            "--passphrase-file",
            "pass",
            "plain",
            "message",
        ]);
        let mut open = [
            "decrypt",
            "--require-signer",
            "a.sign.pub",
            "--passphrase-file",
            "pass",
            "b.sec",
            "message",
            "out",
        ];
        ok(&open);
        assert_eq!(fs::read(dir.join("out")).unwrap(), PLAINTEXT);
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            assert_eq!(
                fs::metadata(dir.join("out")).unwrap().permissions().mode() & 0o777,
                0o600
            );
        }
        open[5] = "a.sec";
        open[7] = "-";
        assert_eq!(ok(&open).stdout, PLAINTEXT);
        let mut damaged = fs::read(dir.join("message")).unwrap();
        *damaged.last_mut().unwrap() ^= 1;
        fs::write(dir.join("message"), damaged).unwrap();
        let result = run(&open);
        assert!(!result.status.success());
        assert!(result.stdout.is_empty());
        ok(&["encrypt", "-r", "a.pub", "plain", "unsigned"]);
        open[6] = "unsigned";
        let result = run(&open);
        assert!(!result.status.success());
        assert!(result.stdout.is_empty());
        assert!(fs::read_dir(dir).unwrap().all(|e| {
            !e.unwrap()
                .file_name()
                .to_string_lossy()
                .ends_with(".partial")
        }));
    });
}

#[test]
fn explicit_import_preserves_a_seed_beginning_with_locked_magic() {
    with_dir(|dir| {
        let mut seed = [0x78; 32];
        seed[..4].copy_from_slice(b"QSK\x01");
        let legacy = SecretKey::from_seed(&seed);
        let wire =
            stream::encrypt_bytes_derand(legacy.public_key(), &[1; 64], b"migrated").unwrap();
        fs::write(dir.join("legacy"), seed).unwrap();
        fs::write(dir.join("legacy.pub"), legacy.public_key().to_bytes()).unwrap();
        fs::write(dir.join("old"), wire).unwrap();
        let run = |args: &[&str]| {
            Command::new(env!("CARGO_BIN_EXE_qum"))
                .current_dir(dir)
                .args(args)
                .output()
                .unwrap()
        };
        let bad = run(&["decrypt", "--allow-v2", "legacy", "old", "bad"]);
        assert!(!bad.status.success());
        assert!(!dir.join("bad").exists());
        assert!(
            run(&["import-v2", "--passphrase-file", "pass", "legacy", "new"])
                .status
                .success()
        );
        assert!(
            run(&["import-v2-public", "legacy.pub", "imported.pub"])
                .status
                .success()
        );
        assert_eq!(
            fs::read(dir.join("new.pub")).unwrap(),
            fs::read(dir.join("imported.pub")).unwrap()
        );
        let original = fs::read(dir.join("new.sec")).unwrap();
        fs::write(dir.join("wrong"), b"new password").unwrap();
        assert!(
            !run(&[
                "reprotect",
                "--passphrase-file",
                "wrong",
                "--new-passphrase-file",
                "pass",
                "new.sec"
            ])
            .status
            .success()
        );
        assert_eq!(original, fs::read(dir.join("new.sec")).unwrap());
        assert!(
            run(&[
                "reprotect",
                "--passphrase-file",
                "pass",
                "--new-passphrase-file",
                "wrong",
                "new.sec"
            ])
            .status
            .success()
        );
        assert_ne!(original, fs::read(dir.join("new.sec")).unwrap());
        assert!(
            run(&[
                "decrypt",
                "--allow-v2",
                "--passphrase-file",
                "wrong",
                "new.sec",
                "old",
                "out"
            ])
            .status
            .success()
        );
        assert_eq!(fs::read(dir.join("out")).unwrap(), b"migrated");
        let signer =
            qum::keys::SecretKey::from_seed(qum::keys::Algorithm::MlDsa65, &[7; 32]).unwrap();
        fs::write(dir.join("sender.pub"), signer.public_key().as_bytes()).unwrap();
        let result = run(&[
            "decrypt",
            "--allow-v2",
            "--require-signer",
            "sender.pub",
            "--passphrase-file",
            "wrong",
            "new.sec",
            "old",
            "blocked",
        ]);
        assert!(!result.status.success());
        assert!(!dir.join("blocked").exists());
        assert!(!dir.join("new.sec.partial").exists());
    });
}

fn reprotect(dir: &Path, path: &str) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_qum"))
        .current_dir(dir)
        .args([
            "reprotect",
            "--passphrase-file",
            "pass",
            "--new-passphrase-file",
            "new.pass",
            path,
        ])
        .output()
        .unwrap()
}

#[cfg(unix)]
fn assert_reprotect_rejects_link(link: impl FnOnce(&Path, &Path), message: &str) {
    use qum::keys::{Algorithm, Protection, SecretKey};

    with_dir(|dir| {
        let bytes = SecretKey::from_seed(Algorithm::XWing, &[7; 32])
            .unwrap()
            .lock(b"test password", Protection::default())
            .unwrap();
        fs::write(dir.join("new.pass"), b"new password").unwrap();
        let original = dir.join("key.sec");
        let alias = dir.join("alias.sec");
        fs::write(&original, &bytes).unwrap();
        link(&original, &alias);
        let result = reprotect(dir, "alias.sec");
        assert_eq!(result.status.code(), Some(1));
        let stderr = String::from_utf8_lossy(&result.stderr);
        assert!(stderr.contains(message), "{stderr}");
        assert_eq!(fs::read(original).unwrap(), bytes);
        assert_eq!(fs::read(alias).unwrap(), bytes);
        assert!(!dir.join("alias.sec.partial").exists());
    });
}

#[cfg(unix)]
#[test]
fn reprotect_rejects_symbolic_link() {
    assert_reprotect_rejects_link(
        |original, alias| std::os::unix::fs::symlink(original, alias).unwrap(),
        "cannot reprotect a symbolic link",
    );
}

#[cfg(unix)]
#[test]
fn reprotect_rejects_hard_link() {
    assert_reprotect_rejects_link(
        |original, alias| fs::hard_link(original, alias).unwrap(),
        "cannot reprotect a key file with multiple hard links",
    );
}

#[test]
fn reprotect_preserves_argon2id_costs() {
    use qum::keys::{Algorithm, Protection, SecretKey, secret_parameters};

    with_dir(|dir| {
        let protection = Protection {
            memory_kib: 128 * 1024,
            passes: 4,
            lanes: 2,
        };
        let sk = SecretKey::from_seed(Algorithm::XWing, &[7; 32]).unwrap();
        let original = sk.lock(b"test password", protection).unwrap();
        let path = dir.join("key.sec");
        fs::write(&path, &original).unwrap();
        fs::write(dir.join("new.pass"), b"new password").unwrap();

        let result = reprotect(dir, "key.sec");
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        let wrapped = fs::read(path).unwrap();
        assert_eq!(
            secret_parameters(&wrapped).unwrap(),
            (Algorithm::XWing, protection)
        );
        let reopened = SecretKey::unlock(&wrapped, b"new password").unwrap();
        assert_eq!(reopened.public_key().as_bytes(), sk.public_key().as_bytes());
        assert!(SecretKey::unlock(&wrapped, b"test password").is_err());
    });
}
