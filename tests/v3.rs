#![cfg(feature = "std")]
use qum::{
    Error,
    keys::{Algorithm, PublicKey, SecretKey},
    v3::{self, Coins, Policy, Sender, SliceInput, Staging},
};

fn keys(alg: Algorithm, byte: u8) -> SecretKey {
    SecretKey::from_seed(alg, &vec![byte; alg.seed_len()]).unwrap()
}
fn coins(n: usize) -> Coins {
    Coins {
        file_key: [0x18; 32],
        file_id: [0xa3; 32],
        encapsulation: (0..n).map(|i| [i as u8 + 1; 64]).collect(),
        hedging: [0x45; 32],
    }
}

#[derive(Default)]
struct Sink {
    staged: Vec<u8>,
    committed: Vec<u8>,
    aborts: usize,
    fail: u8,
}
impl Staging for Sink {
    fn stage(&mut self, bytes: &[u8]) -> Result<(), Error> {
        self.staged.extend_from_slice(bytes);
        if self.fail == 1 {
            Err(Error::Format)
        } else {
            Ok(())
        }
    }
    fn flush(&mut self) -> Result<(), Error> {
        if self.fail == 2 {
            Err(Error::Format)
        } else {
            Ok(())
        }
    }
    fn commit(&mut self) -> Result<(), Error> {
        if self.fail == 3 {
            return Err(Error::Format);
        }
        self.committed.append(&mut self.staged);
        Ok(())
    }
    fn abort(&mut self) {
        self.aborts += 1;
        self.staged.clear();
    }
}

#[test]
fn multiple_recipients_strict_release_and_trailer() {
    let a = keys(Algorithm::XWing, 3);
    let b = keys(Algorithm::MlKem1024, 5);
    let r = [a.public_key().clone(), b.public_key().clone()];
    let msg = vec![0x75; 65537];
    for alg in [Algorithm::MlDsa65, Algorithm::MlDsa87] {
        let signer = keys(alg, 7);
        let pin = [signer.public_key().clone()];
        let policy = Policy {
            require_signature: true,
            senders: pin.to_vec(),
            ..Policy::default()
        };
        let file = v3::encrypt_bytes_derand(&r, Some(&signer), &coins(2), &msg).unwrap();
        for sk in [&a, &b] {
            let (sender, pt) = v3::decrypt_bytes(sk, &policy, &file).unwrap();
            assert_eq!(sender, Sender::Verified(*pin[0].fingerprint()));
            assert_eq!(pt, msg);
        }
        let mut early = Vec::new();
        assert!(
            v3::decrypt_unsigned_online(&a, &policy, &mut SliceInput::new(&file), &mut early)
                .is_err()
        );
        assert!(early.is_empty());
        let hdr = u32::from_be_bytes(file[6..10].try_into().unwrap()) as usize;
        let last = hdr + 4 + 65536 + 16;
        for bad in [
            file[..last].to_vec(),
            file[..file.len() - 1].to_vec(),
            [&file[..], &[0][..]].concat(),
            {
                let mut f = file.clone();
                *f.last_mut().unwrap() ^= 1;
                f
            },
            {
                let mut f = file.clone();
                f[last + 4] ^= 1;
                f
            },
        ] {
            let mut sink = Sink::default();
            assert!(
                v3::decrypt_staged(&a, &policy, &mut SliceInput::new(&bad), &mut sink).is_err()
            );
            assert!(sink.committed.is_empty() && sink.staged.is_empty());
            assert_eq!(sink.aborts, 1);
        }
        for fail in 1..=3 {
            let mut sink = Sink {
                fail,
                ..Sink::default()
            };
            assert!(
                v3::decrypt_staged(&a, &policy, &mut SliceInput::new(&file), &mut sink).is_err()
            );
            assert!(sink.committed.is_empty() && sink.staged.is_empty());
            assert_eq!(sink.aborts, 1);
        }
        assert!(v3::decrypt_bytes(&b, &Policy::default(), &file).is_err());
        let wrong = [keys(alg, 9).public_key().clone()];
        assert!(
            v3::decrypt_bytes(
                &b,
                &Policy {
                    senders: wrong.to_vec(),
                    ..Policy::default()
                },
                &file
            )
            .is_err()
        );
        let mut substituted =
            v3::encrypt_bytes_derand(&r, Some(&signer), &coins(2), &vec![0x74; msg.len()]).unwrap();
        let tail = last + 4 + 1 + 16;
        substituted[tail..].copy_from_slice(&file[tail..]);
        assert!(v3::decrypt_bytes(&a, &policy, &substituted).is_err());
    }
}

#[test]
fn policy_and_header_edits() {
    let a = keys(Algorithm::XWing, 8);
    let b = keys(Algorithm::MlKem1024, 9);
    let r = [a.public_key().clone(), b.public_key().clone()];
    let file = v3::encrypt_bytes_derand(&r, None, &coins(2), b"Hello").unwrap();
    let default = Policy::default();
    let header = u32::from_be_bytes(file[6..10].try_into().unwrap()) as usize;
    assert_eq!(header, 174 + 1172 + 1620 + 128 + 16 + 64);
    for off in [
        3,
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
        1346,
        1348,
        1350,
        2918,
        2966,
        header - 65,
        header - 1,
    ] {
        let mut bad = file.clone();
        bad[off] ^= 1;
        assert!(
            v3::decrypt_bytes(&a, &default, &bad).is_err(),
            "offset {off}"
        );
    }
    for kems in [&[1][..], &[2][..], &[]] {
        assert!(
            v3::decrypt_bytes(
                &a,
                &Policy {
                    kems: kems.to_vec(),
                    ..Policy::default()
                },
                &file
            )
            .is_err()
        );
    }
    for policy in [
        Policy {
            require_signature: true,
            ..Policy::default()
        },
        Policy {
            minimum_version: 4,
            ..Policy::default()
        },
        Policy {
            suites: vec![],
            ..Policy::default()
        },
    ] {
        assert!(v3::decrypt_bytes(&a, &policy, &file).is_err());
    }
    assert!(v3::decrypt_bytes(&keys(Algorithm::XWing, 7), &default, &file).is_err());
    let mut other_coins = coins(2);
    other_coins.file_id[0] ^= 0x80;
    let other = v3::encrypt_bytes_derand(&r, None, &other_coins, b"Hello").unwrap();
    let mut splice = file.clone();
    splice[174..1346].copy_from_slice(&other[174..1346]);
    assert!(v3::decrypt_bytes(&a, &default, &splice).is_err());
    let dup = [r[0].clone(), r[0].clone()];
    assert!(v3::encrypt_bytes_derand(&dup, None, &coins(2), b"").is_err());
    assert!(v3::encrypt_bytes_derand(&[], None, &coins(0), b"").is_err());
    let too_many: Vec<PublicKey> = (0..33).map(|_| r[0].clone()).collect();
    assert!(v3::encrypt_bytes_derand(&too_many, None, &coins(33), b"").is_err());
    let legacy = qum::hybrid::SecretKey::from_seed(&[8; 32]);
    let v2 = qum::stream::encrypt_bytes_derand(legacy.public_key(), &[3; 64], b"v2").unwrap();
    assert!(v3::decrypt_bytes(&a, &default, &v2).is_err());
    assert_eq!(
        v3::decrypt_bytes(
            &a,
            &Policy {
                minimum_version: 2,
                ..Policy::default()
            },
            &v2
        )
        .unwrap()
        .1,
        b"v2"
    );
    assert!(
        v3::decrypt_bytes(
            &a,
            &Policy {
                minimum_version: 2,
                require_signature: true,
                ..Policy::default()
            },
            &v2
        )
        .is_err()
    );
    let mut downgraded = file.clone();
    downgraded[3] = 2;
    assert!(
        v3::decrypt_bytes(
            &a,
            &Policy {
                minimum_version: 2,
                ..Policy::default()
            },
            &downgraded
        )
        .is_err()
    );
}

#[test]
fn suite_one_writer_sizes_at_registered_limits() {
    let xwing = keys(Algorithm::XWing, 9);
    let first = [xwing.public_key().clone()];
    let last = keys(Algorithm::MlKem1024, 31);
    let max: Vec<_> = (0..31)
        .map(|i| keys(Algorithm::MlKem1024, i).public_key().clone())
        .chain([last.public_key().clone()])
        .collect();
    for (recipients, local, expected) in [(&first[..], &xwing, 1490), (&max[..], &last, 54142)] {
        let file =
            v3::encrypt_bytes_derand(recipients, None, &coins(recipients.len()), b"").unwrap();
        assert_eq!(&file[6..10], &u32::to_be_bytes(expected));
        assert_eq!(file.len(), expected as usize + 20);
        assert_eq!(
            v3::decrypt_bytes(local, &Policy::default(), &file).unwrap(),
            (Sender::Unsigned, Vec::new())
        );
    }
}

#[test]
fn sender_pins_require_signatures_even_without_the_flag() {
    let recipient = keys(Algorithm::XWing, 8);
    let signer = keys(Algorithm::MlDsa65, 7);
    let recipients = [recipient.public_key().clone()];
    let v3 = v3::encrypt_bytes_derand(&recipients, None, &coins(1), b"unsigned").unwrap();
    let legacy = qum::hybrid::SecretKey::from_seed(&[8; 32]);
    let v2 = qum::stream::encrypt_bytes_derand(legacy.public_key(), &[3; 64], b"legacy").unwrap();

    let pins_only = Policy {
        minimum_version: 2,
        senders: vec![signer.public_key().clone()],
        require_signature: false,
        ..Policy::default()
    };
    let mut missing_pins = Policy::require_sender(Vec::new());
    missing_pins.minimum_version = 2;
    let compatibility = Policy {
        minimum_version: 2,
        ..Policy::default()
    };
    for (wire, expected) in [(&v3, b"unsigned".as_slice()), (&v2, b"legacy".as_slice())] {
        let (sender, plain) = v3::decrypt_bytes(&recipient, &compatibility, wire).unwrap();
        assert_eq!(sender, Sender::Unsigned);
        assert_eq!(plain, expected);
        for policy in [&pins_only, &missing_pins] {
            assert!(v3::decrypt_bytes(&recipient, policy, wire).is_err());
            let mut sink = Sink::default();
            assert!(
                v3::decrypt_staged(&recipient, policy, &mut SliceInput::new(wire), &mut sink)
                    .is_err()
            );
            assert_eq!(sink.aborts, 1);
            assert!(sink.committed.is_empty());
            let mut online = Vec::new();
            assert!(
                v3::decrypt_unsigned_online(
                    &recipient,
                    policy,
                    &mut SliceInput::new(wire),
                    &mut online
                )
                .is_err()
            );
            assert!(online.is_empty());
        }
    }
    let signed =
        v3::encrypt_bytes_derand(&recipients, Some(&signer), &coins(1), b"signed").unwrap();
    assert_eq!(
        v3::decrypt_bytes(&recipient, &pins_only, &signed).unwrap(),
        (
            Sender::Verified(*signer.public_key().fingerprint()),
            b"signed".to_vec()
        )
    );
    assert!(v3::decrypt_bytes(&recipient, &missing_pins, &signed).is_err());
}

#[test]
fn authenticated_prefix_requires_online_opt_in() {
    let a = keys(Algorithm::XWing, 8);
    let msg = vec![56; 65536];
    let mut ct =
        v3::encrypt_bytes_derand(&[a.public_key().clone()], None, &coins(1), &msg).unwrap();
    *ct.last_mut().unwrap() ^= 16;
    let mut prefix = Vec::new();
    assert!(
        v3::decrypt_unsigned_online(
            &a,
            &Policy::default(),
            &mut SliceInput::new(&ct),
            &mut prefix
        )
        .is_err()
    );
    assert_eq!(prefix, msg);
    let mut sink = Sink::default();
    assert!(
        v3::decrypt_staged(&a, &Policy::default(), &mut SliceInput::new(&ct), &mut sink).is_err()
    );
    assert!(sink.committed.is_empty());
}
