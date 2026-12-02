//! The reference producer uses independent implementations of every primitive.
//! Run with QUM_UPDATE_V3=1 to regenerate the test-only binary fixtures and manifests.
#![cfg(feature = "std")]
use chacha20poly1305::{
    ChaCha20Poly1305, KeyInit,
    aead::{Aead, Payload},
};
use fips204::traits::{KeyGen, SerDes, Signer};
use ml_kem::{DecapsulationKey768, DecapsulationKey1024, KeyExport};
use qum::{
    Error,
    keys::{Algorithm, Protection, PublicKey, SecretKey, secret_parameters},
    v3::{self, Coins, Policy, Sender, SliceInput, Staging},
};
use sha3::{Digest, Sha3_256, Sha3_512};
use shake::{
    Shake256,
    digest::{ExtendableOutput, Update, XofReader},
};
use slh_dsa::signature::Keypair;
use std::{fmt::Write as _, fs, path::PathBuf};
use x25519_dalek::{X25519_BASEPOINT_BYTES, x25519};

struct Case {
    name: &'static str,
    id: u8,
    length: usize,
    kems: &'static [u16],
    sig: u16,
}
const CASES: &[Case] = &[
    Case {
        name: "x-empty",
        id: 0,
        length: 0,
        kems: &[1],
        sig: 0,
    },
    Case {
        name: "k-one",
        id: 1,
        length: 1,
        kems: &[2],
        sig: 0x101,
    },
    Case {
        name: "mixed-short",
        id: 2,
        length: 65535,
        kems: &[1, 2],
        sig: 0x102,
    },
    Case {
        name: "mixed-full",
        id: 3,
        length: 65536,
        kems: &[2, 1],
        sig: 0,
    },
    Case {
        name: "x-over",
        id: 4,
        length: 65537,
        kems: &[1],
        sig: 0x101,
    },
    Case {
        name: "maximum-audience",
        id: 5,
        length: 131085,
        kems: &[
            1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1,
            2, 1, 2,
        ],
        sig: 0x102,
    },
    Case {
        name: "x-slh128s",
        id: 7,
        length: 13,
        kems: &[1],
        sig: 0x103,
    },
    Case {
        name: "k-composite",
        id: 8,
        length: 33,
        kems: &[2],
        sig: 0x106,
    },
];

fn shake<const N: usize>(msg: &[u8]) -> [u8; N] {
    let mut h = Shake256::default();
    h.update(msg);
    let mut out = [0; N];
    h.finalize_xof().read(&mut out);
    out
}
fn seeded<const N: usize>(id: u8, role: u8, index: u8) -> [u8; N] {
    shake(&[b"QUM v3 test seeds\0".as_slice(), &[id, role, index]].concat())
}
fn h(msg: &[u8]) -> [u8; 64] {
    Sha3_512::digest(msg).into()
}
fn mac(k: &[u8], msg: &[u8]) -> [u8; 64] {
    let mut inner = [0x36; 72];
    let mut outer = [0x5c; 72];
    for i in 0..k.len() {
        inner[i] ^= k[i];
        outer[i] ^= k[i];
    }
    h(&[&outer[..], &h(&[&inner[..], msg].concat())].concat())
}
fn derive(k: &[u8], label: &[u8], data: &[u8]) -> [u8; 32] {
    mac(k, &[label, data].concat())[..32].try_into().unwrap()
}
fn seal(k: &[u8; 32], n: &[u8; 12], aad: &[u8], plain: &[u8]) -> Vec<u8> {
    ChaCha20Poly1305::new(k.into())
        .encrypt(n.into(), Payload { msg: plain, aad })
        .unwrap()
}
fn qpk(id: u16, raw: &[u8]) -> Vec<u8> {
    [
        b"QPK\x01".as_slice(),
        &id.to_be_bytes(),
        &(raw.len() as u16).to_be_bytes(),
        raw,
    ]
    .concat()
}
fn fp(key: &[u8]) -> [u8; 64] {
    h(&[b"QUM public key fingerprint v1\0".as_slice(), key].concat())
}
fn signer_seed(case: &Case) -> Vec<u8> {
    match case.sig {
        0x103 => seeded::<48>(case.id, 3, 0).to_vec(),
        0x106 => [
            seeded::<32>(case.id, 3, 0).as_slice(),
            &seeded::<96>(case.id, 7, 0),
        ]
        .concat(),
        _ => seeded::<32>(case.id, 3, 0).to_vec(),
    }
}

const FILE_CONTEXT: &[u8] = b"QUM-v3 file signature";
const COMPOSITE_CONTEXT: &[u8] = b"QUM-v3 composite signature";

#[derive(Clone, Copy)]
struct SignInput<'a> {
    msg: &'a [u8],
    ctx: &'a [u8],
    hedge: &'a [u8; 32],
}

fn ml_signature(id: u16, seed: &[u8], input: Option<SignInput<'_>>) -> (Vec<u8>, Vec<u8>) {
    macro_rules! sign {
        ($set:ident) => {{
            let (pk, sk) = fips204::$set::KG::keygen_from_seed(seed.try_into().unwrap());
            let sig = input.map_or_else(Vec::new, |i| {
                sk.try_sign_with_seed(i.hedge, i.msg, i.ctx)
                    .unwrap()
                    .to_vec()
            });
            (pk.into_bytes().to_vec(), sig)
        }};
    }
    match id {
        0x101 => sign!(ml_dsa_65),
        0x102 => sign!(ml_dsa_87),
        _ => unreachable!(),
    }
}

fn slh_signature<P: slh_dsa::ParameterSet>(
    seed: &[u8],
    input: Option<SignInput<'_>>,
) -> (Vec<u8>, Vec<u8>) {
    let n = seed.len() / 3;
    let sk =
        slh_dsa::SigningKey::<P>::slh_keygen_internal(&seed[..n], &seed[n..2 * n], &seed[2 * n..]);
    let sig = input.map_or_else(Vec::new, |i| {
        sk.try_sign_with_context(i.msg, i.ctx, Some(&i.hedge[..n]))
            .unwrap()
            .to_bytes()
            .to_vec()
    });
    (sk.verifying_key().to_bytes().to_vec(), sig)
}

fn signature(
    id: u16,
    seed: &[u8],
    input: Option<SignInput<'_>>,
    second_hedge: &[u8; 32],
) -> (Vec<u8>, Vec<u8>) {
    match id {
        0 => (Vec::new(), Vec::new()),
        0x101 | 0x102 => ml_signature(id, seed, input),
        0x103 => slh_signature::<slh_dsa::Shake128s>(seed, input),
        0x104 => slh_signature::<slh_dsa::Shake192s>(seed, input),
        0x105 => slh_signature::<slh_dsa::Shake256s>(seed, input),
        0x106 => {
            let message = input.map(|i| {
                [
                    b"QUM-v3 composite signature\0".as_slice(),
                    &id.to_be_bytes(),
                    i.msg,
                ]
                .concat()
            });
            let input = input.zip(message.as_deref()).map(|(i, msg)| SignInput {
                msg,
                ctx: COMPOSITE_CONTEXT,
                hedge: i.hedge,
            });
            let (ml_pk, ml_sig) = ml_signature(0x102, &seed[..32], input);
            let (slh_pk, slh_sig) = slh_signature::<slh_dsa::Shake256s>(
                &seed[32..],
                input.map(|i| SignInput {
                    hedge: second_hedge,
                    ..i
                }),
            );
            ([ml_pk, slh_pk].concat(), [ml_sig, slh_sig].concat())
        }
        _ => unreachable!(),
    }
}
fn recipient(id: u16, seed: &[u8], coins: &[u8; 64]) -> (Vec<u8>, Vec<u8>, [u8; 32]) {
    let m: [u8; 32] = coins[..32].try_into().unwrap();
    if id == 2 {
        let s: [u8; 64] = seed.try_into().unwrap();
        let dk = DecapsulationKey1024::from_seed(s.into());
        let ek = dk.encapsulation_key();
        let (c, k) = ek.encapsulate_deterministic(&m.into());
        (qpk(id, &ek.to_bytes()), c.to_vec(), k.into())
    } else {
        let expanded: [u8; 96] = shake(seed);
        let s: [u8; 64] = expanded[..64].try_into().unwrap();
        let dk = DecapsulationKey768::from_seed(s.into());
        let ek = dk.encapsulation_key();
        let (c, k) = ek.encapsulate_deterministic(&m.into());
        let pkx = x25519(expanded[64..].try_into().unwrap(), X25519_BASEPOINT_BYTES);
        let ex = coins[32..].try_into().unwrap();
        let ctx = x25519(ex, X25519_BASEPOINT_BYTES);
        let dh = x25519(ex, pkx);
        let ss = Sha3_256::digest(
            [
                k.as_slice(),
                &dh,
                &ctx,
                &pkx,
                &[0x5c, 0x2e, 0x2f, 0x2f, 0x5e, 0x5c],
            ]
            .concat(),
        );
        (
            qpk(id, &[ek.to_bytes().as_slice(), &pkx].concat()),
            [c.as_slice(), &ctx].concat(),
            ss.into(),
        )
    }
}
fn hex(bs: &[u8]) -> String {
    let mut text = String::with_capacity(2 * bs.len());
    for b in bs {
        write!(text, "{b:02x}").unwrap();
    }
    text
}
fn field(manifest: &mut String, name: &str, bytes: &[u8]) {
    writeln!(manifest, "{name} {}", hex(bytes)).unwrap();
}
fn plaintext(n: usize) -> Vec<u8> {
    (0..n).map(|i| (i * 131 + 7) as u8).collect()
}

fn reference(c: &Case) -> (String, Vec<u8>) {
    reference_with(c, |i| i)
}

fn reference_with(c: &Case, key_index: impl Fn(usize) -> usize) -> (String, Vec<u8>) {
    let file_key: [u8; 32] = seeded(c.id, 1, 0);
    let file_id: [u8; 32] = seeded(c.id, 2, 0);
    let seed = signer_seed(c);
    let hedge: [u8; 32] = seeded(c.id, 4, 0);
    let slh_hedge: [u8; 32] = seeded(c.id, 8, 0);
    let mut log = String::new();
    writeln!(log, "case {} {} {}", c.id, c.length, c.sig).unwrap();
    field(&mut log, "file_key", &file_key);
    field(&mut log, "file_id", &file_id);
    let sender = if c.sig == 0 {
        [0; 64]
    } else {
        field(&mut log, "sign_seed", &seed);
        field(&mut log, "hedge", &hedge);
        if c.sig == 0x106 {
            field(&mut log, "slh_hedge", &slh_hedge);
        }
        let (raw, _) = signature(c.sig, &seed, None, &slh_hedge);
        match c.sig {
            0x103 => field(&mut log, "slh_public", &raw),
            0x106 => field(&mut log, "slh_public", &raw[2592..]),
            _ => {}
        }
        fp(&qpk(c.sig, &raw))
    };
    let key_commit = h(&[
        b"QUM-v3 file key commitment\0".as_slice(),
        &1u16.to_be_bytes(),
        &file_id,
        &file_key,
    ]
    .concat());
    let mut desc = Vec::new();
    let mut audience = Vec::new();
    let mut shared = Vec::new();
    for (i, &id) in c.kems.iter().enumerate() {
        let seed: [u8; 64] = seeded(c.id, 5, key_index(i) as u8);
        let seed = &seed[..if id == 1 { 32 } else { 64 }];
        let coins: [u8; 64] = seeded(c.id, 6, i as u8);
        let (pk, ct, ss) = recipient(id, seed, &coins);
        let f = fp(&pk);
        writeln!(
            log,
            "recipient {id} {} {} {}",
            hex(seed),
            hex(&coins),
            hex(&f)
        )
        .unwrap();
        desc.push([&id.to_be_bytes()[..], &(ct.len() as u16).to_be_bytes(), &ct].concat());
        audience.extend_from_slice(&f);
        shared.push(ss);
    }
    let n = c.kems.len();
    let size = 174 + desc.iter().map(Vec::len).sum::<usize>() + 48 * n + 64 * n + 16 + 64;
    let mut header = [
        b"QUM\x03".as_slice(),
        &1u16.to_be_bytes(),
        &(size as u32).to_be_bytes(),
        &(n as u16).to_be_bytes(),
        &c.sig.to_be_bytes(),
        &file_id,
        &sender,
        &key_commit,
    ]
    .concat();
    let core = h(&[b"QUM-v3 header core\0".as_slice(), &header, &desc.concat()].concat());
    field(&mut log, "commitment", &key_commit);
    field(&mut log, "core", &core);
    for (i, d) in desc.iter().enumerate() {
        let context = [
            &core[..],
            &(i as u16).to_be_bytes(),
            &c.kems[i].to_be_bytes(),
            &audience[64 * i..64 * i + 64],
        ]
        .concat();
        let wk = derive(&shared[i], b"QUM-v3 stanza key\0", &context);
        let aad = [b"QUM-v3 stanza aad\0".as_slice(), &context].concat();
        let wrap = seal(&wk, &[0; 12], &aad, &file_key);
        writeln!(log, "wrap {} {}", hex(&aad), hex(&wrap)).unwrap();
        header.extend_from_slice(d);
        header.extend_from_slice(&wrap);
    }
    let ak = derive(&file_key, b"QUM-v3 audience key\0", &core);
    let sealed = seal(
        &ak,
        &[0; 12],
        &[b"QUM-v3 audience aad\0".as_slice(), &core].concat(),
        &audience,
    );
    header.extend_from_slice(&sealed);
    let hm = mac(
        &file_key,
        &[b"QUM-v3 header mac\0".as_slice(), &header].concat(),
    );
    header.extend_from_slice(&hm);
    assert_eq!(header.len(), size);
    let hh = h(&[b"QUM-v3 header hash\0".as_slice(), &header].concat());
    field(&mut log, "header_mac", &hm);
    field(&mut log, "header_hash", &hh);
    let payload = derive(&file_key, b"QUM-v3 payload key\0", &hh);
    let plain = plaintext(c.length);
    let mut records = Vec::new();
    for i in 0..=plain.len() / 65536 {
        let chunk = &plain[i * 65536..plain.len().min((i + 1) * 65536)];
        let mut nonce = [0; 12];
        nonce[3..11].copy_from_slice(&(i as u64).to_be_bytes());
        nonce[11] = u8::from(chunk.len() < 65536);
        let length = (chunk.len() as u32).to_be_bytes();
        records.extend_from_slice(&length);
        records.extend_from_slice(&seal(&payload, &nonce, &[&hh[..], &length].concat(), chunk));
    }
    let t = h(&[b"QUM-v3 payload transcript\0".as_slice(), &records].concat());
    field(&mut log, "transcript", &t);
    let message = [b"QUM-v3 signed envelope\0".as_slice(), &hh, &t].concat();
    let (_, sig) = signature(
        c.sig,
        &seed,
        Some(SignInput {
            msg: &message,
            ctx: FILE_CONTEXT,
            hedge: &hedge,
        }),
        &slh_hedge,
    );
    if !sig.is_empty() {
        if c.sig >= 0x103 {
            field(&mut log, "signature_hash", &h(&sig));
        } else {
            field(&mut log, "signature", &sig);
        }
    }
    (log, [header, records, sig].concat())
}

fn fixture_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/data/v3")
}

fn update_vectors() -> bool {
    std::env::var_os("QUM_UPDATE_V3").as_deref() == Some(std::ffi::OsStr::new("1"))
}

#[test]
fn frozen_files() {
    let root = fixture_dir();
    for case in CASES {
        let (manifest, file) = reference(case);
        let binary = root.join(format!("{}.qum", case.name));
        let info = root.join(format!("{}.txt", case.name));
        if update_vectors() {
            fs::write(&binary, &file).unwrap();
            fs::write(&info, &manifest).unwrap();
        }
        assert_eq!(fs::read_to_string(info).unwrap(), manifest);
        assert!(
            fs::read(binary).unwrap() == file,
            "{} reference ciphertext",
            case.name
        );
        let mut keys = Vec::new();
        let mut encapsulation = Vec::new();
        for (i, id) in case.kems.iter().enumerate() {
            let alg = Algorithm::from_id(*id).unwrap();
            let seed: [u8; 64] = seeded(case.id, 5, i as u8);
            keys.push(SecretKey::from_seed(alg, &seed[..alg.seed_len()]).unwrap());
            encapsulation.push(seeded(case.id, 6, i as u8));
        }
        let public: Vec<_> = keys.iter().map(|k| k.public_key().clone()).collect();
        let signer = Algorithm::from_id(case.sig)
            .map(|alg| SecretKey::from_seed(alg, &signer_seed(case)).unwrap());
        let pins: Vec<_> = signer.iter().map(|s| s.public_key().clone()).collect();
        let policy = Policy {
            senders: pins.to_vec(),
            ..Policy::default()
        };
        let coins = Coins {
            file_key: seeded(case.id, 1, 0),
            file_id: seeded(case.id, 2, 0),
            hedging: seeded(case.id, 4, 0),
            encapsulation,
        };
        let plain = plaintext(case.length);
        let sealed = if case.sig == 0x106 {
            v3::encrypt_bytes_derand_with_composite_hedging(
                &public,
                signer.as_ref().unwrap(),
                &coins,
                &seeded(case.id, 8, 0),
                &plain,
            )
        } else {
            v3::encrypt_bytes_derand(&public, signer.as_ref(), &coins, &plain)
        }
        .unwrap();
        assert!(sealed == file, "{} QUM ciphertext", case.name);
        for key in &keys {
            let (status, pt) = v3::decrypt_bytes(key, &policy, &file).unwrap();
            assert_eq!(
                status,
                signer
                    .as_ref()
                    .map_or(Sender::Unsigned, |s| Sender::Verified(
                        *s.public_key().fingerprint()
                    ))
            );
            assert!(pt == plain);
        }
    }
}

#[test]
fn frozen_signing_keys() {
    let passphrase = b"QUM v3 fixture password";
    let salt = [3; 16];
    let nonce = [4; 12];
    let mut wrap_key = [0; 32];
    argon2::Argon2::new(
        argon2::Algorithm::Argon2id,
        argon2::Version::V0x13,
        argon2::Params::new(65536, 3, 4, Some(32)).unwrap(),
    )
    .hash_password_into(passphrase, &salt, &mut wrap_key)
    .unwrap();
    let mut manifest = format!("unlock_key {}\n", hex(&wrap_key));
    for (id, seed_len) in [(0x103u16, 48), (0x104, 72), (0x105, 96), (0x106, 128)] {
        let seed = seeded::<128>(9, 1, id as u8);
        let seed = &seed[..seed_len];
        let (raw, _) = signature(id, seed, None, &[0; 32]);
        let encoded = qpk(id, &raw);
        let fingerprint = fp(&encoded);
        let mut locked = [
            b"QSK\x01".as_slice(),
            &id.to_be_bytes(),
            b"\x00\x01\x00\x00\x00\x13\x00\x01\x00\x00\x00\x00\x00\x03\x00\x00\x00\x04",
            &salt,
            &nonce,
        ]
        .concat();
        let aad = [b"QUM secret key v1\0".as_slice(), &locked].concat();
        locked.extend_from_slice(&seal(&wrap_key, &nonce, &aad, seed));
        writeln!(
            manifest,
            "key {id} {} {} {} {}",
            hex(seed),
            hex(&fingerprint),
            hex(&encoded),
            hex(&locked)
        )
        .unwrap();

        let alg = Algorithm::from_id(id).unwrap();
        let pk = PublicKey::parse(&encoded).unwrap();
        let sk = SecretKey::from_seed(alg, seed).unwrap();
        assert_eq!(pk.algorithm(), alg);
        assert_eq!(pk.fingerprint(), &fingerprint);
        assert_eq!(sk.public_key().as_bytes(), encoded);
        assert_eq!(
            sk.lock_with(passphrase, Protection::default(), &salt, &nonce)
                .unwrap(),
            locked
        );
        assert_eq!(
            secret_parameters(&locked).unwrap(),
            (alg, Protection::default())
        );
        assert!(secret_parameters(&locked[..locked.len() - 1]).is_err());
        assert!(SecretKey::from_seed(alg, &seed[..seed_len - 1]).is_err());
        assert_eq!(
            SecretKey::unlock(&locked, passphrase)
                .unwrap()
                .public_key()
                .as_bytes(),
            encoded
        );
    }
    let path = fixture_dir().join("signing-keys.txt");
    if update_vectors() {
        fs::write(&path, &manifest).unwrap();
    }
    assert_eq!(fs::read_to_string(path).unwrap(), manifest);
}

#[test]
fn composite_requires_both_components_under_the_composite_pin() {
    let case = CASES.iter().find(|c| c.sig == 0x106).unwrap();
    let file = fs::read(fixture_dir().join("k-composite.qum")).unwrap();
    let seed = signer_seed(case);
    let signer = SecretKey::from_seed(Algorithm::MlDsa87SlhDsaShake256s, &seed).unwrap();
    let standalone = SecretKey::from_seed(Algorithm::MlDsa87, &seed[..32]).unwrap();
    let recipient =
        SecretKey::from_seed(Algorithm::MlKem1024, &seeded::<64>(case.id, 5, 0)).unwrap();
    let pins = Policy::require_sender(vec![signer.public_key().clone()]);
    let standalone_pin = Policy::require_sender(vec![standalone.public_key().clone()]);
    let start = file.len() - 34419;
    let split = start + 4627;

    #[derive(Default)]
    struct Publication {
        staged: usize,
        aborted: bool,
    }
    impl Staging for Publication {
        fn stage(&mut self, bytes: &[u8]) -> Result<(), Error> {
            self.staged += bytes.len();
            Ok(())
        }
        fn flush(&mut self) -> Result<(), Error> {
            panic!("flushed on verification failure")
        }
        fn commit(&mut self) -> Result<(), Error> {
            panic!("published on verification failure")
        }
        fn abort(&mut self) {
            self.staged = 0;
            self.aborted = true;
        }
    }
    let reject = |bytes: &[u8], policy: &Policy, format_failure: bool| {
        let mut sink = Publication::default();
        let result = v3::decrypt_staged(&recipient, policy, &mut SliceInput::new(bytes), &mut sink);
        if format_failure {
            assert!(matches!(result, Err(Error::Format)), "{result:?}");
        } else {
            assert!(matches!(result, Err(Error::Decryption)), "{result:?}");
        }
        assert_eq!(sink.staged, 0);
        assert!(sink.aborted);
    };
    for end in [
        start,
        start + 1,
        split - 1,
        split,
        split + 1,
        file.len() - 1,
    ] {
        reject(&file[..end], &pins, true);
    }
    let without_ml = [&file[..start], &file[split..]].concat();
    reject(&without_ml, &pins, true);
    let swapped = [&file[..start], &file[split..], &file[start..split]].concat();
    reject(&swapped, &pins, false);
    for off in [start, split] {
        let mut bad = file.clone();
        bad[off] ^= 1;
        reject(&bad, &pins, false);
    }
    reject(&[file.as_slice(), &[0]].concat(), &pins, true);
    reject(&file, &standalone_pin, false);

    // Keep an authenticated composite header and a valid SLH component, but
    // substitute a pure standalone ML-DSA signature under the same ML key.
    let header_len = u32::from_be_bytes(file[6..10].try_into().unwrap()) as usize;
    let hh = h(&[b"QUM-v3 header hash\0".as_slice(), &file[..header_len]].concat());
    let t = h(&[
        b"QUM-v3 payload transcript\0".as_slice(),
        &file[header_len..start],
    ]
    .concat());
    let msg = [b"QUM-v3 signed envelope\0".as_slice(), &hh, &t].concat();
    let (_, standalone_sig) = ml_signature(
        0x102,
        &seed[..32],
        Some(SignInput {
            msg: &msg,
            ctx: FILE_CONTEXT,
            hedge: &seeded(case.id, 4, 0),
        }),
    );
    let relabeled = [&file[..start], &standalone_sig, &file[split..]].concat();
    reject(&relabeled, &pins, false);

    let mut wrong_role = file.clone();
    wrong_role[12..14].copy_from_slice(&2u16.to_be_bytes());
    reject(&wrong_role, &pins, true);
    wrong_role[12..14].copy_from_slice(&0x106u16.to_be_bytes());
    wrong_role[174..176].copy_from_slice(&0x106u16.to_be_bytes());
    reject(&wrong_role, &pins, true);
    assert!(qum::v3_bytes::recipients(signer.public_key().as_bytes()).is_err());

    let coins = Coins {
        file_key: [1; 32],
        file_id: [2; 32],
        encapsulation: vec![[3; 64]],
        hedging: [4; 32],
    };
    let recipients = std::slice::from_ref(recipient.public_key());
    let mut output = Vec::new();
    let mut input = SliceInput::new(b"test");
    assert!(matches!(
        v3::encrypt_derand(recipients, Some(&signer), &coins, &mut input, &mut output),
        Err(Error::InvalidKey)
    ));
    assert!(output.is_empty());
}

#[test]
#[ignore = "release benchmark"]
fn bench_v3_signing() {
    use std::time::Instant;

    let recipient = SecretKey::from_seed(Algorithm::XWing, &[7; 32]).unwrap();
    let recipients = std::slice::from_ref(recipient.public_key());
    let plain = plaintext(1024 * 1024);
    for alg in [
        Algorithm::SlhDsaShake128s,
        Algorithm::SlhDsaShake192s,
        Algorithm::SlhDsaShake256s,
        Algorithm::MlDsa87SlhDsaShake256s,
    ] {
        let signer = SecretKey::generate(alg).unwrap();
        let policy = Policy::require_sender(vec![signer.public_key().clone()]);
        let mut sealed = Vec::new();
        let mut opened = Vec::new();
        for round in 0..6 {
            let start = Instant::now();
            let file = v3::encrypt_bytes(recipients, Some(&signer), &plain).unwrap();
            let sign_time = start.elapsed();
            let start = Instant::now();
            let (sender, output) = v3::decrypt_bytes(&recipient, &policy, &file).unwrap();
            let verify_time = start.elapsed();
            assert_eq!(sender, Sender::Verified(*signer.public_key().fingerprint()));
            assert!(plain == output);
            if round != 0 {
                sealed.push(sign_time);
                opened.push(verify_time);
            }
        }
        sealed.sort_unstable();
        opened.sort_unstable();
        println!(
            "{alg:?}: encrypt + sign {:.3} ms, open + verify {:.3} ms",
            sealed[2].as_secs_f64() * 1e3,
            opened[2].as_secs_f64() * 1e3,
        );
    }
}

#[test]
fn frozen_authenticated_duplicate() {
    let case = Case {
        name: "duplicate-audience",
        id: 6,
        length: 0,
        kems: &[1, 1, 1],
        sig: 0,
    };
    let (manifest, wire) = reference_with(&case, |i| if i == 1 { 0 } else { i });
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/data/v3");
    let disk = root.join("duplicate-audience.qum");
    let info = root.join("duplicate-audience.txt");
    if std::env::var_os("QUM_UPDATE_V3").as_deref() == Some(std::ffi::OsStr::new("1")) {
        fs::write(&disk, &wire).unwrap();
        fs::write(&info, &manifest).unwrap();
    }
    assert_eq!(fs::read(info).unwrap(), manifest.as_bytes());
    assert!(fs::read(disk).unwrap() == wire);
    for i in [0, 2] {
        let seed: [u8; 64] = seeded(case.id, 5, i);
        let key = SecretKey::from_seed(Algorithm::XWing, &seed[..32]).unwrap();
        assert!(v3::decrypt_bytes(&key, &Policy::default(), &wire).is_err());
    }
}

#[test]
fn closed_registry_rejects_unknown_versions_suites_and_ids() {
    let file = include_bytes!("data/v3/mixed-short.qum");
    let key = SecretKey::from_seed(Algorithm::XWing, &seeded::<32>(2, 5, 0)).unwrap();
    let signer = SecretKey::from_seed(Algorithm::MlDsa87, &seeded::<32>(2, 3, 0)).unwrap();
    let qpk = signer.public_key().as_bytes();
    // Valid framing with dummy salt, nonce and sealed seed. Parsing only admits the KDF.
    let mut qsk = b"QSK\x01\x01\x02\x00\x01\x00\x00\x00\x13".to_vec();
    for cost in [65536u32, 3, 4] {
        qsk.extend_from_slice(&cost.to_be_bytes());
    }
    qsk.resize(100, 0);
    assert!(PublicKey::parse(qpk).is_ok());
    assert_eq!(
        secret_parameters(&qsk).unwrap(),
        (Algorithm::MlDsa87, Protection::default())
    );
    let policy = Policy {
        senders: vec![signer.public_key().clone()],
        ..Policy::default()
    };
    assert!(v3::decrypt_bytes(&key, &policy, file).is_ok());
    for line in include_str!("data/v3/registry-rejections.txt").lines() {
        if line.starts_with('#') {
            continue;
        }
        let fields: Vec<_> = line.split_whitespace().collect();
        let [kind, offset, hex] = fields[..] else {
            panic!("invalid registry fixture: {line}");
        };
        let original: &[u8] = match kind {
            "qum" => file,
            "qpk" => qpk,
            "qsk" => &qsk,
            _ => panic!("unknown registry fixture object: {kind}"),
        };
        let offset: usize = offset.parse().unwrap();
        let width = hex.len() / 2;
        let replacement = u32::from_str_radix(hex, 16).unwrap().to_be_bytes();
        let mut edited = original.to_vec();
        edited[offset..offset + width].copy_from_slice(&replacement[4 - width..]);
        match kind {
            "qum" => {
                // An allowlist cannot enable an unregistered or wrong-role ID.
                let id = u16::from_be_bytes([replacement[2], replacement[3]]);
                let permissive = Policy {
                    minimum_version: 2,
                    suites: vec![1, id],
                    kems: vec![1, 2, id],
                    senders: policy.senders.clone(),
                    ..Policy::default()
                };
                assert!(
                    matches!(
                        v3::decrypt_bytes(&key, &permissive, &edited),
                        Err(Error::Format)
                    ),
                    "{line}"
                );
            }
            "qpk" => assert!(
                matches!(PublicKey::parse(&edited), Err(Error::InvalidKey)),
                "{line}"
            ),
            "qsk" => {
                assert!(
                    matches!(secret_parameters(&edited), Err(Error::InvalidKey)),
                    "{line}"
                );
                assert!(
                    matches!(SecretKey::unlock(&edited, b"pw"), Err(Error::InvalidKey)),
                    "{line}"
                );
            }
            _ => unreachable!(),
        }
    }
    // The original file still fails admission if the peer's supported KEM is disabled.
    let disabled_peer = Policy {
        kems: vec![1],
        ..policy
    };
    assert!(matches!(
        v3::decrypt_bytes(&key, &disabled_peer, file),
        Err(Error::Format)
    ));
}
