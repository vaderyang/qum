//! Constant-time check (ctgrind method). Run via `./run.sh`: secrets are
//! marked undefined for valgrind's memcheck, so any secret-dependent branch
//! or memory access is reported as an error. Input and release classifications
//! are specified in ctcheck/POLICY.md. Calls to public() on plaintext or
//! shared secrets below are confined to post-call test assertions.

use qum::hybrid::{self, CIPHERTEXT_LEN, SecretKey};
use qum::{Error, frodokem, mldsa, mlkem, mlkem1024, slhdsa, stream};

unsafe extern "C" {
    fn ct_secret(p: *mut u8, n: usize);
    fn ct_public(p: *const u8, n: usize);
    fn qum_ct_declassify(p: *const u8, n: usize);
    fn ct_check_releases(rho: usize, ek768: usize, ek1024: usize, verdict: usize);
    fn ct_check_frodo_releases(seed_a: usize, pk: usize, ct: usize);
    fn ct_check_dsa_sign(k: usize);
    fn ct_expect_slh_randomizer(p: *const u8, n: usize);
    fn ct_check_slh_sign();
    fn ct_expect_v3_slh_randomizer(n: usize, ml_rows: usize);
    fn ct_check_v3_slh_sign(p: *const u8);
}

/// Takes `&mut` so the compiler must assume the bytes changed and reload
/// them from (now "undefined") memory instead of reusing register copies.
fn secret(b: &mut [u8]) {
    unsafe { ct_secret(b.as_mut_ptr(), b.len()) }
}

fn public(b: &mut [u8]) {
    unsafe { ct_public(b.as_ptr(), b.len()) }
}

fn declassify(b: &[u8]) {
    // SAFETY: The slice is live for the call. The C hook only reads these
    // bytes and updates shadow state and counters on the harness's main thread.
    unsafe { qum_ct_declassify(b.as_ptr(), b.len()) }
}

#[inline(never)]
fn leaky_branch(b: u8) -> u32 {
    if b > 127 { b as u32 * 3 } else { 7 }
}

/// Inputs come from /dev/urandom at run time so the compiler cannot
/// constant-fold them past the point where they are marked secret.
fn runtime<const N: usize>() -> [u8; N] {
    use std::io::Read;
    let mut b = [0u8; N];
    std::fs::File::open("/dev/urandom")
        .unwrap()
        .read_exact(&mut b)
        .unwrap();
    b
}

fn check_frodokem() {
    use frodokem::{COINS_LEN, CT_LEN, PK_LEN, SEED_LEN, SK_LEN, SS_LEN, Workspace};

    let mut work = Workspace::new();
    let mut seed = runtime::<SEED_LEN>();
    let mut pk = vec![0; PK_LEN];
    let mut sk = vec![0; SK_LEN];
    secret(&mut seed);
    frodokem::keygen_internal(&seed, &mut pk, &mut sk, &mut work).unwrap();
    unsafe { ct_check_frodo_releases(1, 1, 0) };
    eprintln!("[ct] FrodoKEM-1344-SHAKE keygen");

    let mut coins = runtime::<COINS_LEN>();
    let mut ct = vec![0; CT_LEN];
    let mut ss = [0; SS_LEN];
    secret(&mut coins);
    frodokem::encaps_internal(&pk, &coins, &mut ct, &mut ss, &mut work).unwrap();
    unsafe { ct_check_frodo_releases(0, 0, 1) };
    eprintln!("[ct] FrodoKEM-1344-SHAKE encaps");

    // The whole expanded key is marked, including the public key copy.
    secret(&mut sk);
    let mut opened = [0; SS_LEN];
    frodokem::decaps_internal(&sk, &ct, &mut opened, &mut work).unwrap();
    unsafe { ct_check_frodo_releases(0, 0, 0) };
    public(&mut opened);
    public(&mut ss);
    assert_eq!(opened, ss);
    for offset in [21503, 21631, CT_LEN - 1] {
        ct[offset] ^= 1;
        frodokem::decaps_internal(&sk, &ct, &mut opened, &mut work).unwrap();
        unsafe { ct_check_frodo_releases(0, 0, 0) };
        public(&mut opened);
        assert_ne!(opened, ss);
        ct[offset] ^= 1;
    }
    eprintln!("[ct] FrodoKEM-1344-SHAKE decaps (valid, c1, c2 and salt edits)");
}

fn check_mlkem<const EK: usize, const DK: usize, const CT: usize>(
    name: &str,
    keygen: impl Fn(&[u8; 32], &[u8; 32]) -> ([u8; EK], [u8; DK]),
    encaps: impl Fn(&[u8; EK], &[u8; 32]) -> Result<([u8; 32], [u8; CT]), Error>,
    decaps: impl Fn(&[u8; DK], &[u8; CT]) -> Result<[u8; 32], Error>,
) {
    let dk_pke = EK - 32;

    // ML-KEM key generation: d, z secret.
    let (mut d, mut z): ([u8; 32], [u8; 32]) = (runtime(), runtime());
    secret(&mut d);
    secret(&mut z);
    let (ek, mut dk) = keygen(&d, &z);
    unsafe { ct_check_releases(1, usize::from(EK == 1184), usize::from(EK == 1568), 0) };
    eprintln!("[ct] {name} keygen");

    // ML-KEM encapsulation: m secret, ek public.
    let mut m: [u8; 32] = runtime();
    secret(&mut m);
    let (mut ss, mut ct) = encaps(&ek, &m).unwrap();
    public(&mut ct);
    eprintln!("[ct] {name} encaps");

    // ML-KEM decapsulation of a valid and of a tampered ciphertext: the
    // secret parts of dk (s and z) are secret; ek and H(ek) inside dk are public.
    let mut bad = ct;
    bad[runtime::<1>()[0] as usize] ^= 1;
    let mut bad_tail = ct;
    bad_tail[CT - 1] ^= 1;
    for c in [ct, bad, bad_tail] {
        secret(&mut dk[..dk_pke]);
        secret(&mut dk[DK - 32..]);
        let mut k = decaps(&dk, &c).unwrap();
        public(&mut k);
        public(&mut ss);
        assert_eq!(k == ss, c == ct);
    }
    // A malformed raw key may reject early based on the public stored hash.
    dk[DK - 33] ^= 1;
    assert!(matches!(decaps(&dk, &ct), Err(Error::InvalidKey)));
    unsafe { ct_check_releases(0, 0, 0, 0) };
    eprintln!("[ct] {name} decaps (valid + implicit rejection + public hash error)");
}

fn check_mldsa_signing() {
    use mldsa::ParameterSet::{MlDsa44, MlDsa65, MlDsa87};
    for (set, k) in [(MlDsa44, 4), (MlDsa65, 6), (MlDsa87, 8)] {
        let mut pk = vec![0; set.public_key_len()];
        let mut sk = vec![0; set.secret_key_len()];
        let mut sig = vec![0; set.signature_len()];
        mldsa::keygen_internal(set, &runtime(), &mut pk, &mut sk).unwrap();
        let mut message = runtime::<256>();
        let mut rnd = runtime::<32>();
        secret(&mut sk);
        secret(&mut rnd);
        secret(&mut message);
        mldsa::sign_internal(set, &sk, &message, &rnd, &mut sig).unwrap();
        unsafe { ct_check_dsa_sign(k) };
        public(&mut sig);
        public(&mut message);
        assert!(mldsa::verify_internal(set, &pk, &message, &sig));
    }
    eprintln!("[ct] ML-DSA-44/65/87 signing");
}

fn check_v3_lookup() {
    use qum::{
        keys::{Algorithm, SecretKey},
        v3::{self, Coins, Policy},
    };
    for alg in [Algorithm::XWing, Algorithm::MlKem1024] {
        let mut local_seed = runtime::<64>();
        let mut plain_seed = local_seed;
        // Import a secret-marked seed. The lookup uses its expanded secret parts.
        secret(&mut local_seed);
        let local = SecretKey::from_seed(alg, &local_seed[..alg.seed_len()]).unwrap();
        unsafe {
            ct_check_releases(
                1,
                usize::from(alg == Algorithm::XWing),
                usize::from(alg == Algorithm::MlKem1024),
                0,
            )
        };
        let public_local = SecretKey::from_seed(alg, &plain_seed[..alg.seed_len()]).unwrap();
        let other = SecretKey::from_seed(alg, &runtime::<64>()[..alg.seed_len()]).unwrap();
        let extra = SecretKey::from_seed(alg, &runtime::<64>()[..alg.seed_len()]).unwrap();
        let absent = SecretKey::from_seed(alg, &runtime::<64>()[..alg.seed_len()]).unwrap();
        unsafe {
            ct_check_releases(
                4,
                4 * usize::from(alg == Algorithm::XWing),
                4 * usize::from(alg == Algorithm::MlKem1024),
                0,
            )
        };
        let coins = Coins {
            file_key: runtime(),
            file_id: runtime(),
            hedging: [0; 32],
            encapsulation: vec![runtime(), runtime(), runtime()],
        };
        for pos in 0..4 {
            let mut keys = vec![
                other.public_key().clone(),
                extra.public_key().clone(),
                absent.public_key().clone(),
            ];
            if pos < 3 {
                keys[pos] = public_local.public_key().clone();
            }
            let file = v3::encrypt_bytes_derand(&keys, None, &coins, b"ct").unwrap();
            let opened = v3::decrypt_bytes(&local, &Policy::default(), &file);
            assert_eq!(v3::ctcheck_wrap_count(), 3);
            assert_eq!(opened.is_ok(), pos < 3);
            if let Ok((_, mut msg)) = opened {
                public(&mut msg);
                assert_eq!(msg, b"ct");
            }
            // An empty/absent match still checks all three compatible wraps and the audience.
            // Only the aggregate header verdict and, on success, the final record verdict are released.
            unsafe { ct_check_releases(0, 0, 0, 1 + usize::from(pos < 3)) };
        }
        plain_seed.fill(0);
    }
    // The independent negative fixture has valid wraps at indices zero and one for this seed.
    let manifest = include_str!("../../tests/data/v3/duplicate-audience.txt");
    let seed_hex = manifest
        .lines()
        .find(|line| line.starts_with("recipient "))
        .unwrap()
        .split_whitespace()
        .nth(2)
        .unwrap();
    let mut seed = [0; 32];
    for (i, byte) in seed.iter_mut().enumerate() {
        *byte = u8::from_str_radix(&seed_hex[2 * i..2 * i + 2], 16).unwrap();
    }
    secret(&mut seed);
    let key = SecretKey::from_seed(Algorithm::XWing, &seed).unwrap();
    unsafe { ct_check_releases(1, 1, 0, 0) };
    let rejected = v3::decrypt_bytes(
        &key,
        &Policy::default(),
        include_bytes!("../../tests/data/v3/duplicate-audience.qum"),
    );
    assert!(rejected.is_err());
    assert_eq!(v3::ctcheck_wrap_count(), 3);
    unsafe { ct_check_releases(0, 0, 0, 1) };
    eprintln!("[ct] v3 first, middle, last, absent and duplicate recipients");
}

fn check_v3_unlock() {
    use qum::keys::{Algorithm, Protection, SecretKey};
    let key = SecretKey::from_seed(Algorithm::MlKem1024, &runtime::<64>()).unwrap();
    unsafe { ct_check_releases(1, 0, 1, 0) };
    let mut file = key
        .lock(b"ctcheck password", Protection::default())
        .unwrap();
    let opened = qum::keys::unlock_ctcheck(&file, b"ctcheck password", secret).unwrap();
    unsafe { ct_check_releases(1, 0, 1, 1) };
    assert_eq!(opened.public_key().as_bytes(), key.public_key().as_bytes());
    *file.last_mut().unwrap() ^= 1;
    assert!(qum::keys::unlock_ctcheck(&file, b"ctcheck password", secret).is_err());
    unsafe { ct_check_releases(0, 0, 0, 1) };
    eprintln!("[ct] QSK tag verdict and authenticated seed expansion");
}

fn check_slhdsa() {
    use slhdsa::ParameterSet::{Shake128f, Shake128s, Shake192f, Shake256f};
    for set in [Shake128s, Shake128f, Shake192f, Shake256f] {
        let mut seed = runtime::<96>();
        let n = set.randomness_len();
        let mut pk = vec![0; set.public_key_len()];
        let mut sk = vec![0; set.secret_key_len()];
        let mut sig = vec![0; set.signature_len()];
        secret(&mut seed[..3 * n]);
        slhdsa::keygen_from_seed(set, &seed[..3 * n], &mut pk, &mut sk).unwrap();
        unsafe { ct_check_releases(0, 0, 0, 0) };
        public(&mut pk);
        public(&mut sk[2 * n..]); // This suffix is the encoded public key.
        secret(&mut sk[..2 * n]);
        let message = runtime::<257>();
        let context = runtime::<255>();
        let mut rand = runtime::<32>();
        secret(&mut rand[..n]);
        unsafe { ct_expect_slh_randomizer(sig.as_ptr(), n) };
        if set == Shake128s {
            slhdsa::sign_deterministic(set, &sk, &message, &context, &mut sig).unwrap();
        } else {
            slhdsa::sign_with_randomness(set, &sk, &message, &context, &rand[..n], &mut sig)
                .unwrap();
        }
        unsafe { ct_check_slh_sign() };
        public(&mut sig);
        assert!(slhdsa::verify(set, &pk, &message, &context, &sig));
    }
    eprintln!("[ct] SLH-DSA-SHAKE-128s/128f/192f/256f keygen + signing");
}

fn check_v3_signing() {
    use qum::{
        keys::{Algorithm, SecretKey},
        v3::{self, Coins, Output, Policy, SliceInput},
    };

    struct CheckedTrailer {
        file: Vec<u8>,
        len: usize,
        slh_offset: usize,
        observed: bool,
    }
    impl Output for CheckedTrailer {
        fn write(&mut self, bytes: &[u8]) -> Result<(), Error> {
            if bytes.len() == self.len {
                assert!(!self.observed);
                unsafe {
                    ct_check_v3_slh_sign(bytes[self.slh_offset..].as_ptr());
                    ct_public(bytes.as_ptr(), bytes.len());
                }
                self.observed = true;
            }
            self.file.extend_from_slice(bytes);
            Ok(())
        }

        fn flush(&mut self) -> Result<(), Error> {
            assert!(self.observed);
            Ok(())
        }
    }

    let recipient = SecretKey::from_seed(Algorithm::XWing, &runtime::<32>()).unwrap();
    unsafe { ct_check_releases(1, 1, 0, 0) };
    let public_recipient = std::slice::from_ref(recipient.public_key());
    let plain = b"v3 SLH-DSA timing input";
    for (alg, n, ml_rows) in [
        (Algorithm::SlhDsaShake128s, 16, 0),
        (Algorithm::SlhDsaShake192s, 24, 0),
        (Algorithm::SlhDsaShake256s, 32, 0),
        (Algorithm::MlDsa87SlhDsaShake256s, 32, 8),
    ] {
        let mut seed = runtime::<128>();
        // Mark ML-DSA private material only after its variable-work expansion.
        let slh_seed_offset = if ml_rows == 0 { 0 } else { 32 };
        secret(&mut seed[slh_seed_offset..alg.seed_len()]);
        let mut signer = SecretKey::from_seed(alg, &seed[..alg.seed_len()]).unwrap();
        unsafe { ct_check_releases(0, 0, 0, 0) };
        signer.ctcheck_signing_parts(public, secret);
        // Encryption creates the public transcript, so only the signing coins
        // are marked here. KEM, lookup and AEAD have separate marked tests.
        let mut coins = Coins {
            file_key: runtime(),
            file_id: runtime(),
            encapsulation: vec![runtime()],
            hedging: runtime(),
        };
        let mut second = runtime::<32>();
        secret(&mut coins.hedging);
        secret(&mut second);
        let mut output = CheckedTrailer {
            file: Vec::new(),
            len: alg.signature_len().unwrap(),
            slh_offset: if ml_rows == 0 { 0 } else { 4627 },
            observed: false,
        };
        unsafe { ct_expect_v3_slh_randomizer(n, ml_rows) };
        let mut input = SliceInput::new(plain);
        if ml_rows == 0 {
            v3::encrypt_derand(
                public_recipient,
                Some(&signer),
                &coins,
                &mut input,
                &mut output,
            )
            .unwrap();
        } else {
            v3::encrypt_derand_with_composite_hedging(
                public_recipient,
                &signer,
                &coins,
                &second,
                &mut input,
                &mut output,
            )
            .unwrap();
        }
        let policy = Policy::require_sender(vec![signer.public_key().clone()]);
        let (sender, opened) = v3::decrypt_bytes(&recipient, &policy, &output.file).unwrap();
        unsafe { ct_check_releases(0, 0, 0, 2) };
        assert_eq!(
            sender,
            v3::Sender::Verified(*signer.public_key().fingerprint())
        );
        assert_eq!(opened, plain);
        eprintln!("[ct] v3 {alg:?} key expansion and signing");
    }
}

fn main() {
    qum::set_ct_declassify_hook(declassify);

    // Negative control: a deliberately secret-dependent branch must be caught.
    if std::env::var_os("CT_SELFTEST").is_some() {
        let mut k: [u8; 1] = runtime();
        secret(&mut k);
        let table: [u32; 256] = std::hint::black_box([0; 256]);
        let v = table[k[0] as usize] + leaky_branch(k[0]);
        std::hint::black_box(v);
        return;
    }

    let mut message: [u8; 257] = runtime();
    secret(&mut message);
    let mut digest = [0; 64];
    for n in [0, 3, 128, 257] {
        qum::kdf::blake2b_ctcheck(&message[..n], &mut digest);
        std::hint::black_box(&digest);
    }
    unsafe { ct_check_releases(0, 0, 0, 0) };
    eprintln!("[ct] BLAKE2b");

    check_mlkem(
        "ML-KEM-768",
        mlkem::keygen_internal,
        mlkem::encaps_internal,
        mlkem::decaps,
    );
    check_mlkem(
        "ML-KEM-1024",
        mlkem1024::keygen_internal,
        mlkem1024::encaps_internal,
        mlkem1024::decaps,
    );

    check_mldsa_signing();
    check_v3_lookup();
    check_v3_unlock();
    check_slhdsa();
    check_v3_signing();
    check_frodokem();

    // X-Wing: key expansion from a secret seed, encapsulation, decapsulation.
    let mut seed: [u8; 32] = runtime();
    secret(&mut seed);
    let sk = SecretKey::from_seed(&seed);
    unsafe { ct_check_releases(1, 1, 0, 0) };
    let pk = sk.public_key().clone();
    let mut eseed: [u8; 64] = runtime();
    secret(&mut eseed);
    let (mut ss, mut xct) = hybrid::encapsulate_derand(&pk, &eseed).unwrap();
    public(&mut xct);
    eprintln!("[ct] x-wing keygen + encaps");
    let mut xbad: [u8; CIPHERTEXT_LEN] = xct;
    xbad[1100] ^= 1;
    for c in [xct, xbad] {
        let mut k = hybrid::decapsulate(&sk, &c).unwrap();
        public(&mut k);
        public(&mut ss);
        assert_eq!(k == ss, c == xct);
    }
    unsafe { ct_check_releases(0, 0, 0, 0) };
    eprintln!("[ct] x-wing decaps");

    // Streaming encryption and decryption of a secret plaintext.
    let mut msg = runtime::<100_000>().to_vec();
    secret(&mut msg);
    // The deterministic entry point also propagates a marked payload key
    // through counter-zero key generation and the message keystream.
    let mut seeded = stream::encrypt_bytes_derand(&pk, &eseed, &msg).unwrap();
    unsafe { ct_check_releases(0, 0, 0, 0) };
    public(&mut seeded);
    let mut recovered = stream::decrypt_bytes(&sk, &seeded).unwrap();
    unsafe { ct_check_releases(0, 0, 0, 2) };
    public(&mut recovered);
    let mut enc = Vec::new();
    stream::encrypt(&pk, &msg[..], &mut enc).unwrap();
    unsafe { ct_check_releases(0, 0, 0, 0) };
    public(&mut enc);
    let mut dec = Vec::new();
    stream::decrypt(&sk, &enc[..], &mut dec).unwrap();
    unsafe { ct_check_releases(0, 0, 0, 2) };
    public(&mut dec);
    public(&mut msg);
    assert_eq!(recovered, msg);
    assert_eq!(dec, msg);
    *enc.last_mut().unwrap() ^= 1;
    let mut prefix = Vec::new();
    assert!(matches!(
        stream::decrypt(&sk, &enc[..], &mut prefix),
        Err(qum::Error::Decryption)
    ));
    assert_eq!(prefix.len(), stream::CHUNK_LEN);
    unsafe { ct_check_releases(0, 0, 0, 2) };

    // Now the first tag fails. Only its verdict may be released.
    enc[stream::MAGIC.len() + CIPHERTEXT_LEN + stream::CHUNK_LEN] ^= 1;
    prefix.clear();
    assert!(matches!(
        stream::decrypt(&sk, &enc[..], &mut prefix),
        Err(qum::Error::Decryption)
    ));
    assert!(prefix.is_empty());
    unsafe { ct_check_releases(0, 0, 0, 1) };
    eprintln!("[ct] stream encrypt + decrypt (first and final chunk failures)");
    eseed.fill(0);
}
