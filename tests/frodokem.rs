use frodo_kem_rs::{Algorithm, Ciphertext, DecryptionKey, EncryptionKey};
use qum::Error;
use qum::frodokem::{
    COINS_LEN, CT_LEN, PK_LEN, SEED_LEN, SK_LEN, SS_LEN, Workspace, decaps_internal,
    encaps_internal, keygen_internal,
};

const BASE_LEN: usize = SEED_LEN + COINS_LEN + PK_LEN + SK_LEN + CT_LEN + SS_LEN;
const CASE: &[u8; BASE_LEN + 3 * SS_LEN] = include_bytes!("data/frodokem/case0.bin");
const EDITS: [usize; 3] = [21503, 21631, 21695];

fn same(field: &str, actual: &[u8], expected: &[u8]) {
    assert_eq!(actual.len(), expected.len(), "{field} length");
    if let Some(i) = actual.iter().zip(expected).position(|(a, b)| a != b) {
        assert_eq!(actual[i], expected[i], "{field}[{i}]");
    }
}

struct Buffers {
    work: Workspace,
    pk: Vec<u8>,
    sk: Vec<u8>,
    ct: Vec<u8>,
    ss: [u8; SS_LEN],
}

impl Buffers {
    fn new() -> Self {
        Self {
            work: Workspace::new(),
            pk: vec![0; PK_LEN],
            sk: vec![0; SK_LEN],
            ct: vec![0; CT_LEN],
            ss: [0; SS_LEN],
        }
    }

    fn run(&mut self, seed: &[u8; SEED_LEN], coins: &[u8; COINS_LEN]) {
        keygen_internal(seed, &mut self.pk, &mut self.sk, &mut self.work).unwrap();
        encaps_internal(&self.pk, coins, &mut self.ct, &mut self.ss, &mut self.work).unwrap();
    }

    fn check_record(&mut self, record: &[u8]) {
        let (seed, rest) = record.split_first_chunk::<SEED_LEN>().unwrap();
        let (coins, rest) = rest.split_first_chunk::<COINS_LEN>().unwrap();
        let (pk, rest) = rest.split_at(PK_LEN);
        let (sk, rest) = rest.split_at(SK_LEN);
        let (ct, ss) = rest.split_at(CT_LEN);

        self.run(seed, coins);
        same("public key", &self.pk, pk);
        same("secret key", &self.sk, sk);
        same("ciphertext", &self.ct, ct);
        same("encapsulated secret", &self.ss, ss);
        let mut opened = [0; SS_LEN];
        decaps_internal(sk, ct, &mut opened, &mut self.work).unwrap();
        same("decapsulated secret", &opened, ss);
    }
}

#[test]
fn reference_c_fixture() {
    let mut buffers = Buffers::new();
    buffers.check_record(&CASE[..BASE_LEN]);
    let mut opened = [0; SS_LEN];
    for (offset, expected) in EDITS.into_iter().zip(CASE[BASE_LEN..].chunks_exact(SS_LEN)) {
        buffers.ct[offset] ^= 1;
        decaps_internal(&buffers.sk, &buffers.ct, &mut opened, &mut buffers.work).unwrap();
        same("implicit rejection", &opened, expected);
        buffers.ct[offset] ^= 1;
    }
}

#[test]
fn differential_and_cross_decapsulation() {
    let reference = Algorithm::FrodoKem1344Shake;
    let mut buffers = Buffers::new();
    let (seed, rest) = CASE.split_first_chunk::<SEED_LEN>().unwrap();
    let (coins, _) = rest.split_first_chunk::<COINS_LEN>().unwrap();

    for case in 0..4u8 {
        let seed = seed.map(|x| x.wrapping_add(case));
        let coins = coins.map(|x| x ^ case);
        buffers.run(&seed, &coins);
        let (pk, sk) = reference.generate_keypair_from_seed(seed).unwrap();
        same("reference pk", &buffers.pk, pk.value());
        same("reference sk", &buffers.sk, sk.value());

        let our_pk = EncryptionKey::from_bytes(reference, &buffers.pk).unwrap();
        let (ct, ss) = our_pk
            .encapsulate(&coins[..SS_LEN], &coins[SS_LEN..])
            .unwrap();
        same("reference ct", &buffers.ct, ct.value());
        same("reference ss", &buffers.ss, ss.value());

        let mut opened = [0; SS_LEN];
        decaps_internal(sk.value(), ct.value(), &mut opened, &mut buffers.work).unwrap();
        same("QUM decapsulation", &opened, ss.value());

        let our_sk = DecryptionKey::from_bytes(reference, &buffers.sk).unwrap();
        let our_ct = Ciphertext::from_bytes(reference, &buffers.ct).unwrap();
        let opened = our_sk.decapsulate_shared_secret(&our_ct).unwrap();
        same("reference decapsulation", opened.value(), &buffers.ss);

        let mut opened = [0; SS_LEN];
        for offset in EDITS {
            buffers.ct[offset] ^= 1;
            let ct = Ciphertext::from_bytes(reference, &buffers.ct).unwrap();
            let expected = our_sk.decapsulate_shared_secret(&ct).unwrap();
            decaps_internal(&buffers.sk, &buffers.ct, &mut opened, &mut buffers.work).unwrap();
            same("reference implicit rejection", &opened, expected.value());
            buffers.ct[offset] ^= 1;
        }
    }
}

#[test]
fn length_errors_preserve_outputs() {
    let mut work = Workspace::new();
    let mut pk = vec![1; PK_LEN + 1];
    let mut sk = vec![2; SK_LEN + 1];
    let mut ct = vec![3; CT_LEN + 1];
    let mut ss = [4; SS_LEN];

    for offset in [-1, 1] {
        let bad_pk = PK_LEN.checked_add_signed(offset).unwrap();
        let bad_sk = SK_LEN.checked_add_signed(offset).unwrap();
        let bad_ct = CT_LEN.checked_add_signed(offset).unwrap();
        assert!(matches!(
            keygen_internal(
                &[0; SEED_LEN],
                &mut pk[..bad_pk],
                &mut sk[..SK_LEN],
                &mut work
            ),
            Err(Error::InvalidKey)
        ));
        assert!(matches!(
            keygen_internal(
                &[0; SEED_LEN],
                &mut pk[..PK_LEN],
                &mut sk[..bad_sk],
                &mut work
            ),
            Err(Error::InvalidKey)
        ));
        assert!(matches!(
            encaps_internal(
                &pk[..bad_pk],
                &[0; COINS_LEN],
                &mut ct[..CT_LEN],
                &mut ss,
                &mut work
            ),
            Err(Error::InvalidKey)
        ));
        assert!(matches!(
            encaps_internal(
                &pk[..PK_LEN],
                &[0; COINS_LEN],
                &mut ct[..bad_ct],
                &mut ss,
                &mut work
            ),
            Err(Error::InvalidKey)
        ));
        assert!(matches!(
            decaps_internal(&sk[..bad_sk], &ct[..CT_LEN], &mut ss, &mut work),
            Err(Error::InvalidKey)
        ));
        assert!(matches!(
            decaps_internal(&sk[..SK_LEN], &ct[..bad_ct], &mut ss, &mut work),
            Err(Error::InvalidKey)
        ));
    }
    assert!(pk.iter().all(|&x| x == 1));
    assert!(sk.iter().all(|&x| x == 2));
    assert!(ct.iter().all(|&x| x == 3));
    assert_eq!(ss, [4; SS_LEN]);
}

#[cfg(all(feature = "alloc", feature = "rng"))]
#[test]
fn allocating_wrappers() {
    use qum::frodokem::{decaps, encaps, keygen};

    let keys = keygen().unwrap();
    let enc = encaps(&keys.public_key).unwrap();
    let opened = decaps(&keys.secret_key, &enc.ciphertext).unwrap();
    assert_eq!(*opened, *enc.shared_secret);
    assert!(matches!(encaps(&[]), Err(Error::InvalidKey)));
    assert!(matches!(
        decaps(&keys.secret_key, &[]),
        Err(Error::InvalidKey)
    ));
}

#[test]
#[ignore = "requires downloading the pinned upstream KAT archive"]
fn upstream_kats() {
    let file =
        std::env::var_os("QUM_FRODOKEM_KATS").expect("run scripts/frodokem-reference.py qualify");
    let data = std::fs::read(file).unwrap();
    assert_eq!(data.len(), 100 * BASE_LEN);
    let mut buffers = Buffers::new();
    for (i, record) in data.chunks_exact(BASE_LEN).enumerate() {
        println!("FrodoKEM-1344-SHAKE KAT record {i}");
        buffers.check_record(record);
    }
}

#[test]
#[ignore = "release benchmark"]
fn generic_bench() {
    use std::hint::black_box;
    use std::time::Instant;

    fn time(mut function: impl FnMut()) -> f64 {
        const RUNS: u32 = 10;
        let mut batches = [0.; 9];
        for batch in &mut batches {
            let start = Instant::now();
            for _ in 0..RUNS {
                function();
            }
            *batch = 1e3 * start.elapsed().as_secs_f64() / f64::from(RUNS);
        }
        batches.sort_by(f64::total_cmp);
        batches[batches.len() / 2]
    }

    let mut b = Buffers::new();
    let (seed, rest) = CASE.split_first_chunk::<SEED_LEN>().unwrap();
    let (coins, _) = rest.split_first_chunk::<COINS_LEN>().unwrap();
    let keygen = time(|| {
        keygen_internal(black_box(seed), &mut b.pk, &mut b.sk, &mut b.work).unwrap();
        black_box((&b.pk, &b.sk));
    });
    let encaps = time(|| {
        encaps_internal(black_box(&b.pk), coins, &mut b.ct, &mut b.ss, &mut b.work).unwrap();
        black_box((&b.ct, &b.ss));
    });
    let decaps = time(|| {
        decaps_internal(black_box(&b.sk), &b.ct, &mut b.ss, &mut b.work).unwrap();
        black_box(&b.ss);
    });
    println!("Workspace: {} bytes", size_of::<Workspace>());
    println!("FrodoKEM-1344-SHAKE generic ms/op: {keygen:.3} / {encaps:.3} / {decaps:.3}");
}
