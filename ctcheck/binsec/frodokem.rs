//! Link the actual deterministic FrodoKEM primitive and its private kernels.

use qum::frodokem::{
    COINS_LEN, CT_LEN, PK_LEN, SEED_LEN, SK_LEN, SS_LEN, Workspace, decaps_internal,
    encaps_internal, keygen_internal,
};
use std::hint::black_box;

fn main() {
    let mut work = Workspace::new();
    let mut pk = vec![0; PK_LEN];
    let mut sk = vec![0; SK_LEN];
    let mut ct = vec![0; CT_LEN];
    let mut ss = [0; SS_LEN];
    keygen_internal(black_box(&[0; SEED_LEN]), &mut pk, &mut sk, &mut work).unwrap();
    encaps_internal(&pk, black_box(&[0; COINS_LEN]), &mut ct, &mut ss, &mut work).unwrap();
    let mut opened = [0; SS_LEN];
    decaps_internal(&sk, &ct, &mut opened, &mut work).unwrap();
    assert_eq!(opened, ss);
}
