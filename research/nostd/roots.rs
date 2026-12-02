//! Link roots for measuring the Rust API with unknown inputs and caller-owned return slots.
//! These Rust-ABI entries are for static inspection. A board supplies its own startup.
#![no_std]
#![no_main]

use qum::{Error, PublicKey, SecretKey, frodokem, hybrid, mlkem, mlkem1024};

#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    loop {
        core::hint::spin_loop();
    }
}

#[unsafe(no_mangle)]
pub fn ml_keygen(d: &[u8; 32], z: &[u8; 32]) -> ([u8; mlkem::EK_LEN], [u8; mlkem::DK_LEN]) {
    mlkem::keygen_internal(d, z)
}

#[unsafe(no_mangle)]
pub fn ml_encaps(
    ek: &[u8; mlkem::EK_LEN],
    m: &[u8; 32],
) -> Result<([u8; 32], [u8; mlkem::CT_LEN]), Error> {
    mlkem::encaps_internal(ek, m)
}

#[unsafe(no_mangle)]
pub fn ml_decaps(dk: &[u8; mlkem::DK_LEN], ct: &[u8; mlkem::CT_LEN]) -> Result<[u8; 32], Error> {
    mlkem::decaps(dk, ct)
}

#[unsafe(no_mangle)]
pub fn ml1024_keygen(
    d: &[u8; 32],
    z: &[u8; 32],
) -> ([u8; mlkem1024::EK_LEN], [u8; mlkem1024::DK_LEN]) {
    mlkem1024::keygen_internal(d, z)
}

#[unsafe(no_mangle)]
pub fn ml1024_encaps(
    ek: &[u8; mlkem1024::EK_LEN],
    m: &[u8; 32],
) -> Result<([u8; 32], [u8; mlkem1024::CT_LEN]), Error> {
    mlkem1024::encaps_internal(ek, m)
}

#[unsafe(no_mangle)]
pub fn ml1024_decaps(
    dk: &[u8; mlkem1024::DK_LEN],
    ct: &[u8; mlkem1024::CT_LEN],
) -> Result<[u8; 32], Error> {
    mlkem1024::decaps(dk, ct)
}

#[unsafe(no_mangle)]
pub fn xw_keygen(seed: &[u8; 32]) -> SecretKey {
    SecretKey::from_seed(seed)
}

#[unsafe(no_mangle)]
pub fn xw_encaps(
    pk: &PublicKey,
    seed: &[u8; 64],
) -> Result<([u8; 32], [u8; hybrid::CIPHERTEXT_LEN]), Error> {
    hybrid::encapsulate_derand(pk, seed)
}

#[unsafe(no_mangle)]
pub fn xw_decaps(sk: &SecretKey, ct: &[u8; hybrid::CIPHERTEXT_LEN]) -> Result<[u8; 32], Error> {
    hybrid::decapsulate(sk, ct)
}

#[unsafe(no_mangle)]
pub fn frodo_keygen(
    seed: &[u8; frodokem::SEED_LEN],
    pk: &mut [u8],
    sk: &mut [u8],
    work: &mut frodokem::Workspace,
) -> Result<(), Error> {
    frodokem::keygen_internal(seed, pk, sk, work)
}

#[unsafe(no_mangle)]
pub fn frodo_encaps(
    pk: &[u8],
    coins: &[u8; frodokem::COINS_LEN],
    ct: &mut [u8],
    ss: &mut [u8; frodokem::SS_LEN],
    work: &mut frodokem::Workspace,
) -> Result<(), Error> {
    frodokem::encaps_internal(pk, coins, ct, ss, work)
}

#[unsafe(no_mangle)]
pub fn frodo_decaps(
    sk: &[u8],
    ct: &[u8],
    ss: &mut [u8; frodokem::SS_LEN],
    work: &mut frodokem::Workspace,
) -> Result<(), Error> {
    frodokem::decaps_internal(sk, ct, ss, work)
}
