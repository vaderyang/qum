// Appended inside hybrid.rs in the timing-only copy of the crate.
// Vary private fields while preserving the public matrix, stored hash and peer key.
pub fn dudect_key(base: &SecretKey, coins: &[u8; 64]) -> SecretKey {
    let mut dk = base.dk;
    for (i, b) in dk[..crate::kpke::DK_PKE_LEN].iter_mut().enumerate() {
        *b ^= coins[i % 64];
    }
    for (b, mask) in dk[mlkem::DK_LEN - 32..].iter_mut().zip(coins) {
        *b ^= mask;
    }
    let mut x = base.x;
    for (b, mask) in x.iter_mut().zip(&coins[32..]) {
        *b ^= mask;
    }
    SecretKey {
        seed: base.seed,
        dk,
        x,
        public: base.public.clone(),
    }
}
