use super::*;
use x25519_dalek::{PublicKey, StaticSecret};

fn check(k: [u8; 32], u: [u8; 32]) {
    let s = StaticSecret::from(k);
    assert_eq!(
        x25519(&k, &u),
        s.diffie_hellman(&PublicKey::from(u)).to_bytes()
    );
    assert_eq!(x25519_base(&k), PublicKey::from(&s).to_bytes());
}

#[test]
fn differential() {
    for _ in 0..128 {
        let mut k = [0; 32];
        let mut u = [0; 32];
        getrandom::fill(&mut k).unwrap();
        getrandom::fill(&mut u).unwrap();
        check(k, u);
    }
}

#[test]
fn exceptional_coordinates() {
    let k = [0xa5; 32];
    for low in 0..=18 {
        // both encodings of 0..18, with either high bit
        let mut x = [0; 32];
        let mut xp = [255; 32];
        x[0] = low;
        xp[0] = 237 + low;
        for high in [0, 128] {
            x[31] = high;
            xp[31] = 127 | high;
            check(k, x);
            check(k, xp);
            assert_eq!(x25519(&k, &x), x25519(&k, &xp));
        }
    }
    for k in [[0; 32], [255; 32]] {
        for u in [[0; 32], [255; 32]] {
            check(k, u);
        }
    }
    // p-1 and the two order-eight u-coordinates.
    for u in [
        hex("ecffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f"),
        hex("e0eb7a7c3b41b8ae1656e3faf19fc46ada098deb9c32b1fd866205165f49b800"),
        hex("5f9c95bca3508c24b1d0b1559c83ef5b04445cc4581c8e86d8224eddd09f1157"),
    ] {
        check(k, u);
        assert_eq!(x25519(&k, &u), [0; 32]);
    }
}

fn hex(s: &str) -> [u8; 32] {
    std::array::from_fn(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap())
}

#[test]
fn rfc7748_iterations() {
    let mut k = [0; 32];
    k[0] = 9;
    let mut u = k;
    for i in 1..=1000 {
        (k, u) = (x25519(&k, &u), k);
        if i == 1 {
            assert_eq!(
                k,
                hex("422c8e7a6227d7bca1350b3e2bb7279f7897b87bb6854b783c60e80311ae3079")
            );
        }
    }
    assert_eq!(
        k,
        hex("684cf59ba83309552800ef566f2f4d3c1c3887c49360e3875f2eb94d99532c51")
    );
}
