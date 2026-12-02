//! A standalone RV32IMAC no_std consumer. Linux-user QEMU supplies an initial
//! stack and handles the exit ecall; the crypto and vector checks use only core.
#![no_std]
#![no_main]

use qum::{SecretKey, hybrid};

fn exit(code: usize) -> ! {
    // SAFETY: the emulator interprets this as exit(code); it has no pointer operands.
    unsafe { core::arch::asm!("ecall", in("a7") 93usize, in("a0") code, options(noreturn)) }
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    exit(101)
}

fn decode<const N: usize>(hex: &str) -> [u8; N] {
    assert_eq!(hex.len(), 2 * N);
    core::array::from_fn(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).unwrap())
}

#[unsafe(no_mangle)]
pub extern "C" fn _start() -> ! {
    let mut count = 0;
    for row in include_str!("../../tests/data/xwing_draft11.txt").lines() {
        let mut f = row.split_whitespace();
        let sk = SecretKey::from_seed(&decode(f.next().unwrap()));
        assert_eq!(sk.public_key().encode(), decode(f.next().unwrap()));
        let (ss, ct) =
            hybrid::encapsulate_derand(sk.public_key(), &decode(f.next().unwrap())).unwrap();
        assert_eq!(ct, decode(f.next().unwrap()));
        assert_eq!(ss, decode(f.next().unwrap()));
        assert_eq!(hybrid::decapsulate(&sk, &ct).unwrap(), ss);
        count += 1;
    }
    assert_eq!(count, 3);
    exit(0)
}
