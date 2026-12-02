#!/usr/bin/env bash
# Build the release artifacts and check the reviewed control flow.
set -euo pipefail
cd "$(dirname "$0")/.."
export LC_ALL=C

host=x86_64-unknown-linux-gnu
wasm=wasm32-unknown-unknown
thumb=thumbv7em-none-eabihf
rv32=riscv32imac-unknown-none-elf
compiler=$(rustc -vV)
[[ $compiler == *'commit-hash: ac68faa20c58cbccd01ee7208bf3b6e93a7d7f96'* && $compiler == *"host: $host"* ]] || {
    echo 'The control-flow review requires Rust 1.96.0 on x86-64 Linux.' >&2
    exit 1
}
objdump=${LLVM_OBJDUMP:-$(rustc --print sysroot)/lib/rustlib/$host/bin/llvm-objdump}
[[ -x $objdump ]] || { echo 'Install llvm-tools with rustup, or set LLVM_OBJDUMP.' >&2; exit 1; }
# Discard rustflags from the shell and Cargo config. The reviewed builds use
# the repository's standard release profile and default architecture features.
export CARGO_ENCODED_RUSTFLAGS= CARGO_INCREMENTAL=0
export RUSTC=rustc RUSTC_WRAPPER= RUSTC_WORKSPACE_WRAPPER=
mkdir -p target/ct-targets
out=$(mktemp -d "$PWD/target/ct-targets/run.XXXXXXXX")
echo "Target disassembly and tool versions: $out"
printf '%s\n' "$compiler" > "$out/rustc.txt"
"$objdump" --version > "$out/objdump.txt"

disassemble() {
    "$objdump" -dCr "$2" > "$out/$1.asm"
}

cargo build --locked --release --target "$host" --target-dir "$out/core" --lib
disassemble x86_64 "$out/core/$host/release/libqum.rlib"
for target in "$thumb" "$rv32" "$wasm"; do
    cargo build --locked --release --target "$target" --target-dir "$out/core" \
        --lib --no-default-features --features alloc
    disassemble "$target" "$out/core/$target/release/libqum.rlib"
done

python3 ctcheck/target-scan.py "$out"
