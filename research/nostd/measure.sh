#!/usr/bin/env bash
# Link a section-GC’d ELF for each entry and one with all entries.
set -euo pipefail
cd "$(dirname "$0")/../.."
root=$PWD
output=$root/target/nostd-measure
toolchain=nightly-2026-11-25
target=${1:-thumbv7em-none-eabihf}
case "$target" in
    thumbv7em-none-eabihf) cpu_flags='-Ctarget-cpu=cortex-m4' ;;
    riscv32imac-unknown-none-elf)
        output=$root/target/nostd-measure-rv32
        cpu_flags='-Clink-arg=--relax'
        ;;
    *) echo "unsupported measurement target: $target" >&2; exit 2 ;;
esac
llvm=$(rustc +"$toolchain" --print sysroot)/lib/rustlib/$(rustc +"$toolchain" -vV | sed -n 's/^host: //p')/bin
mkdir -p "$output"
cd "$output"
cat >Cargo.toml <<'TOML'
[package]
name = "measure"
version = "0.0.0"
edition = "2024"

[[bin]]
name = "measure"
path = "../../research/nostd/roots.rs"

[dependencies]
qum = { path = "../..", default-features = false }

[profile.release]
panic = "abort"
TOML
cp "$root/Cargo.lock" Cargo.lock
export RUSTFLAGS="-Zemit-stack-sizes $cpu_flags"
export CARGO_TARGET_DIR=$output/target
entries=(ml_keygen ml_encaps ml_decaps ml1024_keygen ml1024_encaps ml1024_decaps xw_keygen xw_encaps xw_decaps)
if [[ ${2:-} == frodokem ]]; then
    entries=(frodo_keygen frodo_encaps frodo_decaps)
fi
for image in "${entries[@]}" combined; do
    roots=("$image")
    if [[ $image == combined ]]; then roots=("${entries[@]}"); fi
    flags=(-C "link-arg=--entry=${roots[0]}")
    for entry in "${roots[@]}"; do flags+=(-C "link-arg=--undefined=$entry"); done
    cargo +"$toolchain" rustc --offline -Zbuild-std=core --release --target "$target" -- "${flags[@]}"
    cp "$CARGO_TARGET_DIR/$target/release/measure" "$image.elf"
    "$llvm/llvm-size" -A "$image.elf" | awk -v name="$image" '$1 == ".text" { print name, $1, $2 }'
done
"$llvm/llvm-objdump" -d --no-show-raw-insn combined.elf >combined.dis
"$llvm/llvm-readobj" --stack-sizes combined.elf >combined.frames
"$llvm/llvm-nm" --defined-only --print-size combined.elf >combined.symbols
python3 "$root/research/nostd/stack.py" . "$target" "${entries[@]}"
