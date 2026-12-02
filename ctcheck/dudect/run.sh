#!/usr/bin/env bash
# Linux x86-64. Pin the script to an isolated physical core with taskset.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .work

header=.work/dudect.h
if [[ ! -f $header ]]; then
    curl -fLsS --retry 3 \
        https://raw.githubusercontent.com/oreparaz/dudect/dc269651fb2567e46755cfb2a13d3875592968b5/src/dudect.h -o "$header"
fi
echo "3fb3b2bd7f9e17ae34b7c92518c1311c67342c56facc80da925d85f121b649da  $header" | sha256sum -c -
# Expose crate-private primitives and construct expanded-key fixtures only in
# the disposable measurement crate. The bodies being timed come from src/.
logs=$(mktemp -d "$PWD/.work/run-XXXXXXXX")
echo "Timing logs: $logs"
stage="$logs/qum"
mkdir "$stage"
cp ../../Cargo.{toml,lock} "$stage"
echo '[workspace]' >> "$stage/Cargo.toml"
cp -R ../../src "$stage/src"
cat fixtures.rs >> "$stage/src/hybrid.rs"
cat >> "$stage/src/lib.rs" <<'RS'
pub fn dudect_x25519(k: &[u8; 32], u: &[u8; 32]) -> [u8; 32] { x25519::x25519(k, u) }
pub fn dudect_open(k: &[u8; 32], n: &[u8; 12], aad: &[u8], c: &[u8]) -> Option<Vec<u8>> { chacha::aead_open(k,n,aad,c) }
pub use chacha::dudect_tag;
RS
echo 'pub fn dudect_tag(k: &[u8;32], n: &[u8;12], a: &[u8], c: &[u8]) -> [u8;16] { tag(k,n,a,c) }' >> "$stage/src/chacha.rs"
target="$logs/target"
RUSTFLAGS="--cfg qum_simd_test" cargo build --locked --release --manifest-path "$stage/Cargo.toml" --lib --target-dir "$target"
cc -O2 -I.work -c dudect.c -o "$logs/dudect.o"
binary="$logs/dudect"
rustc --edition 2024 -C opt-level=3 dudect.rs --extern "qum=$target/release/libqum.rlib" \
    -L "dependency=$target/release/deps" -C "link-arg=$logs/dudect.o" -l m -o "$binary"
apis=(control mlkem-encaps mlkem-decaps mlkem1024-encaps mlkem1024-decaps
      xwing-encaps xwing-decaps open-valid open-invalid x25519)
case ${1:-} in
    --mlkem-only)
        apis=(control mlkem-encaps mlkem-decaps mlkem1024-encaps mlkem1024-decaps)
        shift ;;
    --mlkem1024-only)
        apis=(control mlkem1024-encaps mlkem1024-decaps)
        shift ;;
esac
if [[ $# == 0 ]]; then
    supported=$("$binary" --backends)
    mapfile -t backends <<< "$supported"
    set -- "${backends[@]}"
fi
rustc -vV > "$logs/build.txt"
sha256sum "$binary" >> "$logs/build.txt"
status=0
for backend in "$@"; do
    for api in "${apis[@]}"; do
        echo "== $backend $api"
        QUM_SIMD="$backend" "$binary" "$api" 2>&1 | tee "$logs/$backend-$api.log" || status=1
    done
done
exit "$status"
