#!/bin/sh
# Run the Rust and native checks used by verify.sh and hosted CI.
set -eu
cd "$(dirname "$0")/.."

for tool in python3 cargo cargo-kani valgrind; do
    command -v "$tool" >/dev/null || {
        echo "error: missing $tool; see scripts/setup-toolchain.sh" >&2
        exit 1
    }
done

echo "== repository Markdown links and anchors"
python3 scripts/check-markdown-links.py

echo "== library unsafe inventory"
unsafe_sites=$(grep -rnw --include='*.rs' unsafe src) || {
    if [ "$?" -ne 1 ]; then
        echo "error: could not scan src/ for unsafe" >&2
        exit 1
    fi
}
if [ -n "$unsafe_sites" ] && printf '%s\n' "$unsafe_sites" | grep -v '^src/simd\.rs:'; then
    echo "error: unsafe token outside src/simd.rs" >&2
    exit 1
fi

echo "== tests (ACVP, X-Wing draft vectors, roundtrips)"
cargo test --locked --release -q
echo "== Kani proofs"
cargo kani -j 2 --output-format terse
echo "== constant-time (valgrind)"
./ctcheck/run.sh
