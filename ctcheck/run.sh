#!/bin/sh
# Build with the ctgrind hook enabled and run under memcheck. Exit status is
# non-zero if any secret-dependent branch or memory index is found.
set -eu
cd "$(dirname "$0")"
target_dir=${CARGO_TARGET_DIR:-target}
RUSTFLAGS="--cfg qum_ctgrind" cargo build --locked --release -q --target-dir "$target_dir"
binary=$target_dir/release/qum-ctcheck
VG="valgrind -q --error-exitcode=97 --track-origins=yes"

# The checker must catch a known leak, or a clean result means nothing.
status=0
CT_SELFTEST=1 $VG "$binary" || status=$?
if [ "$status" != 97 ]; then
    echo "selftest FAILED: expected a memcheck finding (exit 97), got $status" >&2
    exit 1
fi
echo "[ct] selftest: leak detected as expected"

unset QUM_SIMD
$VG "$binary"
QUM_SIMD=generic $VG "$binary"
echo "constant-time check passed (automatic and generic)"
