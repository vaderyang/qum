#!/bin/sh
# Regenerate the Lean model of the crate (Qum/Funs.lean, Qum/Types.lean).
# `-- --lib`: the crate has a lib and a bin both named `qum`; translating both
# makes Charon rename the crate `qum#1` and Aeneas then silently drops items.
set -eu
AENEAS=$(realpath "${AENEAS:-$HOME/tools/aeneas}")
cd "$(dirname "$0")"
if [ "$(git -C "$AENEAS" rev-parse HEAD)" != "$(cat AENEAS_COMMIT)" ] ||
   [ "$(git -C "$AENEAS/charon" rev-parse HEAD)" != "$(tail -n 1 "$AENEAS/charon-pin")" ]; then
    echo "error: Aeneas/Charon checkout does not match AENEAS_COMMIT and charon-pin" >&2
    exit 1
fi
mkdir -p .lake
ln -sfnT "$AENEAS/backends/lean" .lake/aeneas
# Cargo can reuse dependency metadata built against a different Charon sysroot.
scratch=$(mktemp -d "$PWD/.lake/extract.XXXXXXXX")
trap 'rm -rf "$scratch"' EXIT
(cd ../.. && CARGO_TARGET_DIR="$scratch/target" "$AENEAS/charon/bin/charon" cargo --preset=aeneas \
    --start-from 'qum::x25519' --start-from 'qum::ntt' --start-from 'qum::codec' --start-from 'qum::sampling' \
    --start-from 'qum::keccak' --start-from 'qum::chacha' --start-from 'qum::poly1305' --start-from 'qum::implicit_rejection' \
    --start-from 'qum::kpke' --start-from 'qum::mlkem' --start-from 'qum::mlkem1024' --start-from 'qum::hybrid' \
    --start-from 'qum::v3_bytes' --start-from 'qum::v3' --start-from 'qum::envelope' --start-from 'qum::keys::wire' --start-from 'qum::format' --start-from 'qum::stream_core' --start-from 'qum::blake2b' --start-from 'qum::kdf::algorithm' \
    --start-from 'qum::mldsa::keygen_internal' --start-from 'qum::mldsa::sign_internal' --start-from 'qum::mldsa::verify_internal' \
    --start-from 'qum::slhdsa::slh_keygen_internal' --start-from 'qum::slhdsa::slh_sign_internal' --start-from 'qum::slhdsa::slh_verify_internal' \
    --start-from 'qum::frodokem::keygen_internal' --start-from 'qum::frodokem::encaps_internal' --start-from 'qum::frodokem::decaps_internal' \
    --start-from 'qum::wide::wrapping_add128_words' \
    --opaque 'qum::primitives' --opaque 'qum::simd' \
    --dest-file "$scratch/qum.llbc" -- --locked --lib)
"$AENEAS/bin/aeneas" -backend lean -loops-to-rec "$scratch/qum.llbc" -dest Qum -split-files
# Charon puts the registry's machine-specific directory name in source-location
# comments. Keep the crate/version and span stable for byte-for-byte CI checks.
sed -i -E -e "/^    Source: '/s@/cargo/registry/src/[^/']+/@/cargo/registry/src/@g" \
    -e 's/[[:blank:]]+$//' Qum/Funs.lean Qum/Types.lean
# Qum/FunsExternal.lean (models of src/primitives.rs and src/simd.rs) and Qum/TypesExternal.lean
# (external types) are hand-written; the generated templates only serve to show the expected signatures.
rm -f Qum/FunsExternal_Template.lean Qum/TypesExternal_Template.lean
