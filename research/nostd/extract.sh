#!/usr/bin/env bash
# Compare the host and 32-bit target MIR for each profile, then replay the read proof.
# Run after proofs/lean/extract.sh has set up the pinned upstream packages.
set -euo pipefail
cd "$(dirname "$0")/../.."
root=$PWD
aeneas=$(realpath "${AENEAS:-$HOME/tools/aeneas}")
test "$(git -C "$aeneas" rev-parse HEAD)" = "$(cat proofs/lean/AENEAS_COMMIT)"
test "$(git -C "$aeneas/charon" rev-parse HEAD)" = "$(tail -1 "$aeneas/charon-pin")"
export LEAN_NUM_THREADS=1
lake_path=$(cd proofs/lean && lake env printenv LEAN_PATH)
lean=$(cd proofs/lean && lake env which lean)

for profile in core alloc device; do
    out=$root/target/nostd-extract/$profile
    mkdir -p "$out/Qum"
    src=$root
    modules=(x25519 ntt codec sampling keccak kpke mlkem hybrid)
    features=(--no-default-features)
    if [[ $profile != core ]]; then
        modules+=(chacha poly1305 format)
        features+=(--features alloc)
    fi
    if [[ $profile == device ]]; then
        src=$out/crate
        mkdir -p "$src/tests"
        cp -R src Cargo.toml Cargo.lock "$src/"
        (cd "$src" && patch -p1 < "$root/research/nostd/device.patch")
        cp research/nostd/device_test.rs "$src/tests/device.rs"
        (cd "$src" && cargo build --locked --release --target thumbv7em-none-eabihf "${features[@]}")
        (cd "$src" && cargo test --locked --release --test device "${features[@]}")
        modules+=(stream_core)
    fi
    starts=()
    for module in "${modules[@]}"; do starts+=(--start-from "qum::$module"); done
    for target in host thumbv7em-none-eabihf; do
        model=$out
        charon_args=(--preset=aeneas)
        cargo_args=(--locked --lib "${features[@]}")
        if [[ $target != host ]]; then
            model=$out/$target
            mkdir -p "$model/Qum"
            crates=core
            if [[ $profile != core ]]; then crates=core,alloc; fi
            # Build the target MIR from the pinned rust-src. No installed Thumb
            # sysroot is needed for Charon's nightly.
            charon_args+=(--sysroot default)
            cargo_args+=("-Zbuild-std=$crates" --target "$target")
        fi
        (cd "$src" && CARGO_TARGET_DIR="$model/build" "$aeneas/charon/bin/charon" cargo \
            "${charon_args[@]}" "${starts[@]}" --opaque 'qum::primitives' --opaque 'qum::simd' \
            --dest-file "$model/qum.llbc" -- "${cargo_args[@]}")
        "$aeneas/bin/aeneas" -backend lean -loops-to-rec "$model/qum.llbc" -dest "$model/Qum" -split-files
        rm -f "$model/Qum/FunsExternal_Template.lean" "$model/Qum/TypesExternal_Template.lean"
        if [[ $target != host ]]; then
            for module in Types Funs; do cmp "$model/Qum/$module.lean" "$out/Qum/$module.lean"; done
        fi
    done

    # Use the same dispatch contract under the name extracted in no_std mode.
    cp proofs/lean/Qum/TypesExternal.lean "$out/Qum/"
    sed 's/def simd\.x86\.dispatch /def simd.dispatch /' proofs/lean/Qum/FunsExternal.lean >"$out/Qum/FunsExternal.lean"
    for module in TypesExternal Types FunsExternal Funs; do
        (cd "$out" && LEAN_PATH="$out:$lake_path" "$lean" -j1 -M24000 -o "Qum/$module.olean" "Qum/$module.lean")
    done
done

# Replay the read_full proof for the device experiment. Import just its two byte
# view helpers instead of the default-feature proof chain (which includes RNG).
out=$root/target/nostd-extract/device
{
    echo 'import Qum.Funs'
    echo 'open Aeneas Aeneas.Std Result'
    echo 'namespace qum'
    sed -n '/^def bvals (/p' proofs/lean/QumProofs/Codec.lean
    sed -n '/^theorem bvals_length (/p' proofs/lean/QumProofs/Sampling.lean
    echo 'end qum'
    sed -e '/^import QumProofs.Stream$/d' -e 's/^abbrev IOError := core.io.error.Error$/abbrev IOError := U32/' \
        proofs/lean/QumProofs/StreamIO.lean
    echo '#print axioms qum.stream_core.read_full_spec'
} >"$out/ReadFull.lean"
(cd "$out" && LEAN_PATH="$out:$lake_path" "$lean" -j1 -M24000 ReadFull.lean)
python3 "$root/research/nostd/compare_models.py"
