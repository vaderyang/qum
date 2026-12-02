#!/usr/bin/env bash
# Pinned verification environment for Ubuntu x86_64. See README.md.
set -euo pipefail
cd "$(dirname "$0")/.."
repo=$PWD
# shellcheck source=scripts/toolchain-env.sh
source scripts/toolchain-env.sh

rustup_version=1.29.3
rust=$(sed -n 's/^channel = "\(.*\)"/\1/p' rust-toolchain.toml)
kani=0.68.0
elan_version=4.4.0
lean=$(cat proofs/lean/lean-toolchain)
aeneas_rev=$(cat proofs/lean/AENEAS_COMMIT)
ocaml=5.3.0
opam_rev=324092d5c8a1dca8a77792a867423ff47fca65ee
ubuntu_snapshot=20261127T000000Z
opam_deb=2.1.5-1
valgrind_deb=1:3.22.0-0ubuntu3

die() { echo "error: $*" >&2; exit 1; }
[[ $QUM_TOOLCHAIN = /* ]] || die 'QUM_TOOLCHAIN must be an absolute path'
[[ $rust && $lean && $aeneas_rev =~ ^[[:xdigit:]]{40}$ ]] || die 'invalid repository toolchain pins'
case "${1:-}" in
    --dry-run)
        cat <<PLAN
Prefix: $QUM_TOOLCHAIN
System (--system-deps): Ubuntu 24.04 amd64 snapshot $ubuntu_snapshot, valgrind $valgrind_deb, opam $opam_deb
Rust: rustup $rustup_version, Rust $rust, kani-verifier $kani and its bundled nightly/CBMC
Lean: elan $elan_version, $lean
Translators: Aeneas $aeneas_rev, its charon-pin, Charon's Rust nightly, Cargo.lock and Miri sysroot
OCaml: $ocaml with opam-repository $opam_rev
Lean dependencies: Aeneas lake-manifest.json and the upstream Mathlib cache for imported modules
PLAN
        exit 0 ;;
    --system-deps|'') ;;
    *) die "usage: $0 [--system-deps|--dry-run]" ;;
esac

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [[ ${1:-} = --system-deps ]]; then
    [[ $(dpkg --print-architecture) = amd64 ]] || die 'requires amd64'
    # shellcheck source=/dev/null
    source /etc/os-release
    [[ $ID = ubuntu && $VERSION_ID = 24.04 ]] || die '--system-deps requires Ubuntu 24.04'
    [[ $EUID = 0 ]] || die "run sudo $0 --system-deps"
    # Scope the snapshot and its package lists to these two apt invocations.
    chmod 755 "$tmp"
    for suite in noble noble-updates noble-security; do
        echo "deb [signed-by=/usr/share/keyrings/ubuntu-archive-keyring.gpg check-valid-until=no] https://snapshot.ubuntu.com/ubuntu/$ubuntu_snapshot/ $suite main universe"
    done > "$tmp/ubuntu.list"
    apt_args=(-o "Dir::Etc::sourcelist=$tmp/ubuntu.list" -o Dir::Etc::sourceparts=-
              -o "Dir::State::lists=$tmp/lists" -o Acquire::Retries=3)
    mkdir -p "$tmp/lists/partial"
    apt-get "${apt_args[@]}" -o APT::Update::Error-Mode=any update
    DEBIAN_FRONTEND=noninteractive apt-get "${apt_args[@]}" install -y --no-install-recommends \
        build-essential ca-certificates curl git libgmp-dev libssl-dev m4 \
        "opam=$opam_deb" patch pkg-config python3 rsync "valgrind=$valgrind_deb" unzip zstd
    exit 0
fi

[[ $(uname -sm) = "Linux x86_64" ]] || die 'requires Linux x86_64'
for tool in cc curl git make opam python3 rsync valgrind; do
    command -v "$tool" >/dev/null || die "missing $tool; install the system dependencies first"
done
export CARGO_BUILD_JOBS=2 OPAMJOBS=2 LEAN_NUM_THREADS=1
export OPAMROOT="$tmp/opam" OPAMYES=1
mkdir -p "$QUM_TOOLCHAIN"

download() {
    curl --fail --location --retry 3 --output "$tmp/$1" "$2"
    printf '%s  %s\n' "$3" "$tmp/$1" | sha256sum --check
}

checkout() {
    local dir=$1 url=$2 rev=$3
    [[ $rev =~ ^[[:xdigit:]]{40}$ ]] || die "invalid revision for $url"
    if [[ ! -d $dir/.git ]]; then
        git init -q "$dir"
        git -C "$dir" remote add origin "$url"
    fi
    if ! git -C "$dir" rev-parse --verify HEAD >/dev/null 2>&1; then
        git -C "$dir" fetch --depth=1 origin "$rev"
        git -C "$dir" checkout --detach FETCH_HEAD
    fi
    [[ $(git -C "$dir" rev-parse HEAD) = "$rev" ]] || die "$dir has another revision; choose a fresh QUM_TOOLCHAIN"
}

echo "== Rust $rust and Kani $kani"
if [[ ! -x $CARGO_HOME/bin/rustup ]]; then
    download rustup-init "https://static.rust-lang.org/rustup/archive/$rustup_version/x86_64-unknown-linux-gnu/rustup-init" \
        b1c8cb14e30889e7e2999e6b69e62d9e9b9ffc0f4df8180564d306d9680e6c55
    chmod +x "$tmp/rustup-init"
    "$tmp/rustup-init" -y --no-modify-path --profile minimal --default-toolchain "$rust"
fi
[[ $(rustup --version) = "rustup $rustup_version "* ]] || die "expected rustup $rustup_version"
rustup set auto-self-update disable
rustup toolchain install "$rust" --profile minimal --no-self-update
cargo "+$rust" install --locked --version "=$kani" kani-verifier
if [[ ! -x $KANI_HOME/kani-$kani/toolchain/bin/rustc ]]; then
    cargo kani setup
fi
cargo kani --version

echo "== elan $elan_version and $lean"
if [[ ! -x $ELAN_HOME/bin/elan ]]; then
    download elan.tar.gz "https://github.com/leanprover/elan/releases/download/v$elan_version/elan-x86_64-unknown-linux-gnu.tar.gz" \
        0e8250aa2be86c7af929ade68db617af9edc8b9ccf6eaf5ece228250d0d032e2
    tar -xzf "$tmp/elan.tar.gz" -C "$tmp"
    "$tmp/elan-init" -y --no-modify-path --default-toolchain none
fi
[[ $(elan --version) = "elan $elan_version "* ]] || die "expected elan $elan_version"
elan toolchain install "$lean"

echo "== translators at Aeneas $aeneas_rev and its Charon pin"
checkout "$AENEAS" https://github.com/AeneasVerif/aeneas "$aeneas_rev"
charon="$AENEAS/charon"
charon_rev=$(tail -n 1 "$AENEAS/charon-pin")
checkout "$charon" https://github.com/AeneasVerif/charon "$charon_rev"
nightly=$(sed -n 's/^channel = "\(.*\)"/\1/p' "$charon/charon/rust-toolchain")
[[ $nightly = nightly-????-??-?? ]] || die 'missing pinned Charon nightly'
rustup toolchain install "$nightly" --profile minimal --no-self-update \
    --component rustc-dev,llvm-tools,rust-src,miri
if [[ ! -x $charon/bin/charon || ! -x $charon/bin/charon-driver ]]; then
    git -C "$charon" submodule update --init --recursive --depth 1
    CARGO_TARGET_DIR="$tmp/charon" cargo "+$nightly" build --locked --release \
        --manifest-path "$charon/charon/Cargo.toml" --bin charon --bin charon-driver
    install -d "$charon/bin"
    install "$tmp/charon/release/"{charon,charon-driver} "$charon/bin/"
    rm -rf "$tmp/charon"
fi
[[ $("$charon/bin/charon" version) = *" ($charon_rev)" ]] || die 'Charon binary does not match charon-pin'
# Charon can fall back to rustc's sysroot if Miri setup fails. CI uses the
# full-MIR standard library produced by this pinned nightly.
sysroot=$("$charon/bin/charon" print-sysroot)
[[ $(realpath "$sysroot") = "$(realpath "$CHARON_CACHE_DIR")/"* ]] || die "expected Charon's Miri sysroot under $CHARON_CACHE_DIR, got $sysroot"
if [[ ! -x $AENEAS/bin/aeneas ]]; then
    checkout "$tmp/opam-repository" https://github.com/ocaml/opam-repository "$opam_rev"
    opam init --bare --no-setup --disable-sandboxing --kind=local default "$tmp/opam-repository"
    opam switch create "$ocaml" "ocaml-base-compiler.$ocaml"
    export OPAMSWITCH="$ocaml"
    opam install --deps-only "$AENEAS/src/aeneas.opam" "$charon/charon.opam" "$charon/name_matcher_parser.opam"
    (cd "$AENEAS/src" && AENEAS_VERSION="$aeneas_rev" opam exec -- dune build --build-dir "$tmp/dune" -j 2 main.exe)
    install -D "$tmp/dune/default/main.exe" "$AENEAS/bin/aeneas"
    # OCaml is only needed to produce the translator. Reclaim this space before Lean.
    rm -rf "$tmp/dune" "$tmp/opam" "$tmp/opam-repository"
fi

[[ $("$AENEAS/bin/aeneas" -version) = "aeneas $aeneas_rev" ]] || die 'Aeneas binary does not match AENEAS_COMMIT'

echo "== Lean packages from the pinned Lake manifest"
cd "$AENEAS/backends/lean"
[[ $(cat lean-toolchain) = "$lean" ]] || die 'Aeneas and QUM Lean versions differ'
# Fetch just the imported Mathlib modules and their dependencies. A full
# Mathlib cache nearly fills a standard runner's disk even before Rust/Lean.
find Aeneas AeneasMeta "$repo/proofs/lean/Qum" "$repo/proofs/lean/QumProofs" -name '*.lean' \
    -exec awk '/^(public |meta |private )*import / {
        for (i=2; i<=NF && $i!="--"; i++) if ($i ~ /^(Mathlib|Batteries|Aesop|Qq)(\.|$)/) print $i
    }' {} + | sort -u > "$tmp/imports"
mapfile -t imports < "$tmp/imports"
(( ${#imports[@]} )) || die 'no Mathlib imports found'
lake exe cache get "${imports[@]}"
lake build
echo "Toolchain ready. Run: source scripts/toolchain-env.sh && ./verify.sh"
