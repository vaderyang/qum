#!/usr/bin/env bash
# Build, compare, and optionally sign artifacts from a local Git tag.
set -euo pipefail

usage() {
    printf '%s\n' 'Usage: scripts/release.sh [--unsigned] TAG OUTPUT_DIR'
    printf '%s\n' 'Set QUM_SIGNING_KEY to an existing OpenSSH signing key for signed releases.'
}

fail() { printf 'release: %s\n' "$*" >&2; exit 1; }

sign=yes
case "${1:-}" in
    --help|-h) usage; exit 0 ;;
    --unsigned) sign=no; shift ;;
esac
if [[ $# != 2 ]]; then
    usage >&2
    exit 2
fi

tag=$1
[[ $tag =~ ^[A-Za-z0-9][A-Za-z0-9._-]*$ ]] || fail "tag must be a simple release name"
script=$(realpath "$0")
repo=$(git -C "$(dirname "$script")" rev-parse --show-toplevel)
commit=$(git -C "$repo" rev-parse --verify "refs/tags/$tag^{commit}") || fail "local tag $tag not found"
output=$(realpath -m "$2")
[[ ! -e $output && ! -L $output ]] || fail "output already exists: $output"
parent=$(dirname "$output")

host=x86_64-unknown-linux-gnu
[[ $(uname -s) == Linux && $(uname -m) == x86_64 ]] || fail "requires a Linux x86-64 build host"
python3 -c 'import tomllib' || fail "requires Python 3.11 or later"
if [[ $sign == yes ]]; then
    [[ -n ${QUM_SIGNING_KEY:-} ]] || fail "set QUM_SIGNING_KEY or pass --unsigned"
    signing_key=$(realpath -e "$QUM_SIGNING_KEY") || fail "signing key path does not exist"
    command -v ssh-keygen >/dev/null || fail "missing ssh-keygen"
fi

export LC_ALL=C TZ=UTC
umask 022
SOURCE_DATE_EPOCH=$(git -C "$repo" show -s --format=%ct "$commit")
export SOURCE_DATE_EPOCH
stem=qum-$tag

mkdir -p "$parent"
scratch=$(mktemp -d "$parent/.qum-release.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
git -C "$repo" show "$commit:scripts/release.sh" > "$scratch/tag-release.sh"
cmp -s "$script" "$scratch/tag-release.sh" || fail "run the version of scripts/release.sh from $tag"

archive() {
    local destination=$1 directory=$2
    shift 2
    tar --sort=name --format=gnu --mtime="@$SOURCE_DATE_EPOCH" --owner=0 --group=0 \
        --numeric-owner -C "$directory" -cf - "$@" | gzip -n -9 > "$destination"
}

sbom() {
    local manifest=$1 target=$2 generated=$3 destination=$4
    local lock="${manifest%Cargo.toml}Cargo.lock" lock_hash
    lock_hash=$(sha256sum -- "$lock")
    cargo cyclonedx --format json --spec-version 1.5 --describe binaries \
        --manifest-path "$manifest" --target "$target"
    [[ $(sha256sum -- "$lock") == "$lock_hash" ]] || fail "SBOM generation changed $lock"
    cargo tree --frozen --edges normal,build --prefix none --format '{p}' \
        --manifest-path "$manifest" --target "$target" > "$generated.graph"
    python3 - "$generated" "$generated.graph" > "$destination" <<'PY'
import json
from pathlib import Path
import sys

# Normalize Cargo's local path IDs and download URLs. Cargo metadata can
# activate optional crates through dev features, so use the release tree to
# filter the components and retain only edges between included components.
data = Path(sys.argv[1]).read_text(encoding="utf-8")
inventory = json.loads(data.replace(Path.cwd().as_uri(), "file:///qum/source"))
graph = Path(sys.argv[2]).read_text(encoding="utf-8").splitlines()
release_packages = {(name, version.removeprefix("v")) for name, version, *_ in map(str.split, graph)}
inventory["components"] = [
    component for component in inventory["components"]
    if (component["name"], component["version"]) in release_packages
]
refs = {inventory["metadata"]["component"]["bom-ref"]}
refs.update(component["bom-ref"] for component in inventory["components"])
inventory["dependencies"] = [
    {"ref": edge["ref"], "dependsOn": [ref for ref in edge.get("dependsOn", []) if ref in refs]}
    for edge in inventory["dependencies"] if edge["ref"] in refs
]
print(json.dumps(inventory, indent=2, sort_keys=True))
PY
}

build() (
    local work=$1 out=$1/artifacts src=$1/$stem targets=$1/target
    local toolchain version_info cargo_home
    mkdir -p "$out"
    git -C "$repo" -c tar.umask=0022 archive --format=tar --prefix="$stem/" "$commit" \
        | gzip -n -9 > "$out/$stem-src.tar.gz"
    tar -xzf "$out/$stem-src.tar.gz" -C "$work"
    cd "$src"
    unset GIT_DIR GIT_WORK_TREE GIT_INDEX_FILE GIT_COMMON_DIR

    toolchain=$(python3 -c 'import tomllib; print(tomllib.load(open("rust-toolchain.toml", "rb"))["toolchain"]["channel"])')
    [[ $toolchain =~ ^[0-9]+\.[0-9]+\.[0-9]+$ ]] || fail "the tag must pin an exact Rust version"
    export RUSTUP_TOOLCHAIN="$toolchain"
    version_info=$(rustc -vV)
    [[ $version_info == *"host: $host"* ]] || fail "the pinned Rust toolchain must target $host"
    [[ $(cargo cyclonedx --version) == *" 0.5.9" ]] || fail "install cargo-cyclonedx 0.5.9"

    unset RUSTC RUSTFLAGS CARGO_PROFILE_RELEASE_INCREMENTAL
    cargo_home=$(realpath -m "${CARGO_HOME:-$HOME/.cargo}")
    CARGO_ENCODED_RUSTFLAGS=$(printf '%s\037%s' "--remap-path-prefix=$work=/qum/build" \
        "--remap-path-prefix=$cargo_home=/qum/cargo")
    export CARGO_ENCODED_RUSTFLAGS CARGO_INCREMENTAL=0 RUSTC_WRAPPER= RUSTC_WORKSPACE_WRAPPER=
    export CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER=cc CARGO_BUILD_JOBS="${CARGO_BUILD_JOBS:-2}"

    cargo fetch --locked --manifest-path Cargo.toml
    export CARGO_NET_OFFLINE=true
    cargo build --frozen --release --target "$host" --target-dir "$targets/cli" --bin qum
    install -D -m 0755 "$targets/cli/$host/release/qum" "$work/cli/qum"
    install -m 0644 LICENSE "$work/cli/LICENSE"
    archive "$out/$stem-$host.tar.gz" "$work/cli" qum LICENSE
    sbom Cargo.toml "$host" qum_bin.cdx.json "$out/$stem-cli.sbom.cdx.json"
    python3 scripts/release-cbom.py "$tag" "$commit" > "$out/$stem.cbom.cdx.json"

    {
        printf 'tag=%s\ncommit=%s\nSOURCE_DATE_EPOCH=%s\n' "$tag" "$commit" "$SOURCE_DATE_EPOCH"
        printf '%s\n' "$version_info"
        cargo --version
        cargo cyclonedx --version
        python3 --version
        cc --version | sed -n '1p'
        ld --version | sed -n '1p'
        ldd --version | sed -n '1p'
        tar --version | sed -n '1p'
        gzip --version | sed -n '1p'
        git --version
    } > "$out/BUILD-INFO"
    (cd "$out" && sha256sum -- * > SHA256SUMS && sha256sum --strict --check SHA256SUMS)
)

printf 'Building %s from %s twice in separate clean directories\n' "$tag" "$commit"
build "$scratch/first"
build "$scratch/second"
first=$scratch/first/artifacts
if ! cmp -s "$first/SHA256SUMS" "$scratch/second/artifacts/SHA256SUMS"; then
    diff -u "$first/SHA256SUMS" "$scratch/second/artifacts/SHA256SUMS" || true
    fail "the second build produced different artifact hashes"
fi
printf '%s\n' 'Both builds produced identical artifact hashes.'

if [[ $sign == yes ]]; then
    ssh-keygen -Y sign -f "$signing_key" -n qum-release "$first/SHA256SUMS"
fi
mv -T --no-clobber "$first" "$output"
[[ ! -e $first ]] || fail "output already exists: $output"
printf 'Release artifacts are in %s\n' "$output"
