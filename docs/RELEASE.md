# Building a QUM release

Use a Linux x86-64 build host with rustup, Git, a C compiler and linker, GNU
tar and coreutils, gzip, and Python 3.11 or later. Install the Rust version
pinned in `rust-toolchain.toml` and the pinned SBOM tool below.
Run from the intended tag's checkout. The tag name may use letters, numbers,
dots, underscores and hyphens, and must start with a letter or number.
The examples use `v0.10.0` as the tag for crate version `0.10.0`.

```sh
cargo install --locked --version 0.5.9 cargo-cyclonedx

./scripts/release.sh --unsigned v0.10.0 target/release-first
./scripts/release.sh --unsigned v0.10.0 target/release-second
cmp target/release-first/SHA256SUMS target/release-second/SHA256SUMS
```

Each invocation builds twice from the tag in fresh source and target
directories and publishes the local output directory only after the two
SHA-256 manifests match. The source archive and `SOURCE_DATE_EPOCH` come
from the tagged commit. The builds use the lockfiles, remapped compiler paths
and normalized package archives. With a populated Cargo cache, set
`CARGO_NET_OFFLINE=true` to perform the initial fetch offline as well. Match the
pinned Rust and Rust tools, compiler, linker, Cargo source configuration and
host system libraries when comparing across machines. `BUILD-INFO` records
the commit and tool versions. The release workflow runs on Linux x86-64 for
`v*` tags and can also be run manually with a tag. It uploads unsigned
workflow artifacts.

## Artifacts

The tag sets the artifact stem (`qum-v0.10.0` in the examples) and the CBOM
release component version. `qum --version` and the SBOMs use Cargo package
versions. The C library, header and Wasm packages are released by the
separate bindings repository. [QUM bindings release procedure](https://github.com/vaderyang/qum-bindings/blob/v0.9.0/README.md#release)

| Artifact suffix | Contents |
|---|---|
| `-x86_64-unknown-linux-gnu.tar.gz` | `qum` CLI |
| `-src.tar.gz` | Git archive of the tagged source |
| `-cli.sbom.cdx.json` | CycloneDX 1.5 SBOM restricted to the CLI's normal and build dependency tree, with locked registry checksums |
| `.cbom.cdx.json` | CycloneDX 1.6 cryptographic inventory with parameters, algorithm relationships and OIDs |
| `BUILD-INFO`, `SHA256SUMS` | Build inputs and SHA-256 hashes for all artifacts |

QUM is licensed under MIT. Each archive includes the license notice.
The Cargo package declares `MIT`. The SBOM uses the Cargo
license declarations for QUM and its dependencies, and the CBOM records
`MIT` for the release and its QUM artifacts. [License notice](../LICENSE)

The CBOM links each artifact to the algorithms it can execute and links
compound algorithms to their components. The CLI inventory covers v3,
opt-in v2 STREAM decryption and QSK protection. The source inventory also
covers the standalone Rust APIs, including FrodoKEM-1344-SHAKE,
ML-DSA-44 and the three SLH-DSA-SHAKE `f` sets. `qum:reachability` records
the applicable entry points, including feature-gated source APIs. The generator reads the Rust
v3 registry and fails if any entry lacks an inventory mapping.
[CLI entry points](../src/main.rs) · [Rust exports](../src/lib.rs) · [V3 registry](../src/keys/wire.rs)

Algorithm assets cite their OID assignments from NIST CSOR or the relevant
RFC. X-Wing and the QUM composite use named parameter sets. BLAKE2b uses
variable output, with the fixed lengths in the CLI recorded in its asset.
CycloneDX reserves `mode` for block-cipher modes.
[CycloneDX 1.6 reference](https://cyclonedx.org/docs/1.6/json/) · [NIST CSOR](https://csrc.nist.gov/projects/computer-security-objects-register/algorithm-registration) · [RFC 7693, Appendix E](https://www.rfc-editor.org/rfc/rfc7693.html#appendix-E)

## Signing and verifying artifacts

Provision an existing OpenSSH signing key on the signing host and distribute
the corresponding public key through a trusted channel. Use
`QUM_SIGNING_KEY` to select the private key file or a public key file backed
by the signing agent. The script signs `SHA256SUMS` under the
`qum-release` namespace after the two builds agree. The detached signature
is `SHA256SUMS.sig` and covers every file listed in the manifest.

```sh
QUM_SIGNING_KEY=/path/to/signing-key ./scripts/release.sh v0.10.0 target/release-signed
```

On the verification host, put the trusted public key in an OpenSSH
allowed-signers file under the identity `qum-release`. Verify the signature
first, then the manifest entries.

```sh
cd target/release-signed
ssh-keygen -Y verify -f /path/to/allowed_signers -I qum-release -n qum-release \
    -s SHA256SUMS.sig < SHA256SUMS
sha256sum --strict --check SHA256SUMS
```

## crates.io package

The crate includes the library and CLI sources, the lockfile, the README, the
license, the changelog and the security policy. It ships the four vector
files used by library unit tests. Integration tests, BINSEC probes, Lean
proofs and other verification tools live in the source repository. Docs.rs
builds for x86-64 Linux with all features. [Package manifest](../Cargo.toml) · [Docs.rs build configuration](https://docs.rs/about/metadata)

### First publication

For the first `qum` upload, use a clean checkout of the 0.10.0 commit that
contains the registry metadata. The `v0.10.0` Git tag identifies the GitHub
release artifacts. Inspect the package and verify its build before uploading.

```sh
cargo package --list --locked
cargo publish --dry-run --locked --registry crates-io
```

Sign in to crates.io with GitHub and verify the account email. Create a
short-lived API token with only the `publish-new` scope and the exact crate
name `qum`. Run the following in Bash and paste the token at the prompt.
Revoke the token on crates.io after the upload. [API token settings](https://crates.io/settings/tokens) · [Cargo publishing guide](https://doc.rust-lang.org/cargo/reference/publishing.html)

```bash
(
    set -e
    read -rs -p 'crates.io publish-new token: ' CARGO_REGISTRY_TOKEN
    printf '\n'
    export CARGO_REGISTRY_TOKEN
    cargo publish --locked --registry crates-io
)
```

Treat uploaded versions as permanent. Yank a version to withdraw it from new
dependency resolution. Existing lockfiles can still use a yanked version.
Publish any replacement under a new version. [Cargo yank](https://doc.rust-lang.org/cargo/commands/cargo-yank.html)

### Trusted Publishing

After the first upload, open the `qum` crate's **Settings**, select
**Trusted Publishing**, and add a GitHub publisher with repository owner
`vaderyang`, repository name `qum` and workflow filename `publish.yml`.
Leave the optional environment field blank. [crates.io Trusted Publishing documentation](https://crates.io/docs/trusted-publishing)

For a subsequent release, the `v*` tag must match `v` followed by the
`Cargo.toml` version. The workflow runs `cargo publish --dry-run --locked`
at the tagged commit, exchanges a GitHub OIDC credential for a short-lived
crates.io token and uses that token to publish. [Publishing workflow](../.github/workflows/publish.yml)

## Dependency checks

The manually triggered **Supply chain** workflow runs these checks in
separate jobs. `depcheck.py` uses curl and Python 3.11 or later to query
the live crates.io sparse index for every tracked Cargo lockfile. It
fails for missing versions, checksum mismatches, yanked versions, or an
unverifiable index response. [Cargo sparse index format](https://doc.rust-lang.org/cargo/reference/registry-index.html)

```sh
./scripts/depcheck.py
cargo install --locked --version 0.10.3 cargo-vet
(
    set -e
    for workspace in . ctcheck compare fuzz; do
        (cd "$workspace" && cargo vet check --locked)
    done
)
```

Each workspace commits imported audit records in `supply-chain/imports.lock`
and records the remaining version-specific exemptions in `config.toml`.
Production dependencies require `safe-to-deploy`. Development dependencies
and test harnesses require `safe-to-run`. The test harnesses retain the
production criterion for the core dependency and its release feature graph.
With Cargo metadata cached, `cargo vet check --locked --frozen` runs offline.
[Cargo Vet registry](https://raw.githubusercontent.com/mozilla/cargo-vet/main/registry.toml) · [Cargo Vet configuration](https://mozilla.github.io/cargo-vet/config.html)
