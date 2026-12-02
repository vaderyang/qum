# Building a QUM release

Use a Linux x86-64 build host with rustup, Git, a C compiler and linker, GNU
tar and coreutils, gzip, and Python 3.11 or later. Install the Rust version
pinned in `rust-toolchain.toml` and the pinned SBOM tool below.
Run from the intended tag's checkout. The tag name may use letters, numbers,
dots, underscores and hyphens, and must start with a letter or number.
The examples use `v0.9.0` as the tag for crate version `0.9.0`.

```sh
cargo install --locked --version 0.5.9 cargo-cyclonedx

./scripts/release.sh --unsigned v0.9.0 target/release-first
./scripts/release.sh --unsigned v0.9.0 target/release-second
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

The tag sets the artifact stem (`qum-v0.9.0` in the examples) and the CBOM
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
QUM_SIGNING_KEY=/path/to/signing-key ./scripts/release.sh v0.9.0 target/release-signed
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
