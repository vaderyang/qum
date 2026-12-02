# Production dependency review notes

Human audit preparation only. This document carries no audit attestation.
It identifies the locked source to inspect and the boundaries a reviewer
should assess.

## Scope

The production closure comes from the locked normal and build dependency
graphs. With default `std`, the CLI and library use `getrandom` and
`zeroize`. The RNG selects `cfg-if` and, on Unix-family targets such as
Linux and macOS, `libc`. The all-target graph also contains `r-efi` for
an explicit UEFI backend. With no default features the library uses
only `zeroize`. Adding `alloc` enables `zeroize/alloc` and keeps the RNG
out of that profile. The core's Wasm and bare-metal builds need caller
randomness unless the embedding build supplies a supported RNG backend.
[Core manifest](../Cargo.toml) · [Primitive wrappers](../src/primitives.rs) · [Target builds](../ctcheck/TARGETS.md)

```sh
cargo tree --locked --target all -e normal,build --format '{p} [{f}]'
cargo tree --locked --target all -e normal,build --no-default-features --format '{p} [{f}]'
cargo tree --locked --target all -e normal,build --no-default-features --features alloc --format '{p} [{f}]'
```

Cargo Vet combines Cargo metadata across features and targets. The
reference implementations used by tests activate `zeroize_derive`
through shared `zeroize` metadata. The version-specific policy assigns
`safe-to-run` to that derive edge. The core release itself uses plain
`zeroize` and requires `safe-to-deploy` for its production dependencies.
The fuzzing, comparison and constant-time harness roots use
`safe-to-run` and require `safe-to-deploy` along the core dependency edge.
[Root policy](../supply-chain/config.toml) · [Fuzz policy](../fuzz/supply-chain/config.toml) · [Constant-time policy](../ctcheck/supply-chain/config.toml) · [Comparison policy](../compare/supply-chain/config.toml)

The FrodoKEM differential tests use `frodo-kem-rs` 0.10.0 in the development
graph. Version-specific `safe-to-run` exemptions cover that crate, `thiserror`
and `thiserror-impl` 2.0.21, and `syn` 3.0.10. [Differential tests](../tests/frodokem.rs) · [Root audit store](../supply-chain/config.toml)

## Registry packages

Sizes are the compressed `.crate` size in bytes and physical Rust source
lines in that archive, including tests, examples and build scripts.
Review paths and line ranges refer to the exact crate archives. The
crates.io owner and tag information is a snapshot for 2026-12-01. A
registry checksum, a matching source tag and a valid tag signature are
separate pieces of provenance evidence. Coverage below means the
workspace's committed imports lock and policy.
[Lockfile](../Cargo.lock) · [Root vet store](../supply-chain/config.toml) · [Root imported audits](../supply-chain/imports.lock)

### cfg-if 1.0.5

Selects the Rust `cfg` branches for getrandom's OS backend. Cargo enables no crate
features.

9,578 archive bytes and 234 Rust lines. No build script. No procedural macro target. The
declarative `cfg_if!` macro emits conditional items. Its expansion adds no unsafe
operations, filesystem access or network access.

Crates.io owners are `rust-lang-owner`. Crates.io lists 2026-09-16 as the release date.
The registry lists `rust-lang-owner` as the publisher. Unsigned annotated tag `v1.0.5`
points to the archived source commit.
[crate release](https://crates.io/crates/cfg-if/1.0.5) · [owners](https://crates.io/api/v1/crates/cfg-if/owners) · [repository](https://github.com/rust-lang/cfg-if) · [source commit](https://github.com/rust-lang/cfg-if/commit/8b0a2b0fc1fa3b3741b9e72895f390cf499fe36f) · [tag v1.0.5](https://github.com/rust-lang/cfg-if/tree/v1.0.5)

The root store uses a version-specific `safe-to-deploy` exemption. No complete imported
audit chain covers this version in the locked root store.

Read `src/lib.rs:37–129` for first-match ordering and negated predicates. Compare the
resulting branches with getrandom's backend table, including platforms that depend on an
explicit backend.

### getrandom 0.4.3

Supplies the OS randomness behind QUM's key and seed generation, encapsulation, signing
hedges and passphrase protection. The CLI also uses randomness for staging filenames.
Native builds enable no crate features. The Wasm binding enables `wasm_js` for the
JavaScript backend.

52,437 archive bytes and 2,947 Rust lines. Build script `build.rs`. No procedural macro
target. Backend FFI and raw-slice conversions initialize caller buffers. Linux x86-64
probes the libc `getrandom` symbol and may open and poll `/dev/random` and read
`/dev/urandom`. Other backends delegate to OS or firmware APIs. Wasm calls
`globalThis.crypto.getRandomValues` and propagates host failures. The entropy paths open
no network connection. The build script sets a cfg from Cargo's sanitizer environment.

Crates.io owners are `dhardy`, `github:rust-random:maintainers`. Crates.io lists
2026-06-17 as the release date. The registry records Trusted Publishing from GitHub
Actions run 27709261998. Lightweight tag `v0.4.3` points to the archived source commit.
[crate release](https://crates.io/crates/getrandom/0.4.3) · [owners](https://crates.io/api/v1/crates/getrandom/owners) · [publish workflow](https://github.com/rust-random/getrandom/actions/runs/27709261998) · [repository](https://github.com/rust-random/getrandom) · [source commit](https://github.com/rust-random/getrandom/commit/5e7cd5733536844a9856dc7259bd4696bbe5e3ae) · [tag v0.4.3](https://github.com/rust-random/getrandom/tree/v0.4.3)

The root store uses a version-specific `safe-to-deploy` exemption. No complete imported
audit chain covers this version in the locked root store.

Start with `build.rs:1–11`, `src/lib.rs:68–159`, `src/util.rs:1–72` and
`src/backends.rs:1–190`. On Linux inspect
`src/backends/linux_android_with_fallback.rs:13–86` and
`src/backends/use_file.rs:15–111,168–223` for fallback selection, initialization, short
reads, EINTR and error propagation. Compare `src/backends/getentropy.rs:1–37` and
`src/backends/windows.rs:42–73` with their OS ABI contracts. For additional backends
inspect `src/backends/wasm_js.rs:12–72` for memory copying and chunk sizes and
`src/backends/efi_rng.rs:21–122` for firmware pointer lifetime.

### libc 0.2.191

Provides the POSIX types, constants and C declarations that getrandom uses on
Unix-family targets. Cargo disables default features. Windows and the released Wasm
target select different entropy backends.

855,401 archive bytes and 133,739 Rust lines. Build script `build.rs`. No procedural
macro target. The crate exposes a broad unsafe OS ABI. The QUM RNG uses its symbol
lookup, device and entropy declarations. Those calls can read RNG devices and perform
polling. The crate does not initiate network connections on the RNG path. The build
script probes the compiler and may run target-specific probes such as `freebsd-version`
or the Emscripten compiler.

Crates.io owners are `rust-lang-owner`. Crates.io lists 2026-10-16 as the release date.
The registry records Trusted Publishing from GitHub Actions run 38978648039. Unsigned
annotated tag `0.2.191` points to the archived source commit.
[crate release](https://crates.io/crates/libc/0.2.191) · [owners](https://crates.io/api/v1/crates/libc/owners) · [publish workflow](https://github.com/rust-lang/libc/actions/runs/38978648039) · [repository](https://github.com/rust-lang/libc) · [source commit](https://github.com/rust-lang/libc/commit/ccc2ff4aaab962f7fde7b8edda7379c045b1ca12) · [tag 0.2.191](https://github.com/rust-lang/libc/tree/0.2.191)

The root store uses a version-specific `safe-to-deploy` exemption. No complete imported
audit chain covers this version in the locked root store.

Inspect `build.rs:153–258,391–459,557–630` for cfg selection and subprocess inputs.
Match the layouts and signatures in
`src/unix/mod.rs:1008–1029,1150–1159,1210–1220,1507–1520,1637–1649` and
`src/unix/linux_like/linux/gnu/mod.rs:966–976` with the supported C ABIs. Review the
Linux x86-64 `SYS_getrandom` definition in
`src/unix/linux_like/linux/gnu/b64/x86_64/not_x32.rs:324–331` and the macOS `getentropy`
declaration in `src/unix/bsd/apple/mod.rs:5263–5274` when qualifying those paths.

### r-efi 6.0.0

Provides the UEFI RNG protocol layout for getrandom's explicitly selected `efi_rng`
backend. It appears in the all-target lock graph without default features. The native
Linux and WebAssembly release targets do not select it.

65,303 archive bytes and 9,096 Rust lines. No build script. No procedural macro target.
The relevant path is through unsafe `extern "efiapi"` function pointers and raw firmware
handles. It makes RNG protocol calls only, with no filesystem or network access on that
path. The package also defines unrelated firmware protocols.

Crates.io owners are `dvdhrm`. Crates.io lists 2026-02-03 as the release date. The
registry lists `dvdhrm` as the publisher. GitHub verifies the signature on tag `v6.0.0`
for the archived source commit.
[crate release](https://crates.io/crates/r-efi/6.0.0) · [owners](https://crates.io/api/v1/crates/r-efi/owners) · [repository](https://github.com/r-efi/r-efi) · [source commit](https://github.com/r-efi/r-efi/commit/7e1b0322d31d625f81a5656096330934f9cd835d) · [tag v6.0.0](https://github.com/r-efi/r-efi/tree/v6.0.0) · [tag signature](https://api.github.com/repos/r-efi/r-efi/git/tags/6322b4fc8548045080176f00558b6092698349f1)

The root store uses a version-specific `safe-to-deploy` exemption. No complete imported
audit chain covers this version in the locked root store.

Read `src/protocols/rng.rs:1–83` for GUIDs and function signatures,
`src/base.rs:278–411` for statuses, handles and GUID representation, and
`src/system.rs:981–995,1033–1129` for boot-service and system-table layout. Match
calling conventions and pointer lifetimes against getrandom's UEFI backend.

### zeroize 1.9.2

Wipes secret bytes and integer buffers and supplies `Zeroizing` for drop-time erasure.
The core disables defaults and enables `alloc` with `std` or `alloc`. The bare core
enables no crate features. C and Wasm builds use `default,alloc`.

30,529 archive bytes and 1,951 Rust lines. No build script. No procedural macro target.
Uses inline assembly barriers on supported architectures and unsafe volatile writes and
raw-slice conversions elsewhere. Vector wiping covers initialized entries and spare
capacity. It uses local memory only and has no filesystem or network operations on these
paths.

Crates.io owners are `tarcieri`, `github:rustcrypto:utils`. Crates.io lists 2026-11-17
as the release date. The registry records Trusted Publishing from GitHub Actions run
44106433886. Lightweight tag `zeroize-v1.9.2` points to the archived source commit.
[crate release](https://crates.io/crates/zeroize/1.9.2) · [owners](https://crates.io/api/v1/crates/zeroize/owners) · [publish workflow](https://github.com/RustCrypto/utils/actions/runs/44106433886) · [repository](https://github.com/RustCrypto/utils) · [source commit](https://github.com/RustCrypto/utils/commit/c66481d9952cb8f363e7140c7122e3d238581ca6) · [tag zeroize-v1.9.2](https://github.com/RustCrypto/utils/tree/zeroize-v1.9.2)

The root store uses a version-specific `safe-to-deploy` exemption. No complete imported
audit chain covers this version in the locked root store.

Read `src/lib.rs:270–450,490–551,669–690,724–732,786–801`, `src/bulk.rs:1–114` and
`src/barrier.rs:1–89`. Check initialization and pointer bounds, spare-capacity handling,
and compiler barriers under the release profiles. Use optimized output from the
supported targets to check that wipes survive optimization.

## Owner checklist

- Recompute the production trees with the locked versions, feature sets and
  deployment targets above. Include build scripts, procedural macros and
  generated code. List any extra target, backend or feature the attestation
  covers.
- Confirm the package's SHA-256 against the lockfile and crates.io. Run
  `scripts/depcheck.py` for checksums and yank status. Inspect the exact
  registry archive and compare it with the declared source commit. Verify
  the publisher or Trusted Publishing workflow and any signed tag with
  trusted identity material.
- Read the package manifest and the included source. Use the line ranges
  above to prioritize the sensitive paths, then examine the rest of the
  package and any changes from a trusted audit baseline. Check transitive
  dependencies, link directives, build commands, generated code and file,
  environment and network access.
- Check the safety invariants for every relevant unsafe path and foreign
  boundary. Record the CPU, OS, firmware or JS assumptions. Reproduce
  relevant tests or builds in a constrained environment and verify the
  release behavior attributable to the dependency.
- Confirm the imports lock contains a complete audit chain for any reused
  attestation. For a delta, verify the base satisfies the same criteria and
  inspect the exact source diff. Record reviewed versions, scope, evidence
  and unresolved concerns.
- After personally satisfying the Cargo Vet criterion, record a full audit
  from the consuming workspace with
  `cargo vet certify CRATE VERSION --criteria safe-to-deploy`. Inspect the
  resulting changes to `audits.toml`, exemptions and the imports lock.
  Run `cargo vet check --locked` and, with dependency metadata cached,
  `cargo vet check --locked --frozen`.
  [Cargo Vet audit procedure](https://mozilla.github.io/cargo-vet/performing-audits.html) · [Built-in criteria](https://mozilla.github.io/cargo-vet/built-in-criteria.html)
