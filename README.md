# QUM

QUM 0.10.1 is a post-quantum file encryption library and command-line tool written in Rust. The CLI writes v3 envelopes for 1–32 recipients using X-Wing or ML-KEM-1024. It supports optional ML-DSA, SLH-DSA-SHAKE and composite sender signatures verified against pinned public keys. Secret key files use Argon2id passphrase protection. QUM implements its cryptographic primitives in-tree and checks functional refinement in Lean 4 through Charon and Aeneas. It has separate constant-time checks for selected execution paths and binaries. The core crate's direct production dependencies are `zeroize` and optional `getrandom`. [Format](https://github.com/vaderyang/qum/blob/v0.10.1/docs/FORMAT-v3.md) · [Verification](https://github.com/vaderyang/qum/blob/v0.10.1/VERIFICATION.md) · [Dependencies](https://github.com/vaderyang/qum/blob/v0.10.1/Cargo.toml)

## Algorithms

| Role in v3 | Construction | Reference |
| --- | --- | --- |
| Recipient key encapsulation | X-Wing (ML-KEM-768 with X25519) or ML-KEM-1024. An envelope can mix the two. | [X-Wing draft-11](https://www.ietf.org/archive/id/draft-connolly-cfrg-xwing-kem-11.html) · [FIPS 203](https://csrc.nist.gov/pubs/fips/203/final) · [RFC 7748](https://www.rfc-editor.org/rfc/rfc7748.html) |
| Sender signatures | Pure ML-DSA-65/87, pure SLH-DSA-SHAKE-128s/192s/256s, or an ML-DSA-87 + SLH-DSA-SHAKE-256s composite. Each component uses fresh hedging randomness. | [FIPS 204](https://csrc.nist.gov/pubs/fips/204/final) · [FIPS 205](https://csrc.nist.gov/pubs/fips/205/final) |
| Authenticated encryption | ChaCha20-Poly1305 for recipient wraps, the encrypted audience and QSK seeds. The file payload uses length-prefixed STREAM records. | [RFC 8439](https://www.rfc-editor.org/rfc/rfc8439.html) · [STREAM](https://eprint.iacr.org/2015/189) |
| Key derivation and authentication | HMAC-SHA3-512 for the envelope key schedule and header MAC. Argon2id with BLAKE2b for QSK passphrase derivation. | [RFC 2104](https://www.rfc-editor.org/rfc/rfc2104.html) · [RFC 9106](https://www.rfc-editor.org/rfc/rfc9106.html) · [RFC 7693](https://www.rfc-editor.org/rfc/rfc7693.html) |
| Hashing | SHA3-512 for fingerprints, commitments and transcripts. The KEMs and signatures also use SHA3-256, SHAKE128 or SHAKE256 as specified by their algorithms. | [FIPS 202](https://csrc.nist.gov/pubs/fips/202/final) · [Suite 1](https://github.com/vaderyang/qum/blob/v0.10.1/docs/FORMAT-v3.md) |

The public Rust primitive APIs are `qum::mlkem` (ML-KEM-768), `qum::mlkem1024`, `qum::hybrid` (X-Wing), `qum::frodokem` (salted FrodoKEM-1344-SHAKE), `qum::mldsa` (ML-DSA-44/65/87), `qum::slhdsa` (pure FIPS 205 SHAKE-128s, 128f, 192s, 192f, 256s and 256f), and `qum::kdf::argon2id` with `alloc`. SHA3-256/512, SHAKE128/256, HMAC-SHA3-512, ChaCha20-Poly1305, X25519 and unkeyed BLAKE2b are internal. [Rust module exports](https://github.com/vaderyang/qum/blob/v0.10.1/src/lib.rs) · [FIPS 205](https://csrc.nist.gov/pubs/fips/205/final)

## Command line

Install the CLI with Rust 1.96.0 or later. Run the example in a trusted working directory with an input file named `secret.txt` and unused output names.

```sh
cargo install --locked --version 0.10.1 qum

qum --version
qum keygen --alg xwing --sign alice
qum keygen --alg mlkem1024 bob
qum encrypt -r alice.pub -r bob.pub --sign alice.sign.sec secret.txt secret.qum
qum decrypt --require-signer alice.sign.pub bob.sec secret.qum recovered.txt
```

To build from a source checkout, run `cargo build --locked --release` and use `target/release/qum`.

`qum --version` prints `qum 0.10.1`. `keygen` writes `NAME.pub` and `NAME.sec`. With `--sign`, it also writes `NAME.sign.pub` and `NAME.sign.sec` using the same passphrase. The default signing type is ML-DSA-87. To choose a type explicitly, pass `mldsa65`, `mldsa87`, `slhdsa128s`, `slhdsa192s`, `slhdsa256s` or `mldsa87+slhdsa256s` after `--sign`. Obtain recipient public keys and sender pins through a trusted channel. On success, `decrypt` reports the full verified sender fingerprint or unsigned status on stderr. The CLI prints its shared usage summary to stderr with status 1 for `--help`, including after a subcommand. [CLI source](https://github.com/vaderyang/qum/blob/v0.10.1/src/main.rs)

The commands above prompt on the terminal when a secret key is created or unlocked. On Unix, the prompt reads hidden input from `/dev/tty` and restores the saved terminal settings when it returns. A signal such as SIGINT that terminates the process can leave echo disabled. For noninteractive use, `--passphrase-file FILE` reads 1–1024 bytes verbatim, including any trailing newline. Use `-` for payload stdin or stdout.

File encryption and decryption stage in an exclusive sibling file and publish with a hard link that preserves existing files. On Unix, staging uses mode `0600`. Decryption to stdout stages in the current directory and copies only after whole-file verification. A stdout error can leave a verified prefix. Encryption to stdout streams ciphertext directly. Use trusted directories since process termination or failed cleanup can leave private staging files. [CLI publication boundaries](https://github.com/vaderyang/qum/blob/v0.10.1/VERIFICATION.md#v3-command-line-and-binding-boundaries)

To migrate a v2 X-Wing identity, import the raw 32-byte secret seed or wrap a peer's raw 1,216-byte public key as QPK. `--allow-v2` enables legacy decryption. Omit sender pins for that read. `reprotect` atomically replaces the protected QSK file while preserving its seed, public identity and Argon2id costs. It rejects symbolic links and, on Unix, files with multiple hard links. Unix compares the open files' identities with their paths just before replacement and checks the destination again afterward. The pathname rename cannot condition replacement on those identities. Use `reprotect` in a trusted directory. [CLI filesystem boundaries](https://github.com/vaderyang/qum/blob/v0.10.1/VERIFICATION.md#v3-command-line-and-binding-boundaries)

```sh
qum import-v2 --passphrase-file old.pass old.sec legacy
qum import-v2-public old.pub legacy-peer.pub
qum decrypt --allow-v2 --passphrase-file old.pass legacy.sec old.qum legacy.txt
qum reprotect --passphrase-file old.pass --new-passphrase-file new.pass legacy.sec
```

[Legacy encodings](https://github.com/vaderyang/qum/blob/v0.10.1/docs/FORMAT.md) · [Key files](https://github.com/vaderyang/qum/blob/v0.10.1/docs/FORMAT-v3.md#key-files)

## Rust library

Add `qum` to your Cargo manifest with default features. [API documentation](https://docs.rs/qum/0.10.1/qum/)

```toml
qum = "0.10.1"
```

To depend directly on GitHub, use the release tag.

```toml
qum = { git = "https://github.com/vaderyang/qum", tag = "v0.10.0" }
```

This example encrypts a message to an ML-KEM-1024 recipient and decrypts it under an ML-DSA-87 sender pin.

```rust
use qum::{
    keys::{Algorithm, SecretKey},
    v3::{self, Policy, Sender},
};

fn main() -> Result<(), qum::Error> {
    let bob = SecretKey::generate(Algorithm::MlKem1024)?;
    let alice = SecretKey::generate(Algorithm::MlDsa87)?;
    let policy = Policy::require_sender(vec![alice.public_key().clone()]);
    let recipients = std::slice::from_ref(bob.public_key());
    let file = v3::encrypt_bytes(recipients, Some(&alice), b"hello")?;
    let (sender, plaintext) = v3::decrypt_bytes(&bob, &policy, &file)?;
    assert_eq!(sender, Sender::Verified(*alice.public_key().fingerprint()));
    assert_eq!(plaintext, b"hello");
    Ok(())
}
```

Use `v3::encrypt` and `v3::decrypt_staged` for streaming I/O. Implement `v3::Staging` to keep plaintext private until `commit` and discard it on `abort`. Commit follows header and record authentication, any required signature, EOF and a successful staging flush. `v3::decrypt_bytes` returns plaintext after whole-file verification. `v3::decrypt_unsigned_online` explicitly permits per-record delivery of unsigned data, so a later error may leave an authenticated prefix in the output. With `std`, `qum::stream` supplies the original v2 streaming API with the same prefix behavior. Its `decrypt_bytes` waits for the full file. [v3 API](https://github.com/vaderyang/qum/blob/v0.10.1/src/v3.rs) · [v2 API](https://github.com/vaderyang/qum/blob/v0.10.1/src/stream.rs)

The standalone `qum::frodokem` module implements salted FrodoKEM-1344-SHAKE. Its deterministic `no_std` operations borrow a 48,384-byte `Workspace` and caller-owned inputs and outputs. The `alloc` feature adds heap-backed decapsulation, and `alloc` with `rng` adds randomized key generation and encapsulation. Decapsulation takes a trusted expanded secret key and uses implicit rejection for every ciphertext of the correct length. V3 recipient stanzas and QPK/QSK key files support only their registered algorithms. [FrodoKEM API](https://github.com/vaderyang/qum/blob/v0.10.1/src/frodokem.rs) · [Proofs and qualification](https://github.com/vaderyang/qum/blob/v0.10.1/VERIFICATION.md#frodokem-1344-shake)

The standalone SLH-DSA API supports all six SHAKE sets. It treats the message and context as public. The seeded key generation, deterministic or caller-hedged signing, and verification APIs use caller-provided buffers and work without a heap. Keep caller-owned secret keys, seeds and per-signature randomness private and clear them after use. [Standalone API and verification](https://github.com/vaderyang/qum/blob/v0.10.1/VERIFICATION.md#slh-dsa)

This example uses a direct `zeroize` dependency to clear the caller-owned secret buffer on drop.

```rust
use qum::slhdsa::{self, ParameterSet::Shake128f};

fn main() -> Result<(), slhdsa::Error> {
    let mut pk = [0; Shake128f.public_key_len()];
    let mut sk = zeroize::Zeroizing::new([0; Shake128f.secret_key_len()]);
    let mut sig = [0; Shake128f.signature_len()];
    slhdsa::keygen(Shake128f, &mut pk, &mut sk[..])?;
    slhdsa::sign(Shake128f, &sk[..], b"message", b"example", &mut sig)?;
    assert!(slhdsa::verify(Shake128f, &pk, b"message", b"example", &sig));
    Ok(())
}
```

| Features | Library and CLI support |
| --- | --- |
| `std` (default) | Enables `alloc` and `rng`, standard I/O adapters and the CLI. |
| `alloc` | Enables v3, QPK/QSK, Argon2id and v2 byte APIs in `no_std` builds with an allocator. Use `v3::encrypt_bytes_derand` for caller-supplied randomness. |
| `rng` | Enables `getrandom` on targets with a configured backend. |
| `--no-default-features` | Heap-free KEM and signature APIs with caller-supplied seeds and coins where required. |

For a heap-free Cortex-M4 library build, install the target with `rustup target add thumbv7em-none-eabihf` and run the command below. The release build check also covers `riscv32imac-unknown-none-elf` with and without `alloc`. [Feature definitions](https://github.com/vaderyang/qum/blob/v0.10.1/Cargo.toml) · [Bare-metal build results](https://github.com/vaderyang/qum/blob/v0.10.1/VERIFICATION.md#bare-metal-builds-and-proof-scope) · [Stack estimates](https://github.com/vaderyang/qum/blob/v0.10.1/research/nostd/REPORT.md)

```sh
cargo build --locked --release --lib --no-default-features --target thumbv7em-none-eabihf
```

### Bindings

The C and WebAssembly/Node.js bindings live in the QUM bindings repository. It contains the C header and libraries, the Node.js and browser packages, and their API and build documentation. Both packages are version 0.9.0 and follow their own release cycle. [QUM bindings](https://github.com/vaderyang/qum-bindings)

## File format

V3 suite 1 is implemented and awaits independent review before the wire format is frozen. The registries are closed. Readers reject unknown suites and unsupported or wrong-role algorithm IDs. They check the KEM and its policy for every stanza, including those addressed to other recipients. The suite caps the header at 65,536 bytes before allocation. The header commits to the file key and its MAC covers all stanzas and the sealed audience. The payload key binds the complete header.

Each full record carries 64 KiB of plaintext. A short final record is mandatory and is empty for an exact multiple of 64 KiB. The maximum plaintext length is `2^40 - 1` bytes. A signed envelope appends a signature binding the header digest and every ciphertext record through the final tag. [v3 specification](https://github.com/vaderyang/qum/blob/v0.10.1/docs/FORMAT-v3.md) · [Interoperability fixtures](https://github.com/vaderyang/qum/tree/v0.10.1/tests/data/v3)

`v3::decrypt_bytes` grows its private plaintext buffer as records authenticate and returns it on successful publication. If a plaintext reservation fails, it returns `Error::Allocation`. [In-memory decryption](https://github.com/vaderyang/qum/blob/v0.10.1/VERIFICATION.md#v3-records-signature-and-publication)

`qum::keys` reads and writes QPK public keys and QSK protected seeds for both recipient algorithms and every registered signing type. QPK and QSK have their own version bytes. QPK fingerprints are the full SHA3-512 digest of a domain label and the canonical public key file. QSK stores an authenticated, encrypted seed with fresh salt and nonce. Protection defaults to 64 MiB, three Argon2id passes and four lanes. [Key files](https://github.com/vaderyang/qum/blob/v0.10.1/docs/FORMAT-v3.md#key-files)

A nonempty sender pin list always requires a signature verified by one of those pins, even when `require_signature` is false. This rejects unsigned v3 and all v2 inputs. An explicit signature requirement with an empty pin list rejects every input. The default policy accepts unsigned v3 and rejects signed files without a trusted pin. V2 is the unsigned, single-recipient X-Wing format. Read it through `qum::stream` or opt in through the CLI or a v3 policy that allows version 2, X-Wing and unsigned input. Readers reject v1 envelopes. [Publication and policy](https://github.com/vaderyang/qum/blob/v0.10.1/docs/FORMAT-v3.md#records-signature-and-publication) · [v2 specification](https://github.com/vaderyang/qum/blob/v0.10.1/docs/FORMAT.md)

### V3 signing

The three SLH-DSA-SHAKE `s` profiles provide a hash-based alternative to ML-DSA. The composite uses one pinned QPK containing both public keys. Both components must verify over the same domain-separated input derived from the exact envelope transcript. The deterministic `encrypt_derand_with_composite_hedging` and `encrypt_bytes_derand_with_composite_hedging` APIs take an independent 32-byte hedge for the SLH-DSA component. [Signature profile](https://github.com/vaderyang/qum/blob/v0.10.1/docs/FORMAT-v3.md#records-signature-and-publication)

The table gives median measurements for a 1 MiB file and one X-Wing recipient on an AMD EPYC 9654. The measurements exclude key generation and QSK unlocking. [Benchmark method](https://github.com/vaderyang/qum/blob/v0.10.1/VERIFICATION.md#v3-signing-benchmarks)

| V3 signing type | Trailer bytes | Encrypt and sign | Open and verify |
| --- | ---: | ---: | ---: |
| SLH-DSA-SHAKE-128s | 7,856 | 1.19 s | 9.30 ms |
| SLH-DSA-SHAKE-192s | 16,224 | 1.86 s | 10.42 ms |
| SLH-DSA-SHAKE-256s | 29,792 | 1.76 s | 10.99 ms |
| ML-DSA-87 + SLH-DSA-SHAKE-256s | 34,419 | 1.70 s | 11.37 ms |

## Verification

Charon and Aeneas extract selected Rust functions into Lean. The kernel checks refinement against executable specifications for both ML-KEMs, X-Wing, the deterministic FrodoKEM operations, SHA-3/SHAKE, HMAC, X25519, ChaCha20-Poly1305, BLAKE2b, the Argon2id computation and the internal ML-DSA and SLH-DSA operations. The v2 proofs cover whole-file behavior and modeled streaming I/O, including authenticated output prefixes on rejection. V3 proofs cover reference header and record round trips, pinned sender policy for ML-DSA, SLH-DSA and composite signatures, and Rust refinements for selected components such as header bounds, recipient selection, record processing and staged publication. The v3 key-file refinements cover parameter admission in both directions and exact public-key and signature widths. A separate proof checks construction of the composite signing input. [Extraction roots](https://github.com/vaderyang/qum/blob/v0.10.1/proofs/lean/extract.sh) · [Theorem index](https://github.com/vaderyang/qum/blob/v0.10.1/AUDIT.md#lean-theorem-index)

The axiom gate checks 369 distinct named theorems and permits only `propext`, `Classical.choice` and `Quot.sound`. The trusted base includes the specification transcriptions, translation, Lean kernel, Mathlib and hand-written models for external operations such as RNG, dispatch and wiping. The ML-KEM proofs assume SampleNTT termination, and envelope round trips assume matching encapsulated and decapsulated secrets. The stream proofs assume finite inputs and compliant I/O. Successful ML-DSA signing requires an accepted attempt within its budget. [Axiom list](https://github.com/vaderyang/qum/blob/v0.10.1/proofs/lean/QumProofs/Axioms.lean) · [Gate](https://github.com/vaderyang/qum/blob/v0.10.1/verify.sh) · [Trusted base](https://github.com/vaderyang/qum/blob/v0.10.1/AUDIT.md#trusted-base-checklist) · [ML-DSA](https://github.com/vaderyang/qum/blob/v0.10.1/VERIFICATION.md#ml-dsa)

**Open proof and test boundaries.** Full Rust v3 header parser and serializer refinement, composition of the writer with recipient decapsulation and audience validation, and the complete signed reader and writer with I/O effects remain open. The record-driver proof covers successful Rust runs. Its converse remains open. Full QPK/QSK parser refinement and end-to-end QSK unlocking with allocation, seed expansion, KDF and AEAD also remain open. The CLI, bindings and concrete devices sit outside Lean's scope. Windows runtime behavior is untested in the release qualification. Cryptographic hardness, RNG entropy, machine-level timing and physical erasure are outside functional refinement. [Header](https://github.com/vaderyang/qum/blob/v0.10.1/VERIFICATION.md#v3-envelope-header) · [Records and publication](https://github.com/vaderyang/qum/blob/v0.10.1/VERIFICATION.md#v3-records-signature-and-publication) · [Key containers](https://github.com/vaderyang/qum/blob/v0.10.1/VERIFICATION.md#qpk-and-qsk-key-containers) · [Platform boundaries](https://github.com/vaderyang/qum/blob/v0.10.1/VERIFICATION.md#v3-command-line-and-binding-boundaries)

The cryptographic implementations and CLI use safe Rust. The library denies `unsafe_code` crate-wide and the cryptographic modules and CLI forbid it. The library's only `unsafe` occurs in two calls in `src/simd.rs`'s `dispatch` to the `avx2` and `avx512f,avx512vl` target-feature wrappers, compiled only with `std` on `x86_64`. As the `SAFETY` comment records, runtime CPU and OS checks guard both calls and a `OnceLock` caches the selected backend. The generic backend, non-`x86_64` targets and `no_std` builds use safe Rust. [Library](https://github.com/vaderyang/qum/blob/v0.10.1/src/lib.rs#L13) · [CLI](https://github.com/vaderyang/qum/blob/v0.10.1/src/main.rs#L1) · [Dispatch safety](https://github.com/vaderyang/qum/blob/v0.10.1/src/simd.rs#L97)

`verify.sh` gates the `unsafe` inventory in `src/`. Under `qum_ctgrind`, the harness registers a safe Rust declassification callback backed by its own Valgrind client request. The bindings repository’s C ABI boundary uses `unsafe` for raw pointers and callbacks. Its checks use Miri, Kani and Memcheck. The Wasm binding source uses safe Rust. [Test harness](https://github.com/vaderyang/qum/blob/v0.10.1/ctcheck/src/main.rs) · [QUM bindings](https://github.com/vaderyang/qum-bindings)

### Run the checks

On Ubuntu 24.04 x86-64, the setup script installs the pinned system dependencies and toolchain. Use `--dry-run` to inspect the pins and install location. An existing setup needs Python 3, Rust, Kani, Valgrind, Lean/Lake and the pinned Aeneas/Charon with their Lean dependencies. `verify.sh` defaults to `~/tools/aeneas` or uses `AENEAS` when set. [Toolchain setup](https://github.com/vaderyang/qum/blob/v0.10.1/scripts/setup-toolchain.sh) · [Toolchain environment](https://github.com/vaderyang/qum/blob/v0.10.1/scripts/toolchain-env.sh)

```sh
sudo ./scripts/setup-toolchain.sh --system-deps
./scripts/setup-toolchain.sh
. ./scripts/toolchain-env.sh
./verify.sh
```

The script checks Markdown links and anchors offline and checks the library unsafe inventory. It runs Rust release tests and 12 Kani harnesses, then runs Memcheck with a deliberate leak control. It re-extracts and builds the Lean model, checks the axiom whitelist and runs the executable specification vectors. GitHub Actions runs the native and cross-target checks on changes. The manually dispatched full verification job also builds Lean and diffs the regenerated model against the checked-in files. Run the full suite locally for each release. [Verification script](https://github.com/vaderyang/qum/blob/v0.10.1/verify.sh) · [Results](https://github.com/vaderyang/qum/blob/v0.10.1/VERIFICATION.md#release-qualification) · [CI workflow](https://github.com/vaderyang/qum/blob/v0.10.1/.github/workflows/verify.yml)

Rust and Lean share 80 NIST ACVP vectors per ML-KEM set, 39 for ML-DSA and 18 for SLH-DSA. Both check three X-Wing draft vectors and a FrodoKEM reference fixture covering valid and implicitly rejected ciphertexts. The network qualification script checks all 100 upstream FrodoKEM KATs separately. Lean also checks NIST hash and RFC primitive vectors. V2 regression fixtures come from the Rust writer. Rust and Lean independently check v3 envelope bytes, including SLH-DSA and composite fixtures, a 32-recipient case and chunk boundaries. They check rejection cases including 33 shared registry edits. [Vector counts](https://github.com/vaderyang/qum/blob/v0.10.1/AUDIT.md#reproduction) · [FrodoKEM fixture provenance](https://github.com/vaderyang/qum/blob/v0.10.1/tests/data/frodokem/README.md) · [v2 fixture provenance](https://github.com/vaderyang/qum/blob/v0.10.1/docs/FORMAT.md#proofs-and-test-vectors)

`cargo run --locked --release --manifest-path compare/Cargo.toml -- 1000` runs the separate ML-KEM-768 interoperability comparison. It compares deterministic keys, encapsulations and implicit rejection with RustCrypto, libcrux and fips203. For AWS-LC and PQClean it checks cross-decapsulation and implicit rejection. [Comparison source](https://github.com/vaderyang/qum/blob/v0.10.1/compare/src/main.rs)

### Constant-time evidence

x86-64 builds with `std` select AVX2 when supported and generic code otherwise. AVX-512 selection is available through `QUM_SIMD` in test builds only. ChaCha20 batching and ML-KEM NTT-domain multiplication use this dispatch. Poly1305 authentication calls the scalar implementation directly.

- **ctgrind-style Memcheck** checks executed branches and addresses with marked secrets and explicit public releases. The release record shows detection of the control leak and passing automatic AVX2 and forced generic paths. [Runner](https://github.com/vaderyang/qum/blob/v0.10.1/ctcheck/run.sh) · [Marking policy](https://github.com/vaderyang/qum/blob/v0.10.1/ctcheck/POLICY.md)
- **BINSEC** records 39 completed regions in the pinned 0.10.1 x86-64 baseline under specified public layouts, with two detection controls. The FrodoKEM probe covers sampling, a row update and full-width key selection. The v3 scan models the private outputs of the wrap checks. The AVX-512 NTT region remains unknown because the checker stops at an unsupported instruction. [Qualified regions](https://github.com/vaderyang/qum/blob/v0.10.1/ctcheck/binsec/README.md#qualified-regions)
- **Cross-target disassembly** checks 249 function bodies in the core x86-64, Thumb, RV32 and Wasm libraries, including 96 for FrodoKEM. The bindings repository checks 70 more across the linked Node.js and browser modules. The gates compare reviewed instruction bodies and conditional instructions. Their scope excludes memory addresses, hardware timing and JIT output. [Core targets](https://github.com/vaderyang/qum/blob/v0.10.1/ctcheck/TARGETS.md) · [Linked Wasm review](https://github.com/vaderyang/qum-bindings/blob/v0.9.0/ctcheck/TARGETS.md)
- **dudect** screens selected calls for timing differences. Shared-host threshold crossings for AVX2 encapsulation and AVX-512 invalid-tag opens await dedicated-host follow-up. [Timing harness](https://github.com/vaderyang/qum/blob/v0.10.1/ctcheck/dudect/README.md) · [Recorded runs](https://github.com/vaderyang/qum/blob/v0.10.1/VERIFICATION.md#manual-dudect-timing)

Argon2id uses data-dependent memory accesses. ML-DSA signing exposes its retry count, and its key generation uses variable-time rejection sampling. Thumb signing code outside the checked bodies has secret-dependent predication. SLH-DSA signing treats the message and context as public. [Public inputs and releases](https://github.com/vaderyang/qum/blob/v0.10.1/ctcheck/POLICY.md) · [Target scope](https://github.com/vaderyang/qum/blob/v0.10.1/ctcheck/TARGETS.md#source-techniques-and-scope)

### Supply chain and releases

The separate supply-chain workflow checks locked checksums and yanks with `scripts/depcheck.py` and runs `cargo vet check --locked` using committed imports and version-specific exemptions. The release workflow compares SHA-256 manifests from two clean builds of a tag. Packages include the MIT license notice. CycloneDX SBOMs and the CBOM include license metadata. The release script supports signing the manifest with an existing OpenSSH key. The CBOM covers the CLI's v3, legacy decryption and QSK algorithms and the standalone Rust APIs in the tagged source archive. Release generation checks coverage against the v3 registry in Rust. [Supply-chain workflow](https://github.com/vaderyang/qum/blob/v0.10.1/.github/workflows/supply-chain.yml) · [Release procedure](https://github.com/vaderyang/qum/blob/v0.10.1/docs/RELEASE.md) · [CBOM generator](https://github.com/vaderyang/qum/blob/v0.10.1/scripts/release-cbom.py)

The production dependency review notes identify the exact source archives, feature and platform boundaries, provenance, and remaining audit criteria for the core crate. [Dependency review notes](https://github.com/vaderyang/qum/blob/v0.10.1/docs/DEPENDENCY-REVIEW.md)

The crates.io workflow matches the version tag to the manifest and verifies the locked package before publishing through Trusted Publishing. [Crate release procedure](https://github.com/vaderyang/qum/blob/v0.10.1/docs/RELEASE.md#cratesio-package)

## Security

The threat model assumes authentic recipient keys and sender pins, uncompromised secret seeds, fresh randomness and endpoints that protect plaintext. Anyone with a recipient public key can create a valid unsigned envelope. V3 exposes payload lengths, recipient count, KEM types and the sender fingerprint when signed. Each authorized recipient can read the full audience. Replay protection, forward secrecy after recipient seed compromise and availability are outside the format's guarantees. QUM wipes named secret buffers on a best-effort basis. Callers manage their own secret copies. [Threat model](https://github.com/vaderyang/qum/blob/v0.10.1/AUDIT.md#threat-model-and-security-claims) · [Wiping scope](https://github.com/vaderyang/qum/blob/v0.10.1/VERIFICATION.md#key-and-signature-intermediates)

Use GitHub private vulnerability reporting and follow the security policy for what to include. [Security policy](https://github.com/vaderyang/qum/blob/v0.10.1/SECURITY.md#reporting-a-vulnerability) · [Changelog](https://github.com/vaderyang/qum/blob/v0.10.1/CHANGELOG.md) · [Contributing](https://github.com/vaderyang/qum/blob/v0.10.1/CONTRIBUTING.md)

### Response to the November 2026 structured-lattice results

Anthropic's first paper gives quasi-polynomial-time quantum algorithms for low-rank modules over power-of-two cyclotomic rings, with modulus and noise hypotheses for search Module-LWE.
The Lean recovery guarantees for ML-KEM-like and ML-DSA-like families start at ring degrees `2^29` or `2^30`.
At the standardized `n = 256`, the authors describe the algorithms as impractical and the rounded ML-DSA probability bound is vacuous.
QUM retains the standardized ML-KEM and ML-DSA parameters. X-Wing relies on ML-KEM-768 for post-quantum security, with X25519 as a classical hedge.
The structured algorithms leave plain LWE/SIS, hash-based SLH-DSA, the symmetric primitives and Argon2id outside their scope.
Papers 2–4 give worst-case reductions and conditional encryption results for unstructured lattice problems. [Technical assessment](https://github.com/vaderyang/qum/blob/v0.10.1/docs/LATTICE-CRYPTANALYSIS-2026-11.md)

V3 supports SLH-DSA and composite file signatures, and its closed registries reserve IDs for future algorithms. The Rust library provides standalone salted FrodoKEM-1344-SHAKE as a plain-LWE primitive. A candidate ML-KEM-1024 + FrodoKEM recipient stanza and suite remain proposals. [FrodoKEM design](https://github.com/vaderyang/qum/blob/v0.10.1/docs/FRODOKEM-DESIGN.md)

Use authenticated sender pins and account for every recipient stanza when assessing the exposure of recorded files. [QUM response and review triggers](https://github.com/vaderyang/qum/blob/v0.10.1/docs/LATTICE-CRYPTANALYSIS-2026-11.md#qums-response) · [Migration guidance](https://github.com/vaderyang/qum/blob/v0.10.1/docs/FORMAT-v3-AGILITY.md#6-migration-if-lattice-assumptions-weaken)

## License

QUM is MIT licensed. Copyright (c) 2026 Vader Yang. [LICENSE](https://github.com/vaderyang/qum/blob/v0.10.1/LICENSE)
