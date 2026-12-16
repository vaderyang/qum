# Verification report

Run `./verify.sh` from the repository root. It checks intra-repository Markdown links and anchors offline, checks the locations of library `unsafe`, runs the Rust tests and all Kani harnesses, runs the Valgrind self-test and constant-time check, re-extracts the model with Charon/Aeneas, runs `lake build`, checks the axioms of the main theorems, and runs the executable Lean specifications against vectors. The theorem index, external primitive contracts and review questions are in [AUDIT.md](AUDIT.md). Installation instructions are in [README.md](README.md#run-the-checks).

This report records verification coverage for both current v3 and compatibility v2. V3 uses X-Wing or ML-KEM-1024 recipients, Argon2id secret-key protection and optional ML-DSA, SLH-DSA or composite file signatures. V2 uses X-Wing, derives its payload key with SHA3-256 and authenticates files with ChaCha20-Poly1305. The report lists the theorems for the two versions separately. [V3 specification](docs/FORMAT-v3.md) · [Completed and outstanding proofs](#v3-envelope-header)

GitHub Actions runs the Rust tests, Kani, Memcheck and cross-target disassembly on Ubuntu 24.04. The full verification job is manually dispatched because cold translator and Mathlib provisioning uses most of a standard runner's disk. It uses a digest-pinned Ubuntu 24.04 container, a dated apt snapshot, Rust 1.96.0, Kani 0.68.0, OCaml 5.3.0, a pinned opam repository commit and Lean 4.36.0. `proofs/lean/AENEAS_COMMIT` pins Aeneas. Its `charon-pin` selects the Charon commit, and that Charon checkout's `rust-toolchain` selects the Rust nightly. The setup script prepares and checks that nightly's Miri sysroot in an isolated prefix. Charon reads the Rust standard library MIR from this sysroot. Each extraction uses a temporary Cargo build directory to avoid reusing dependency metadata across sysroots. Lake uses the manifest's commits for Mathlib and its dependencies. Actions caches the translators and upstream Lean dependencies. The full job regenerates the model, checks it against the checked-in model and compiles QUM's proofs. `CI=true ./verify.sh` rejects `QUM_SKIP_LEAN=1`. The release qualification includes a local full run. [Verification workflow](.github/workflows/verify.yml)

## Release qualification

The Linux x86-64 qualification runs `./verify.sh` against the current sources. It covers 95 Rust release tests, nine dispatch subprocess tests, all 12 Kani harnesses and both Memcheck runs. Eight benchmarks and the network KAT replay are ignored by default. Charon and Aeneas regenerate the checked-in model byte for byte. The Lean build, axiom gate for 369 named theorems and executable vector checks pass. [Axiom list](proofs/lean/QumProofs/Axioms.lean) · [Marking policy](ctcheck/POLICY.md)

The executable Lean specifications accept eight v3 envelopes, reject the fully authenticated duplicate case, and check four signing key pairs and 33 shared registry edits. The three unassigned-signature-ID edits use `0x0107`, since `0x0103` identifies a supported type. The standalone FIPS 205 checker verifies 18 ACVP vectors and expands the four v3 SLH-DSA component keys. `cargo +nightly-2026-11-25 fuzz build` builds all five core targets. The five-minute `format_v3` AddressSanitizer run completes 12,195 executions, including seeds for intact envelopes and malformed signature trailers across the four SLH-DSA and composite widths. Leak detection is disabled for the sandbox run. [V3 vectors](tests/data/v3) · [Shared registry edits](tests/data/v3/registry-rejections.txt) · [Fuzz checks](FUZZING.md) · [File signing benchmarks](#v3-signing-benchmarks)

`cargo clippy --locked --all-targets -- -D warnings` passes with defaults, `--no-default-features` and `--no-default-features --features alloc`. Locked `no_std` release builds pass on `thumbv7em-none-eabihf` and `riscv32imac-unknown-none-elf` with and without `alloc`. [Bare-metal builds](#bare-metal-builds-and-proof-scope)

The cross-target control-flow ledger covers 249 x86-64, Thumb, RV32 and standalone Wasm bodies, including 24 FrodoKEM bodies per target. The linked binding modules have their own qualification for 70 bodies, 35 per module. Two clean locked builds of the QUM 0.10.1 CLI and ML-KEM-1024, ML-DSA and FrodoKEM probes reproduce the four baseline ELF SHA-256 values. All 38 active layout guards pass. Each run completes 39 regions, flags both detection controls and reaches the known AVX-512 decoder stop. [Cross-target review](ctcheck/TARGETS.md) · [Baseline](ctcheck/binsec/baseline.json) · [Binary results and entry states](ctcheck/binsec/README.md#qualified-regions)

The C and Wasm packages are version 0.9.0 in the separate bindings repository. Both depend on the QUM core `v0.9.0` tag and record its commit in their lockfiles. `./ffi/check.sh` passes seven Miri tests and six Kani harnesses. `./ffi/test-c.sh` passes the header check and both link modes, with zero Memcheck errors and zero leaks. All ten Node.js tests pass. The bindings repository checks its own release reproducibility. [QUM bindings](https://github.com/vaderyang/qum-bindings)

### Release inventory and dependency checks

The release script compares SHA-256 manifests from two clean builds. Its
CycloneDX 1.6 CBOM maps the CLI and source archive to their reachable
algorithms and requires an inventory mapping for each entry in the
Rust v3 registry. The CLI inventory covers legacy decryption and QSK
protection. The source inventory includes the standalone Rust APIs,
including FrodoKEM-1344-SHAKE and its SHAKE128 and SHAKE256 uses.
[Core release procedure](docs/RELEASE.md) · [V3 registry](src/keys/wire.rs)

The crates.io package contains the Rust sources, the CLI lockfile, crate
documentation and the four fixtures used by library unit tests. The
registry workflow verifies that the tag matches the manifest version and
builds the packaged source in a locked dry run before it requests an OIDC
publishing token. Docs.rs builds the library for x86-64 Linux with all
features. This configuration enables the standard-library APIs and compiles
the runtime SIMD dispatch.
[Crates.io release procedure](docs/RELEASE.md#cratesio-package)

The four Cargo Vet stores keep imported audits and version-specific
exemptions. Locked checks use the committed imports and support offline
execution with cached Cargo metadata. The production dependency review
notes identify the exact crate versions, trust boundaries and source
ranges for human review.
[Supply-chain workflow](.github/workflows/supply-chain.yml) · [Dependency review notes](docs/DEPENDENCY-REVIEW.md)

### Extraction and target-scan boundaries

Extraction leaves `random_fill` and `try_reserve_private` external. The RNG model is a pure function of the input array and gives the same output for identical inputs. Entropy and independence across draws are outside the model. The target scan inventories neither primitive body. It also excludes `kdf::algorithm`, including Argon2id reference-index arithmetic. [External models](proofs/lean/Qum/FunsExternal.lean) · [Target selection](ctcheck/target-scan.py)

The SLH-DSA theorems concern the internal functions on already formatted messages. The extracted `keygen_from_seed`, `sign_with_randomness` and `verify` wrappers have no direct refinement theorem. Standalone RNG-backed SLH-DSA wrappers and `sign_deterministic` are outside extraction. The target scan includes selected key-generation and signing bodies and `sign_with_randomness` where emitted. It excludes the standalone `keygen_from_seed` and `verify` bodies. Of the extracted `v3_bytes` wrappers, the target scan selects only `generate_seed`. The scan records branches and division in `wipe_matrix` and selected callers and supplies no general zeroization guarantee. [SLH-DSA scope](#slh-dsa) · [Byte wrappers](src/v3_bytes.rs) · [Target selection](ctcheck/target-scan.py)

### Key and signature intermediates

The ML-KEM-768 and ML-KEM-1024 key generation, encapsulation and decapsulation review follows FIPS 203 §3.3. The shared K-PKE wipes NTT products, key generation's `t`, encapsulation noise `e1`/`e2`, ciphertext polynomials `u`/`v` and the decryption product `su` after their last use. Decapsulation wipes `ct2` after the implicit-rejection selection and clears the decryption key copy, G/J inputs and the message and coins for re-encryption as early as possible. Invalid-key and RNG failure paths also wipe secret copies. [FIPS 203 §3.3](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf) · [K-PKE](src/kpke.rs)

The ML-DSA-44/65/87 key generation and signing review follows FIPS 204 §3.6.3. Wipes cover named secret buffers, including partial samples, expanded seeds, secret-key polynomials and NTT copies, and the masks, challenge and candidate signature used by each iteration. The public `t1` is encoded in the public key. Lean models explicit wipes as value updates. The ML-DSA wipe lemmas cited by the functional refinements require only successful completion, and some other refinements discard the post-wipe state. Implicit drops, physical erasure, registers, compiler-generated copies and caller storage are outside this proof scope. [FIPS 204 §3.6.3](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf) · [ML-DSA](src/mldsa.rs)

### QUM v3 file format

The CLI writes v3 by default. It publishes signed files after verifying a trusted sender's signature, all records and EOF. The independent v3 specification, completed Rust refinements, open end-to-end proofs and binary check scope are listed below. [Format and vectors](docs/FORMAT-v3.md) · [Header proof boundaries](#v3-envelope-header) · [Publication proof boundaries](#v3-records-signature-and-publication)

### Bare-metal builds and proof scope

With default features disabled, Rust 1.96.0 builds the heap-free KEM for `thumbv7em-none-eabihf` and `riscv32imac-unknown-none-elf`. Both targets also build the in-memory file library with `alloc`. The host runs ACVP, ML-KEM known answers and X-Wing vectors with no default features. The heap-free RV32 program passes all three X-Wing draft vectors under QEMU. With allocation, the exact-full-block file digest agrees with the standard-library version and a corrupted final tag is rejected.

The bare-metal feature experiment compares its default extraction with its standard-library reference model and finds differences only in source locations. The separately extracted and built heap-free and allocator-enabled models retain 158 and 226 function-file declarations from the default model, respectively. After normalizing dispatcher names, every retained signature and body matches. Independent x86-64 and 32-bit Thumb MIR extractions for the heap-free, allocator-enabled and streaming-device experiments produce byte-identical function and type files within each pair. The separate streaming experiment uses `u32` device error codes with allocation. The `read_full_spec` proof body replays with only whitelisted axioms. The experiment covers that theorem alone. The remaining streaming theorems and physical board measurements remain open for the experiment. [Bare-metal build commands, code size and stack estimates](research/nostd/REPORT.md)

### In-tree ML-KEM implicit rejection

The shared implicit-rejection code scans each ciphertext completely and selects the candidate or rejection secret with masks. The proof covers both ciphertext widths, and the binary qualification checks both selectors through their return. The standalone compare program checks the 768 implementation on 1,000 random inputs with five reference libraries. [Selection theorem](proofs/lean/QumProofs/CtSelect.lean) · [Selector entry states](ctcheck/binsec/AUDIT-2026-11-30.md#keccak-and-ml-kem)

On Linux x86-64, `cargo tree --locked -e normal` shows direct production dependencies `zeroize` and optional `getrandom` in the default build. On that target `getrandom` depends on `cfg-if` and `libc`. With `--no-default-features` only `zeroize` remains. The root lockfile also records `subtle` for the Dalek reference implementation.

### Standalone ML-KEM-1024

Both parameter sets share one Rust K-PKE implementation. Charon/Aeneas extracts const-generic square matrices, vectors and byte arrays. Stable Rust requires array lengths derived from parameters to be passed as separate const parameters. The two public modules instantiate the code with fixed parameters and lengths. The compression and decompression theorems cover 1–11 bits and the bit-packing theorems cover 1–12 bits. The parameterized proofs use the 11-bit and 5-bit instances directly and prove the corresponding ciphertext slice lengths, coefficient bounds and read bounds.

`KemSpec.lean` defines both parameter sets in a single transcription of Algorithms 13–18. The 768 specification names denote the 768 instance, and the main 768 theorems retain their statements. A separate Lean equivalence check relates the parameterized 768 specification to its standalone definition on arbitrary inputs. The three K-PKE theorems and the ek check pass explicit 768 const parameters to match the extracted signatures. `Mlkem1024.lean` covers all five public 1024 entry points, including the §7.2 coefficient check, §7.3 length typing and hash check, full 1568-byte implicit rejection and RNG success or partial-fill failure. Both parameter sets instantiate with `exec_primsOK` and the same SampleNTT termination premise. [Specification](proofs/lean/QumProofs/KemSpec.lean) · [Shared proofs](proofs/lean/QumProofs/Kpke.lean) · [Public API theorems](proofs/lean/QumProofs/Mlkem1024.lean)

Rust and Lean each pass the same 80 ML-KEM-1024 vectors, including five implicit rejection cases with modified ciphertext. Rust also compares 64 deterministic key, encapsulation and bidirectional decapsulation cases with RustCrypto `ml-kem 0.3.4`, checking single-bit flips at four positions for each case. The reference library is test-only. [Pinned ACVP version and groups](tests/data/acvp_mlkem1024.md) · [Differential tests](tests/mlkem1024.rs)

The reference library and the transitive dependencies used by the differential test have development-only `safe-to-run` exemptions.

#### ML-KEM benchmarks

The benchmark uses AMD EPYC 9654 logical CPU 18 and Rust 1.96.0 release, with `RUSTFLAGS="--cfg qum_simd_test"` and `QUM_SIMD` selecting the backend. `tests/hash_bench.rs` takes the median of nine batches of 500 calls per measurement. The 768 baseline uses its dedicated K-PKE implementation. The builds alternate over five rounds on a shared host. The table gives medians across those five rounds, in µs per call. Each cell lists keygen, encaps and decaps in that order.

| Backend | 768 baseline | 768 shared K-PKE | 1024 |
|---|---:|---:|---:|
| Generic | 48.172 / 57.186 / 73.135 | 48.234 / 57.129 / 73.266 | 72.645 / 83.444 / 103.959 |
| AVX2 | 45.791 / 53.950 / 69.183 | 45.900 / 54.158 / 69.602 | 77.225 / 78.903 / 98.923 |
| AVX-512 | 45.717 / 53.833 / 69.080 | 45.812 / 53.846 / 69.242 | 68.309 / 85.051 / 97.776 |

The 768 medians differ by at most 0.61%. Individual rounds vary on the shared host. For example, 768 AVX2 decapsulation with shared K-PKE ranges from 69.184 to 78.738 µs across round medians. Reproduce with `QUM_SIMD=avx2 RUSTFLAGS="--cfg qum_simd_test" taskset -c 18 cargo test --locked --release --test hash_bench -- --ignored --nocapture`. [Benchmark](tests/hash_bench.rs)

#### Heap-free builds

`cargo build --locked --release --lib --no-default-features --target TARGET` passes for `thumbv7em-none-eabihf` and `riscv32imac-unknown-none-elf`. The nightly-2026-11-25 link tests keep each API entry point separately to measure `.text` and estimate the longest path from static stack frames in the linked ELF.

| 1024 entry point | Cortex-M4 .text B | Cortex-M4 stack B | RV32IMAC .text B | RV32IMAC stack B |
|---|---:|---:|---:|---:|
| keygen_internal | 21,468 | 24,040 | 13,298 | 24,560 |
| encaps_internal | 25,732 | 21,688 | 16,112 | 21,584 |
| decaps | 35,064 | 26,928 | 19,010 | 26,896 |

Stack estimates require additional space for caller buffers, interrupts and other overhead. Measurements use statically linked artifacts. Board timing and stack high-water marks are unmeasured. [Per-entry linking and reproduction](research/nostd/REPORT.md#ml-kem-1024-footprint)

## 1. Specification conformance (test vectors)

| Subject | Vector source | Count | Result |
|---|---|---:|---|
| ML-KEM-768 | NIST ACVP (usnistgov/ACVP-Server, FIPS 203 internalProjection) | 80 | Byte-for-byte agreement |
| ML-KEM-1024 | NIST ACVP (FIPS 203 internalProjection, pinned revision) | 80 | Byte-for-byte agreement |
| X-Wing | draft-connolly-cfrg-xwing-kem-11 Appendix C | 3 | Byte-for-byte agreement |
| FrodoKEM-1344-SHAKE | Pinned MIT C reference (Rust and Lean) and separate upstream KAT replay (Rust) | 1 shared case with 3 rejection outputs, plus 100 salted KATs | Keys, ciphertexts and shared secrets agree byte for byte. [FrodoKEM fixtures](tests/data/frodokem/README.md) |
| QUM v3 | Independently generated suite-1 files and intermediate values | 8 valid files, 1 fully authenticated invalid file with duplicate recipients | Rust and Lean check bytes, tampering, truncation, signature downgrade and signature coverage. [Vectors](tests/data/v3) |
| QUM v2 | `tests/data/format-v2-vectors.json`, generated by the deterministic file API | 6 valid files, 10 invalid files | Ciphertext agrees byte for byte. In-memory and streaming decryption produce the expected outcomes. Authenticated prefixes delivered before errors agree byte for byte. |
| ML-DSA-44/65/87 | NIST ACVP (FIPS 204 internalProjection) | 39 | Keys, signatures and verification results agree |
| SLH-DSA-SHAKE | NIST ACVP (FIPS 205 internalProjection) | 18 | Keys, signatures and verification results agree |
| ChaCha20-Poly1305 | RFC 8439 body and Appendix A (Lean) | 28 | Block function, encryption, MAC, one-time key and AEAD agree byte for byte |
| BLAKE2b / Argon2id | RFC 7693 Appendix A, RFC 9106 §5.3 and RustCrypto (Rust and Lean) | 6 each | Digests and tags agree byte for byte. The checks also cover RFC intermediate values. |
| ML-KEM-768 interoperability | RustCrypto ml-kem, libcrux and fips203. aws-lc-rs and PQClean import QUM keys (separate `compare/` run). | 1,000 random cases | The first three agree on deterministic keys, encapsulation and implicit rejection. The other two agree on bidirectional decapsulation and implicit rejection. |

### Running the Lean specifications directly

`verify.sh` also runs Lean checkers independent of the Rust implementation. Run them separately from `proofs/lean` with these commands.

```sh
lake exe checkPrimitives
lake build QumProofs.ExecPrims QumProofs.VectorIO QumProofs.PolicySpec
lake env lean -j1 --run CheckKem.lean
lake exe checkMldsa
lake exe checkSlhdsa
lake env lean -j1 --run CheckFormatV3.lean
lake exe checkFrodokem
```

- `QumProofs/Fips202.lean` defines the 24 rounds of Keccak-f[1600], byte padding, absorption and squeezing according to FIPS 202 §§3–6. Eighteen known answers cover SHA3-256, SHA3-512, SHAKE128 and SHAKE256, including empty input, one byte short of a full block, exactly a full block and multi-block messages. The 512-byte SHAKE128 and 250-byte SHAKE256 outputs both cross squeeze-block boundaries. Records in `tests/data/fips202.txt` carry their original response file type and Len or COUNT number and encode the empty message as `-`. [NIST CAVP byte vectors](https://csrc.nist.gov/projects/cryptographic-algorithm-validation-program/secure-hashing) and [NIST SHAKE128 empty message example](https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Standards-and-Guidelines/documents/examples/SHAKE128_Msg0.pdf)
- `QumProofs/Rfc8439.lean` defines ChaCha20 with 32-bit words and Poly1305 with natural numbers modulo 2¹³⁰−5. The check covers all vectors in §§2.3.2, 2.4.2, 2.5.2, 2.6.2 and 2.8.2 and Appendix A.1–A.5, including the 11 arithmetic boundary cases in A.3. Both AEAD vectors check ciphertext, tag and opened plaintext, then flip one tag bit and check rejection. [RFC 8439](https://www.rfc-editor.org/rfc/rfc8439.html) · [Vectors](tests/data/rfc8439.txt)
- `QumProofs/X25519.lean` defines scalar bit masking, little-endian u-coordinate decoding and the Montgomery ladder modulo 2²⁵⁵−19. The regular checks include the two scalar multiplication examples, iterations 1 and 1,000 in §5.2, and both parties' public keys and the shared secret in both directions in §6.1. `lake exe checkPrimitives --million` also checks iteration 1,000,000. [RFC 7748](https://www.rfc-editor.org/rfc/rfc7748.html#section-5.2)
- `QumProofs/ExecPrims.lean` instantiates `Spec.Prims` and `Spec.XPrims` with those functions. Algorithm 7 feeds successive 168-byte SHAKE128 blocks into `triples` and `sampleStep` and returns when it collects 256 coefficients. This loop uses `partial_fixpoint` with an unfolding equation and has no fixed read limit. The §7.2 predicate `ekValid` remains universally quantified. `decideEkValid_eq_classical` equates the executable bounded decision with the classical decision.
- `CheckKem.lean` calls the specification functions on the right-hand sides of the Rust refinement theorems and reads the same `tests/data` files as the Rust tests. For each parameter set it checks 25 key generation cases (ek and dk), 25 encapsulation cases (ciphertext, shared secret and decapsulation), 10 decapsulation cases, 10 ek validation cases and 10 dk validation cases. Key validation also includes the length checks corresponding to Rust's conversion to fixed-size arrays. Three X-Wing vectors compare public keys, ciphertexts and shared secrets from encapsulation and decapsulation. Three kyber-py KATs compare specified SHA3-256 digests for longer outputs and compare decapsulation keys byte for byte for valid ciphertext and ciphertext with its first bit flipped. The checker verifies the count of each category. On mismatch it reports the file, line and field and gives the first differing byte offset when byte values differ.

The prose following the pseudocode in draft §5.2.1 swaps the names of the two keys. The §5.1 length table, §5.2 pseudocode and Appendix C vectors agree that the 32-byte seed is the secret key and the 1,216-byte public key is the encapsulation input. [X-Wing draft-11 §5.2.1](https://www.ietf.org/archive/id/draft-connolly-cfrg-xwing-kem-11.html#section-5.2.1)

These vectors check the Lean specifications on the listed inputs. Section 2b describes Rust hash refinement for arbitrary bytes, the standards basis for tables and padding, and the SampleNTT termination condition.

### Release engineering checks

The Linux x86-64 CLI prints `qum 0.10.1`. Two clean offline unsigned 0.9.0 release builds reproduce the CLI and source archives and their inventories byte for byte. Manifest comparison uses `cmp`, and `sha256sum --strict --check SHA256SUMS` checks each manifest. Packages include the MIT notice. The CLI SBOM and release CBOM pass CycloneDX schema and reference checks. The SBOM's normal and build dependency names, versions and registry checksums correspond to the Cargo dependency tree and lockfile. The signing-key path and hosted release workflow are outside the recorded reproducibility checks. [Release instructions](docs/RELEASE.md)

`scripts/depcheck.py` checks 244 registry checksums across the four core lockfiles. Incorrect checksums and yanked versions fail validation. `cargo vet check --locked` passes in all four core workspaces with cargo-vet 0.10.3 using imported audits and version-specific exemptions. FrodoKEM adds `frodo-kem-rs` and three transitive crates to the development graph. The bindings repository checks its own lockfiles and audit stores. [Dependency checks](docs/RELEASE.md#dependency-checks) · [Core audit store](supply-chain/config.toml)

### FrodoKEM-1344-SHAKE

The standalone Rust module implements the salted SHAKE profile from `draft-longa-cfrg-frodokem-03` and targets ISO/IEC 18033-2:2006/Amd 2:2026 Clause 14. Deterministic key generation takes 112 bytes of randomness `s || seedSE || z`. Encapsulation takes 96 bytes `u || salt`. The public key, expanded secret key, ciphertext and shared secret are 21,520, 43,088, 21,696 and 32 bytes. Decapsulation takes a trusted expanded key. The standalone module has its own byte API and the v3 registry accepts only its listed recipient types. The clause-by-clause comparison with the ISO text remains open. [Public draft §§6–7 and parameter tables](https://www.ietf.org/archive/id/draft-longa-cfrg-frodokem-03.html) · [ISO amendment](https://www.iso.org/standard/86890.html) · [Rust API](src/frodokem.rs)

Lean proves byte-exact refinement of `keygen_internal`, `encaps_internal` and `decaps_internal` at the declared widths. The decapsulation result covers every fixed-width expanded key and ciphertext and both re-encryption equality outcomes. All public length errors preserve the supplied outputs and workspace. Component proofs cover the strict CDF and sign, SHAKE128 row expansion, consecutive SHAKE256 noise-matrix fills, complete matrix and message codecs, the streamed products and the full comparison and masked selection before the final two-part hash. The owned allocation and RNG adapters sit outside these refinements. Honest agreement requires a successful decoding premise or a noise bound that implies it. The probability of failure and physical erasure are outside the Lean model. [Executable specification](proofs/lean/QumProofs/FrodoSpec.lean) · [API refinements](proofs/lean/QumProofs/FrodoApi.lean) · [46 indexed theorems](AUDIT.md#salted-frodokem-1344-shake)

Rust and compiled Lean independently match the same pinned C-reference keypair, ciphertext, valid secret and rejection secrets for one bit edit in each of `c1`, `c2` and salt. The Rust differential test compares four deterministic cases against the dev-only `frodo-kem-rs` 0.10.0, including cross-decapsulation in both directions and the three rejection edits. `./scripts/frodokem-reference.py fixtures` reproduces the committed bytes. The separate `./scripts/frodokem-reference.py qualify` run checks all 100 upstream salted KATs using both original DRBG draws per record. The reference responses and AES-256 CTR-DRBG stay in the external download. [Fixture provenance and commands](tests/data/frodokem/README.md) · [Rust tests](tests/frodokem.rs) · [Lean checker](proofs/lean/CheckFrodokem.lean)

The deterministic calls reuse 48,384 bytes of scratch (47.25 KiB) in two 21,504-byte matrices, a 2,688-byte row and a 2,688-byte SHAKE buffer. The heap-backed adapters use `Box::write` and guard owned secret keys, shared secrets and RNG draws with `Zeroizing`, including partial-fill failure. Dropping the workspace clears both matrices and row buffers. Successful calls wipe named private matrices, sponge state, noise bytes, the recovered message and key candidates after their last use. The tests check that public length errors preserve outputs and that the workspace wipe clears a live allocation. Callers manage the storage and erasure of borrowed secrets. [Workspace and deterministic calls](src/frodokem.rs) · [Owned adapters](src/frodokem_alloc.rs)

Rust 1.96.0 emitted stack sizes give x86-64 release adapter frames of 152, 200 and 72 bytes for key generation, encapsulation and decapsulation. The `alloc`-only decapsulation adapter has a 64-byte release frame on Thumbv7EM and RV32IMAC. These release builds initialize the workspace in its allocation. The x86-64 debug workspace constructor has a 48,424-byte frame for the initializer. The figures exclude callees' frames. [Adapter source](src/frodokem_alloc.rs)

On a shared AMD EPYC 9654 pinned to logical CPU 24, Rust 1.96.0 release measures 10.713, 10.810 and 10.969 ms for key generation, encapsulation and decapsulation. Each result is the median of nine batches of ten with reused workspace. The no-heap cross-link uses nightly-2026-11-25 and section garbage collection. The reported stack sums static frames along the longest direct-call path, including the root. Workspace, caller buffers, startup and interrupts are separate. [Benchmark](tests/frodokem.rs) · [Bare-metal measurement script](research/nostd/measure.sh)

| Entry | Cortex-M4 `.text` bytes | Static stack bytes | RV32IMAC `.text` bytes | Static stack bytes |
| --- | ---: | ---: | ---: | ---: |
| Key generation | 15,848 | 1,744 | 8,786 | 1,808 |
| Encapsulation | 19,880 | 2,160 | 12,596 | 2,304 |
| Decapsulation | 23,504 | 2,264 | 13,712 | 2,384 |

```sh
taskset -c 24 cargo test --locked --release --test frodokem generic_bench -- --exact --ignored --nocapture
./research/nostd/measure.sh thumbv7em-none-eabihf frodokem
./research/nostd/measure.sh riscv32imac-unknown-none-elf frodokem
```

Memcheck exercises seeded key generation, encapsulation, valid decapsulation and three implicit rejections with marked secrets under automatic AVX2 and forced generic settings. The cross-target review checks 96 FrodoKEM instruction bodies, and BINSEC checks the CDF and sign, a complete 1,344-element row update and comparison of all 21,632 matrix bytes with both candidate keys secret. The binary regions have fixed entry layouts. Whole-call machine timing, other layouts remain open. [Marking policy](ctcheck/POLICY.md) · [Target review](ctcheck/TARGETS.md#standalone-frodokem-control-flow) · [BINSEC selector entry state](ctcheck/binsec/README.md#frodokem-selector-entry-state)

### ML-DSA

Rust and the independently executed Lean FIPS 204 specification share 39 NIST ACVP vectors. Each parameter set has two key generation vectors. Signature generation covers deterministic and caller-randomized modes of the internal and pure signing interfaces. Verification cases cover valid signatures and mutations to the message, commitment hash, response or hint. Each fixture line preserves its original `tcId`. The data come from `ML-DSA-{keyGen,sigGen,sigVer}-FIPS204/internalProjection.json` at the linked commit. [NIST ACVP-Server](https://github.com/usnistgov/ACVP-Server/tree/a7f283cdc87d2d6dd93c1bac59e5622c5f9f8324/gen-val/json-files) · [Vectors](tests/data/acvp_mldsa.txt)

Charon/Aeneas extracts the three internal entry points and the pure verification entry point v3 uses to check the context and sender signature. `verify_pure_spec` proves agreement with FIPS 204, including rejection of an overlong context. `keygen_internal_spec` proves byte-for-byte agreement with the specification for key generation from a fixed-length seed and preservation of output buffers on sampling exhaustion. `verify_internal_spec` covers arbitrary public keys, signatures and domain-separated messages, including invalid lengths, out-of-range response norms, and noncanonical hint indices, row boundaries or padding. Refinement also covers modular reduction, rounding, decomposition, hint arithmetic, forward and inverse NTT, vector and matrix operations, all four samplers, SHAKE128 and fragmented SHAKE256, key encodings, bit packing and the signature commitment. [Specification](proofs/lean/QumProofs/Fips204.lean) · [Key generation](proofs/lean/QumProofs/MldsaKeyGen.lean) · [Verification](proofs/lean/QumProofs/MldsaVerify.lean)

`sign_iteration_spec` proves that each iteration agrees with the specification on sampling exhaustion, rejection and acceptance, and that accepted signature encodings agree byte for byte. The theorem connects the matrix product, commitment hash, all norm checks, hint weight and signature encoding. `sign_internal_spec` combines the per-iteration proof with key decoding, message hashing, randomness derivation and the loop. It covers invalid lengths and sampling exhaustion. Both failures preserve the caller's signature buffer. The liveness premise for success is an accepting iteration within budget with every preceding iteration requesting a retry. Under that premise `signLoop_of_acceptance` proves that increasing the budget preserves the first successful result. The modular subtraction specification places the fixed modulus on the left to reduce kernel computation. `sub_eq_add_then_sub` proves equality with the alternate form by commutativity of addition. [Signing iteration](proofs/lean/QumProofs/MldsaSignIteration.lean) · [Internal signing](proofs/lean/QumProofs/MldsaSign.lean) · [Signing loop](proofs/lean/QumProofs/MldsaSignLoop.lean)

`cargo test --locked --release --test mldsa` also compares against development-only `fips204` 0.5.0. It checks keys and deterministic and caller-randomized signatures byte for byte across all three parameter sets and cross-verifies signatures. Tests cover empty messages, 255-byte contexts, SHAKE256 block boundaries, length checks, out-of-range responses, duplicate hints and noncanonical hint padding. Run `cd proofs/lean && lake exe checkMldsa` for the separate Lean specification vector check.

The implementation uses the Appendix C XOF byte bounds of 894 per ExpandA polynomial, 481 per ExpandS polynomial and 221 for SampleInBall. Signing allows up to 821 attempts, the value in the NIST July 2026 errata. At the limit it returns the fixed `SamplingLimit` error and wipes secret intermediate buffers. Secret coefficients use integer multiply-and-shift and masked reduction. Verification checks lengths, canonical hint encoding and response norms at its entry point. [FIPS 204 and errata](https://csrc.nist.gov/pubs/fips/204/final)

`decompose` first shifts `x + gamma2 - 1` by the power of two in `2 * gamma2`. For the remaining input `n` and odd divisor `d`, let `B = 2^k` and `m = ceil(B/d)`. Then `n*m/B = n/d + n*(m*d-B)/(d*B)`. If `n*(m*d-B) < B`, the error is less than `1/d`, the smallest distance from a noninteger `n/d` to the next integer. Both expressions have the same floor. Both products fit in `u32`.

| `gamma2` | `2 * gamma2` | Maximum `n` | `k` | `m` | `m*d - B` |
|---:|---:|---:|---:|---:|---:|
| 95,232 | `2^11 * 93` | 4,138 | 18 | 2,819 | 23 |
| 261,888 | `2^9 * 1023` | 16,879 | 25 | 32,801 | 991 |

The Rust regression checks both outputs for all 16,760,834 pairs of residue and rounding parameter. Lean checks exact refinement of FIPS 204 decomposition and the resulting high bits, low bits and hint operations. Power2Round and the modulus fold use shifts and masks. ExpandS reduces its four-bit sample modulo five with a reciprocal. UseHint wraps the adjacent high part at the public bounds 44 and 16. [Rust arithmetic and exhaustive test](src/mldsa/arith.rs) · [ExpandS](src/mldsa/sampling.rs) · [Arithmetic refinement](proofs/lean/QumProofs/MldsaArith.lean)

Valgrind marks the signing secret key, message and randomness for all three parameter sets. Signing releases the public-key seed, the combined result of each iteration and the public hint row of a successful signature. Each iteration computes every norm and hint-weight check. BINSEC checks norm reduction across a full response polynomial and LowBits, residual norm and MakeHint for both `gamma2` values. It also checks the combined verdict predicates before release. For each of the three sets, the SampleInBall check starts at secret SHAKE output and passes every candidate-byte scan and polynomial update. The iteration count reveals the number of masks tried before success or failure, and the count for deterministic signing can leak information about a secret message. ExpandS in key generation uses variable-time rejection sampling. Verification permits variable time. [Release boundaries](ctcheck/POLICY.md) · [Binary regions and endpoints](ctcheck/binsec/README.md#ml-dsa-signing-entry-states)

The x86-64 release measurement is in µs per call. Each result is the median of nine batches of 100 calls. Signing varies the first byte of a 1,024-byte message. Reproduce with `cargo test --locked --release --test mldsa_bench -- --ignored --nocapture`.

| Parameter set | Seeded key generation | Deterministic signing | Verification |
|---|---:|---:|---:|
| ML-DSA-44 | 109.0 | 652.9 | 137.7 |
| ML-DSA-65 | 183.3 | 1027.9 | 188.6 |
| ML-DSA-87 | 272.7 | 1157.2 | 297.9 |

### SLH-DSA

The six pure SLH-DSA SHAKE parameter sets share `src/slhdsa.rs` and the tree algorithms. Signatures are R ‖ SIG_FORS ‖ SIG_HT and public keys are PK.seed ‖ PK.root. The pure interface formats messages as `00 ‖ byte(|ctx|) ‖ ctx ‖ M` and the internal interface accepts the formatted bytes. SHAKE256 absorbs arbitrary-length messages in fragments. The caller provides the signature buffer. The maximum recursion depths are nine for XMSS and 14 for FORS. Production code reuses the in-tree SHAKE256 and its proved fragment absorption. SHA-2 sets, HashSLH-DSA and standalone C/Wasm entry points are outside 0.10.1. The v3 byte interfaces expose the registered file signature profiles. [FIPS 205](https://csrc.nist.gov/pubs/fips/205/final) · [Rust API](src/slhdsa.rs) · [WOTS+, XMSS, FORS and hypertree](src/slhdsa/tree.rs)

For all six sets, Lean checks address and byte encodings, digest splitting, the WOTS+ chain and its key generation, signing and public-key recovery, XMSS nodes, signing and public-key recovery, FORS nodes, signing and public-key recovery, and hypertree signing and verification. `slh_keygen_internal_spec` gives the complete public and secret key bytes at valid lengths. `slh_sign_internal_spec` gives the complete signature at valid lengths, both with supplied `opt_rand` and with PK.seed. Two other theorems prove that these internal APIs return `InvalidLength` and preserve buffers when an input or buffer length is invalid. `slh_verify_internal_spec` gives the verification result for arbitrary public key, message and signature bytes, including invalid public-key or signature lengths. Tests cover pure-interface context formatting, combined seeds and randomized wrappers. Cryptographic security, machine-level timing and physical erasure lie outside the functional proofs. [Executable specification](proofs/lean/QumProofs/Fips205.lean) · [Key generation](proofs/lean/QumProofs/SlhdsaKeygen.lean) · [Signing and verification](proofs/lean/QumProofs/SlhdsaInternal.lean) · [Theorem index](AUDIT.md#fips-205-slh-dsa)

Rust and Lean use the same 18 NIST ACVP records. Key generation and signature generation each cover all six sets. Signing covers deterministic and caller-randomized paths. Six sigVer records cover both interfaces, valid signatures, R/FORS/HT tampering and an overlong signature. Rust also compares keys and signatures with RustCrypto for all six sets, verifies in both directions, checks context and length errors and exercises the system RNG wrappers. Native no-default-features and heap-free Thumbv7EM and RV32IMAC release builds pass. [Data source and tcId](tests/data/acvp_slhdsa.md) · [Rust tests](tests/slhdsa.rs) · [Lean checker](proofs/lean/CheckSlhdsa.lean)

RustCrypto `slh-dsa` is a development-only dependency. The source and static FFI cryptographic inventories list all six sets, their OIDs and their SHAKE256 dependency. [Dependencies](AUDIT.md#toolchain-and-dependencies) · [Release instructions](docs/RELEASE.md)

Memcheck checks key generation and signing for 128s, 128f, 192f and 256f with marked seeds and/or additional randomness. Signing treats the message, context, public key and R in the output buffer as public. FORS and the hypertree choose indices and paths from a digest of these public values. The WOTS+ chain runs a fixed 15 steps with masked updates and covers intermediate roots that remain marked. Internally generated seeds and additional randomness, named PRF buffers and unreleased WOTS+ and FORS secrets are wiped after their last use. Callers handle their own seeds, randomness and secret keys. Cross-target disassembly checks seven SLH-DSA bodies in each of four release libraries, including the WOTS+ chain selection on Thumb. [Release boundaries](ctcheck/POLICY.md) · [Cross-target scope](ctcheck/TARGETS.md)

SLH-DSA timing evidence comes from Memcheck and cross-target disassembly. The QUM 0.10.1 BINSEC baseline includes the v3 recipient scan among its 39 completed regions. [Release binary qualification](ctcheck/binsec/README.md#qualified-regions)

Release benchmark medians on AMD EPYC 9654 logical CPU 24 are in milliseconds. Each measurement uses five rounds of one keygen, one sign or ten verifies, with a 1,024-byte message. Reproduce with `taskset -c 24 cargo test --locked --release --test slhdsa bench_slhdsa -- --ignored --nocapture`. [Benchmark source](tests/slhdsa.rs)

| SHAKE parameter set | Keygen | Sign | Verify |
|---|---:|---:|---:|
| 128s | 138.669 | 1119.245 | 1.900 |
| 128f | 2.181 | 57.085 | 5.694 |
| 192s | 204.973 | 1940.312 | 2.712 |
| 192f | 3.114 | 88.091 | 8.254 |
| 256s | 135.358 | 1735.260 | 4.836 |
| 256f | 9.607 | 195.594 | 8.856 |

## 2. Kani formal proofs (`mod proofs` in `src/mlkem.rs`)

Kani is a bounded model checker for Rust. It exhaustively verifies assertions for **all** inputs meeting their premises and automatically checks every integer overflow, out-of-bounds access and `debug_assert!`.

| Harness | Proved property for all inputs |
|---|---|
| `div_q_exact` | Division-free `div_q(a)` = ⌊a/q⌋ and `modq(a)` = a mod q for a ∈ [0, 2²⁶) |
| `compress_1` / `compress_du` / `compress_dv` | `compress` equals round((2ᵈ/q)·x) mod 2ᵈ in FIPS 203 equation (4.7). Decompression gives a result < q and the round-trip error is ≤ round(q/2ᵈ⁺¹). |
| `decompress_any_input` | Any d-bit input, including adversarial ciphertext, decompresses to < q without overflow. |
| `byte_decode_range` | Decoding arbitrary bytes gives valid coefficients (< q for d = 12 and < 2ᵈ otherwise). |
| `byte_encode_decode_roundtrip` | Encoding and decoding a valid polynomial recovers the original value for d = 12 and d_u. |
| `byte_encode_small` | Encoding for d = 1 and d_v does not overflow. |
| `butterflies` | Forward and inverse NTT butterflies satisfy the `modq` premise and output < q without overflow for arbitrary valid inputs and all 128 twiddle factors. |
| `base_case_multiply` | Base case multiplication outputs < q without overflow for arbitrary valid inputs and all 128 γ values. |
| `add_sub_range` | Polynomial addition and subtraction output < q without overflow. |
| `cbd_range` | For arbitrary PRF output, CBD samples are in [−η, η] modulo q without underflow. |

These 12 harnesses verify the formulas and safety within their respective input ranges. The dk hash check in decapsulation can return early, and the rejection sampling loop on public data depends on its input. `mlkem_decaps_spec` and `mlkem1024_decaps_spec` cover full `decaps` for both sets, with arbitrary fixed-size dk and ciphertext. `exec_primsOK` supplies the concrete hash instance. The next section describes the `SampleTerminates` premise.

### C binding pointers and callbacks

The bindings repository's C job runs native Rust tests in `ffi/`, `./ffi/check.sh` and `./ffi/test-c.sh`. The last script checks the header and uses a C compiler and Memcheck to exercise both link modes and the C call boundary. [QUM bindings](https://github.com/vaderyang/qum-bindings)

- **Miri** (nightly-2026-11-25, `-Zmiri-strict-provenance`) exercises the 12 v2 C entry points and the four v3 entry points. V3 Miri cases include malformed views, rejected IDs and invalid ownership slots, and the C suite exercises the successful v3 paths. Rust-defined `extern "C"` callbacks exercise short reads and writes, EOF, zero writes, negative and oversized counts, missing callbacks and flush failure. The tests also check empty views, null pointers, misaligned slots, length and address overflow, occupied slots and freeing again through the cleared slot. Seed, public key and ciphertext views are reused in calls while their buffers are live. Tests simulate Rust panics in construction and destruction and check the return code and slot state. Callbacks always return normally.
- **Kani 0.68.0** has six harnesses using the functions the binding executes. For arbitrary machine-word addresses and lengths, the harnesses check empty views and combinations that must be rejected, including null pointers, lengths above `isize::MAX` and end address wraparound. Valid views cover every subinterval of an eight-byte symbolic array. For arbitrary `isize` results and `usize` capacities, counts succeed exactly when nonnegative and within capacity. The ownership model starts with an empty slot or an exclusive `Box<u32>` in the slot. It checks successful and failed construction, rejection of occupied slots, freeing and freeing again, plus null and misaligned slot addresses. Status mapping covers every QUM error variant and its C integer value. CBMC uses memory leak checking and an unwind bound of four with unwinding assertions enabled.
- The fixed-seed randomized test supplies byte views to decryption, seed import and public-key validation via the C ABI. Native execution runs 96 cases and Miri runs six, including correct key lengths, random lengths and ciphertext with valid magic. Each case checks the permitted status codes, output slots and ownership cleanup. Both runs execute the real cryptographic operations.

On Linux x86-64 the release check passes seven Miri tests and six Kani harnesses. A measurement of the v2-only checks gives about 108 seconds for `./ffi/check.sh` with an existing Miri sysroot.

These checks assume the C contract in the header. Callers provide valid memory ranges, initialized exclusive slots, valid handle provenance and lifetimes, the bytes actually accessed and initialized by callbacks, and inter-thread synchronization. Miri covers executed Rust paths and Kani covers the stated models. Forged handles, dangling pointers, out-of-bounds C callbacks and access after free are outside scope. Physical wiping depends on the compiler and `zeroize`. The caller must discard received plaintext when streaming decryption fails. [Header](https://github.com/vaderyang/qum-bindings/blob/v0.9.0/include/qum.h)

## 2b. Lean 4 functional correctness proofs (`proofs/lean/`, Aeneas)

Charon and Aeneas automatically translate `src/chacha.rs`, `src/poly1305.rs`, `src/keccak.rs`, `src/x25519.rs`, `src/ntt.rs`, `src/codec.rs`, `src/sampling.rs`, `src/implicit_rejection.rs`, `src/kpke.rs`, `src/mlkem.rs`, `src/mlkem1024.rs`, `src/hybrid.rs`, `src/format.rs` and `src/stream_core.rs` into Lean 4 (`proofs/lean/Qum/Funs.lean`). The extracted computations include integer operations, array access and `debug_assert!` failure paths. OS randomness, wiping and `declassify` in `src/primitives.rs` correspond to opaque constants or handwritten models in `Qum/FunsExternal.lean`. The file also models dispatch in `src/simd.rs`. Charon extracts the closures at the three call sites. The boundaries of primitives, allocation and actual I/O are described below. [Charon](https://github.com/AeneasVerif/charon) · [Aeneas](https://github.com/AeneasVerif/aeneas) · [Extraction script](proofs/lean/extract.sh)

### FIPS 202 byte-oriented hashing

- `Fips202Tables.lean` derives all 25 ρ offsets from the coordinate traversal and triangular numbers in Algorithm 2 and the 24 ι constants from the shift register in Algorithm 5 and bit positions in Algorithm 6. It checks the forward writes of π against the standard's inverse lookup coordinates. It also proves that `rot_lane` is 64-bit rotation left, including offset zero. `padding_bits_spec` shows that the least-significant-bit-first expansion of padding of any positive byte length is exactly the SHA-3 domain bits 01 or SHAKE domain bits 1111, followed by 1, the required number of zeros and 1. The two 1 bits may share a byte. [FIPS 202 §§3–6 and Appendix B.1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf)
- `Keccak.lean` proves that the extracted `round` equals `Fips202.round` for all 25 `u64` words and any round constant. Induction on the round count equates the Rust loop with a fold over the specification's order of constants. The column parity, rotation and nonlinear row proofs keep all input words symbolic.
- `KeccakBytes.lean` and `KeccakSponge.lean` prove that bytes are XORed into lanes in little-endian bit order and outputs come from the correct lanes. For arbitrary Rust input and output slices, a rate of 1 to 168 bytes and a one-byte delimiter, `sponge_spec` guarantees the extracted implementation succeeds, preserves output length and gives every byte of `Fips202.sponge`. Input ending at a full block absorbs a separate padding block. The theorem covers zero-length output and output spanning arbitrarily many blocks. `shake128Blocks_spec` proves that reading any number of successive 168-byte blocks from the initial state agrees with one-shot SHAKE128 of the same length.
- `KeccakPrims.lean` instantiates these results as H, G (including the 32-byte split), J, PRF (including seed ‖ nonce) and the X-Wing SHAKE256-96. The public API and file format use the same extracted code. The trusted transcription includes agreement of FIPS 202 bit order, sponge construction and function parameters with the standard. The proofs cover byte-string interfaces and functional correctness. Collision resistance and XOF pseudorandomness are cryptographic assumptions.
- Default `cargo test` compares against the development dependencies RustCrypto SHA3-256/512 and SHAKE128/256. Each run generates random inputs and covers lengths 0 and 1, lane boundaries, full blocks at all three rates and lengths on both sides, multi-block messages, and cross-block squeezing up to 4,097 bytes.
- The sponge and SampleNTT each hold one 25-lane state. Absorption and squeezing run in place and call `wipe_lanes` on completion. The 24 rounds of each permutation share two scratch arrays (five θ column corrections and 25 ρ/π outputs). Each round overwrites them completely, and both are wiped at the end. `wipe_bytes` clears the whole 168-byte padding buffer, the 64-byte G digest before splitting, the PRF's 33-byte input, SampleNTT's 34-byte input and each sampling block. Lean models lane wiping as returning an all-zero array of the same length. Physical erasure depends on `zeroize`, and compiler-generated copies in registers or on the stack lie outside the model. `objdump -Cd` on the Rust 1.96.0 x86-64 release benchmark shows the stores clearing both scratch arrays before `keccak_f1600` returns. Other compiler-allocated stack slots still contain lane values at return.

### HMAC-SHA3-512

`sha3_fragments_spec` proves that from the extracted Rust initial state, any number of updates and the final padding give the FIPS 202 SHA3-512 of the concatenated bytes. `hmac_sha3_512_spec` proves that the 64-byte output equals the executable RFC 2104 specification for every pair of key and message slices. Incremental SHAKE256 and SHA3-512 share the invariant for full blocks and remaining bytes. [Proof](proofs/lean/QumProofs/Hmac.lean) · [HMAC specification](proofs/lean/QumProofs/HmacSpec.lean)

HMAC uses 72-byte blocks and hashes keys longer than a block with SHA3-512 first. Rust and Lean share four NIST examples covering short, block-length and long keys and a truncated tag. The fourth checks the first 32 bytes. The file suite always uses a full 64-byte tag. Rust also compares with RustCrypto for arbitrary fragmentation of empty input and several block boundaries. [NIST examples](https://csrc.nist.gov/csrc/media/projects/cryptographic-standards-and-guidelines/documents/examples/hmac_sha3-512.pdf) · [Test data](tests/data/hmac-sha3-512.txt)

### QPK and QSK key containers

The executable Lean specification proves round trips for serialized canonical public keys and valid QSK fields. The fingerprint input uniquely binds the algorithm and raw public key. Extracted Rust fingerprinting refines SHA3-512 and the protection parameter check implements the memory, pass, lane and divisibility bounds exactly. Parser rejection or passphrase length rejection makes the extracted unlock driver return before calling the KDF, preserving its initial state. The KDF adapter calls `argon2id` and delegates memory reservation to its allocator. [Container specification](proofs/lean/QumProofs/KeySpec.lean) · [Rust refinement](proofs/lean/QumProofs/KeyFiles.lean)

Rust tests use the development-only Argon2 and ChaCha20-Poly1305 dependencies to generate complete independent QSK files for X-Wing, ML-KEM-1024, ML-DSA-65 and ML-DSA-87. Independent fixture checks also cover the four SLH-DSA and composite signing profiles. They compare raw bytes, unlock results and public-key fingerprints and cover parameter boundaries, wrong passphrases, tag modification, reprotection and legacy key identity. Bidirectional refinement of the full Rust public key parser and QSK parser against the specification remains open, as does an end-to-end unlock round trip composing seed expansion, allocation failure, KDF and AEAD. [Tests](tests/key_files.rs)

### RFC 7693 and RFC 9106

- `Rfc7693.lean` defines unkeyed BLAKE2b, tracks the byte count and retains the final block. Rust refinement covers 12-round compression, the 128-bit byte counter, final-block flag, empty input, exact full blocks, arbitrary fragments and output of 1–64 bytes. The Appendix A vector check compares the first-round state and final digest. Valgrind checks branches and memory addresses with marked data on paths for messages of 0, 3, 128 and 257 bytes. [RFC 7693](https://www.rfc-editor.org/rfc/rfc7693.html) · [Compression](proofs/lean/QumProofs/Blake2b.lean) · [Hashing](proofs/lean/QumProofs/Blake2bHash.lean)
- `Rfc9106.lean` defines H0, H′, BlaMka, row and column permutations, the reference window, filling by slice and XOR of the final column. The BLAKE2b byte counter in RFC 9106 §3.2 uses the length before padding as in RFC 7693 §3.3. Address generation in §3.4.1.2 generates an address block even when fewer than 128 indices remain at the end of the segment. The specification vector check covers §5.3 H0, the words from the first and last blocks at the end of each pass, and the tag. [RFC 9106](https://www.rfc-editor.org/rfc/rfc9106.html) · [Specification](proofs/lean/QumProofs/Rfc9106.lean)
- The Argon2id matrix uses lanes as rows. The loop invariant equates each Rust write with the specification update by pass, slice, lane and segment position. Index proofs cover the same-lane condition in the initial pass, starting index wraparound, reference window width and 64-bit intermediate products. The address-cache invariant changes address blocks at 128-position boundaries. The finalization theorem covers XOR of the last column, LE64 encoding and H′. The end-to-end theorem assumes RFC-compliant parameters, an initially zero matrix of length `m'` and a tag buffer of the required length. It also proves the modeled matrix is all zero afterwards. [Indexing](proofs/lean/QumProofs/Argon2Index.lean) · [Filling](proofs/lean/QumProofs/Argon2Fill.lean) · [Complete computation](proofs/lean/QumProofs/Argon2Derive.lean)
- The Rust wrapper checks lengths, lanes, passes, minimum memory and platform allocation limits before reserving the matrix and output with `try_reserve_exact`. The wrapper handles allocation and error mapping. The proof starts with allocated buffers. The H0 buffer is wiped after lane initialization and the matrix after derivation. Physical erasure depends on `zeroize` and the compiler. The caller manages input slices and the returned tag. Argon2id uses data-independent addressing in the first two slices of the first pass. Later addresses depend on password-derived block contents. The reference lane uses a reciprocal of the public lane count and a single masked correction. The reference column wraps its bounded offset with the same correction. Lean proves that both computations agree with the RFC remainders. [RFC 9106 §7](https://www.rfc-editor.org/rfc/rfc9106.html#section-7) · [Index refinements](proofs/lean/QumProofs/Argon2Index.lean)
- Default tests check Rust and Lean against the same data. Additional vectors from `blake2` 0.10.6 and `argon2` 0.5.3 cover variable BLAKE2b digest lengths and multi-block messages, and Argon2id memory rounding, address caching across 128 positions, cross-block H0 input and tags longer than 64 bytes. Rust also runs randomized tests of fragmented hashing and small-memory Argon2id. Both reference crates are development-only. [BLAKE2b vectors](tests/data/blake2b.txt) · [Argon2id vectors](tests/data/argon2id.txt)

The benchmark on AMD EPYC 9654 logical CPU 18 uses Rust 1.96.0 release and RFC 9106's second recommended configuration (64 MiB, three passes, four lanes and a 32-byte tag). Both implementations run serially, include allocation and derivation, and alternate over seven runs each. Median latency is 249.2 ms for QUM and 122.3 ms for RustCrypto `argon2` 0.5.3. Reproduce with `taskset -c 18 cargo test --locked --release --lib argon2id_timings -- --ignored --nocapture`. [Benchmark source](src/kdf/tests.rs)

### RFC 8439 chunked authenticated encryption

- For arbitrary 32-byte keys, 12-byte nonces and 32-bit counters, `block_spec` proves that the extracted code computes the specified 64-byte block. The proof covers little-endian loading, column and diagonal rounds, ten double rounds, addition of the initial state and serialization. `crypt_spec` proves that full blocks and a short final block, up to 65,536 bytes in all, are XORed with the keystream starting from counter 1. [ChaCha20](proofs/lean/QumProofs/ChaCha.lean) · [Chunk XOR](proofs/lean/QumProofs/ChaChaCrypt.lean)
- For each 1,024 bytes, the extracted code lays out sixteen consecutive counter states by word. The proof projects each matrix column onto an RFC state and checks initialization, ten double rounds and little-endian feed-forward and XOR. Splitting the recursive specification at 64-byte boundaries joins the batched prefix and scalar tail into `crypt_spec`. [Batched rounds](proofs/lean/QumProofs/ChaChaBatch.lean) · [In-place XOR and counters](proofs/lean/QumProofs/ChaChaBatchCrypt.lean)
- Poly1305 represents its accumulator in 44-, 44- and 42-bit limbs with room for a carry in intermediate limbs. Full 16-byte blocks load little-endian and short tails are zero-padded. The proof bounds the limbs after message addition and the key limbs multiplied by 20 within `u64`, then uses wide `u128` products. `update_spec` proves all `u128` multiply-adds are in range, the two low carries preserve the value, and folding the high carry by 2¹³⁰ ≡ 5 preserves congruence. `finish_spec` proves that the carry after adding 5 is equivalent to the accumulator being at least the modulus, and masked correction and addition of the key followed by taking the low 128 bits yield the specified tag. [Multiplication and bounds](proofs/lean/QumProofs/Poly1305Update.lean) · [Final reduction](proofs/lean/QumProofs/Poly1305Finish.lean)
- `authenticate_spec` proves equivalence to running the natural-number specification directly over the RFC message. It covers deriving the key from the first 32 bytes at counter zero, clamping, padding AAD and ciphertext to multiples of 16 bytes separately, appending two little-endian 64-bit lengths and emitting a 16-byte tag. Each input can have any slice length below 2⁶⁴. `valid_tag_spec` proves the full bitwise comparison is equivalent to tag equality. `exec_aeadOK` supplies all AEAD contracts for the file format. `RFC8439.aeadCorrect` supplies specification-level round trips and length expansion. [Poly1305 MAC](proofs/lean/QumProofs/Poly1305Aead.lean) · [Seal, Open and instantiation](proofs/lean/QumProofs/ChaChaAead.lean) · [Round trip](proofs/lean/QumProofs/Aead.lean)
- Rust differential tests use random keys, nonces, AAD and plaintext against RustCrypto. Each run includes 20 fixed lengths and 80 random lengths in 0–131,073, covering the 16-, 64-, 1,024-, 2,048-, 65,536- and 131,072-byte boundaries and adjacent lengths. They check byte-for-byte ciphertext and tag agreement, successful open and rejection of invalid tags and inputs shorter than a tag. [Differential tests](src/chacha/tests.rs)
- Regenerating the existing 31-byte plaintext file vector with the in-tree AEAD produced exactly the recorded ciphertext bytes, including the header and tag. [Generator](fuzz/examples/seed.rs) · [Recorded vector](fuzz/corpus/decrypt/short.seed)

### RFC 7748 X25519

`x25519_spec` and `x25519_base_spec` prove the extracted Rust succeeds for every 32-byte scalar and u-coordinate and produces the 32 output bytes of `RFC7748.x25519`. General points and the base point share the ladder loop. `checkPrimitives` runs the specification independently. [RFC 7748 §5](https://www.rfc-editor.org/rfc/rfc7748.html#section-5)

- Field elements use five little-endian radix-2⁵¹ limbs. Products accumulate in `u128` and carries beyond bit 255 fold back by multiplication by 19. The proof gives stepwise overflow bounds and the return invariant. Limb 1 is below 2⁵¹ + 2²⁰ and all others are below 2⁵¹. After canonicalization every limb is below 2⁵¹ and the represented integer is the least nonnegative residue modulo p. [Field operations and canonicalization](proofs/lean/QumProofs/X25519Field.lean)
- Bit copying maintains an invariant on the written prefix. Decoding ignores bit 255 and accepts p through p+18. Encoding writes the canonical residue in little-endian order. The scalar proof checks each mask bit and equates the clamped 32-byte little-endian integer with `decodeScalar25519`. [Byte encoding and decoding](proofs/lean/QumProofs/X25519Bytes.lean) · [Scalar clamping](proofs/lean/QumProofs/X25519Scalar.lean)
- XOR-mask swapping holds for both control bits. The four projective coordinates of one step match the RFC doubling and differential addition formulas. Loop induction covers all 255 consecutive steps and the final swap. A fixed addition chain computes z^(p−2), including z = 0. The theorem connects Rust to the executable specification. Cryptographic hardness, running time on particular hardware and physical wiping require separate review. [Conditional swap](proofs/lean/QumProofs/X25519Swap.lean) · [Ladder step and inversion](proofs/lean/QumProofs/X25519Ladder.lean) · [End-to-end refinement](proofs/lean/QumProofs/X25519Refinement.lean)
- Rust compares 128 random scalar and coordinate pairs with Dalek per run and systematically checks noncanonical values, high-bit aliases, low-order points, all-zero input and RFC iterations 1 and 1,000. The X-Wing public-key fuzz path recomputes the ephemeral public key and DH with Dalek and checks the combined shared secret with independent SHA3. Valgrind exercises the whole ladder through X-Wing with marked secret seeds and encapsulation randomness. [Differential tests](src/x25519/tests.rs) · [Fuzz tests](fuzz/fuzz_targets/xwing.rs)

A 2,000-run X-Wing fuzz campaign exercises the Dalek cross-check. [Fuzzing record](FUZZING.md)

### FIPS 203, X-Wing and the file format

**Main theorems.** For any array f of 256 coefficients all below q,

- `ntt_spec` (`QumProofs/Ntt.lean`) proves Rust's `ntt(f)` terminates without panic, overflow, out-of-bounds access or assertion failure. The output coefficients are below q and `toPoly (ntt f) = Spec.ntt (toPoly f)`, giving equality over Z_q with FIPS 203 **Algorithm 9**.
- `ntt_inv_spec` (`QumProofs/NttInv.lean`) gives the same three properties for `ntt_inv(f)` with `toPoly (ntt_inv f) = Spec.nttInv (toPoly f)`, matching FIPS 203 **Algorithm 10**, including the final scaling by 3303 = 128⁻¹. It also proves `i - 1` never underflows in the middle loop.
- `multiply_ntts_spec` (`QumProofs/MultiplyNtts.lean`) gives the same three properties for `multiply_ntts(f, g)` on two valid inputs, with `toPoly (multiply_ntts f g) = Spec.multiplyNTTs (toPoly f) (toPoly g)`, matching FIPS 203 **Algorithms 11 and 12**.
- `poly_add_spec` and `poly_sub_spec` (`QumProofs/PolyAddSub.lean`) prove Rust's `poly_add` and `poly_sub` give valid outputs and equal `Spec.polyAdd` and `Spec.polySub` in R_q, namely coefficientwise addition and subtraction (FIPS 203 §2.4.4). `toPolynomial_polyAdd` and `toPolynomial_polySub` identify those specifications with Mathlib polynomial addition and subtraction. The proof handles `poly_add` updating `a` in place. `poly_sub` adds q before subtracting b[i], and the proof rules out U32 underflow.
- **Compression and encoding** (`src/codec.rs`, `QumProofs/Codec.lean`).
  - `compress_spec` and `decompress_spec` prove that for 1 ≤ d ≤ 11, Rust's `compress` and `decompress` equal FIPS 203 equations (4.7) and (4.8), which round (2^d/q)·x to the nearest integer then reduce modulo 2^d, and round (q/2^d)·y to the nearest integer, respectively. Ties round up. Decompression gives a result below q.
  - `byte_encode_spec` and `byte_decode_spec` prove that for 1 ≤ d ≤ 12, Rust's streaming accumulator appends one coefficient or byte at a time and emits full units, with byte-for-byte agreement with FIPS 203's bitwise Algorithms 3–6 (BitsToBytes, BytesToBits, ByteEncode and ByteDecode). Each decoded coefficient is below m (m = q for d = 12). The bit invariant identifies accumulator bit t with the corresponding bit of the specified stream and bounds the accumulator below 2^bits, ruling out u32 overflow.
- **Sampling** (`src/sampling.rs`, `QumProofs/Sampling.lean`).
  - `cbd_spec` proves that for 1 ≤ η ≤ 3 and 64·η input bytes, Rust's `cbd` always succeeds and gives valid outputs, coefficientwise equal over Z_q to FIPS 203 Algorithm 8 (SamplePolyCBD_η).
  - `rej_sample_spec` proves that Rust's `rej_sample` processes each three-byte group in an XOF output block exactly as in lines 5–13 of Algorithm 7 (`Spec.sampleStep`), including splitting d1 and d2 with bit operations and stopping writes at 256 accepted coefficients.
  - `sampleNTT_blocks` equates rejection sampling on successive output blocks of length divisible by three, such as 168 bytes, with Algorithm 7 (`Spec.sampleNTT`) on their concatenation.
  - `sample_ntt_spec` relates extracted SHAKE128 initialization, reading, block transitions and rejection looping to `Spec.Exec.prims.SampleNTT`. The premise `SampleTerminates msg` asserts a natural number of blocks within which the concrete SHAKE128 stream yields 256 valid coefficients. That number exists only in the proof. Rust and the specification keep reading until they have enough. Every 12-bit candidate in a block may be ≥ 3329 and be rejected. In the independent uniform byte-stream model the probability of collecting enough in finitely many blocks tends to 1 as the block count grows. Neither blockwise equivalence nor this probability estimate proves that the concrete stream for every seed yields enough. Without a witness the theorem gives no conclusion about success or output. FIPS 203 Appendix B recommends keeping the loop unbounded wherever possible. If a cap is used, Table 4 gives a minimum of 280 three-byte draws and requires destruction of intermediate results on reaching the cap. [FIPS 203 Algorithm 7 and Appendix B](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf#page=55)
- **K-PKE and ML-KEM composition** (`src/kpke.rs`, specification `QumProofs/KemSpec.lean`, proofs `QumProofs/Kpke.lean`).
  - `KemSpec.lean` transcribes FIPS 203 **Algorithms 13–18** and the §7.2 and §7.3 input checks line by line. The k/d_u/d_v values are 3/10/4 for 768 and 4/11/5 for 1024, with η₁ = η₂ = 2 for both. H, G, J, PRF and SampleNTT are parameters `P : Spec.Prims`, matching their use in the definition of ML-KEM in FIPS 203 §4.1.
  - The parameterized theorems take `PrimsOK P`. `exec_primsOK` provides the contract for `Spec.Exec.prims` with proved hash and XOF behavior. Its only premise is the finite-block witness above for each 32-byte ρ and two index bytes. For example, `mlkem_decaps_spec Spec.Exec.prims (exec_primsOK live)` gives the theorem for decapsulation with the actual FIPS hashes.
  - `kpke_keygen_spec_for`, `kpke_encrypt_spec_for` and `kpke_decrypt_spec_for` prove Algorithms 13, 14 and 15 for both parameter sets. The names without `_for` denote the 768 instances. `kpke_keygen_spec`, `kpke_encrypt_spec` and `kpke_decrypt_spec` prove success for the three Rust entry points, ruling out overflow, bounds errors and panics, with byte-for-byte agreement on outputs. The first two use `PrimsOK`. The proofs cover the following.
    - The index order Â[i][j] = SampleNTT(ρ‖j‖i).
    - Use of Âᵀ in encryption (Σ_j Â[j][i]∘ŷ[j]).
    - PRF nonces 0..2, 3..5 and 6, in order.
    - The write position of each 384- or 320-byte block in ek, dk and c.
    - Compression, encoding and decoding parameters.
  - `keygen_internal_spec` gives dk = dk_PKE ‖ ek ‖ H(ek) ‖ z (Algorithm 16).
  - `check_ek_spec` proves that `check_ek` is true exactly when ByteEncode₁₂(ByteDecode₁₂(·)) preserves all three 384-byte ek blocks (the §7.2 modulus check).
  - `encaps_internal_spec` gives `None` on check failure. Otherwise (K, r) = G(m ‖ H(ek)) and the result is (K, K-PKE.Encrypt(ek, m, r)) (Algorithm 17).
  - `decaps_internal_spec` extracts dk_PKE, ek, h and z at the FIPS 203 offsets in dk. It gives `None` if H(ek) ≠ h (§7.3) and otherwise returns `if c ≠ c' then J(z‖c) else K'` (Algorithm 18, including **implicit rejection**).
  - `ciphertext_diff_spec` proves that the OR of the bytewise XOR differences across all 1088 bytes of the 768 ciphertexts is zero exactly when the ciphertexts are equal. The mask lemma covers all 256 difference values, yielding `0xff` for zero and zero otherwise. `ciphertext_diff_spec_for` extends this to arbitrary fixed-size arrays. `ct_select_spec_for` proves that the 32 masked output bytes equal the corresponding key. The decapsulation theorems use the selection theorem for the extracted implementation directly. [Selection proof](proofs/lean/QumProofs/CtSelect.lean)
  - **Additional trusted premises.**
    - The concrete instance requires the SampleNTT termination witness above.
    - The handwritten models in `FunsExternal.lean` represent `wipe*` as assigning zeros and `declassify` as a no-op. Their semantics require manual review. See the model declarations in the audit checklist.
    - `KemSpec.lean` faithfully transcribes FIPS 203. The specification file is about 125 lines.
- **Public API and X-Wing** (`src/mlkem.rs`, `src/mlkem1024.rs`, `src/hybrid.rs`, specification `QumProofs/XWingSpec.lean`, proofs `QumProofs/XWing.lean`).
  - `XWingSpec.lean` transcribes draft-connolly-cfrg-xwing-kem-11 §§5.2–5.5 line by line, covering expandDecapsulationKey, pk_M ‖ pk_X public keys, Combiner, EncapsulateDerand and Decapsulate. SHAKE256-96 and X25519 are parameters `X : Spec.XPrims`. SHA3-256 uses ML-KEM's `P.H`.
  - `exec_xPrimsOK` provides `XPrimsOK` for `Spec.Exec.xPrims`. Its three fields for SHAKE256-96 and X25519 with base and general u-coordinates are proved from the extracted implementation. `random_fill` is an opaque in-place fill. Lean gives conclusions for either success flag and arbitrary 32- or 64-byte arrays after the call. Success uses the actual bytes in the deterministic algorithm. Failure returns `Err(Rng)` even if the buffer was partially filled. The eight wrappers wipe their seed buffers on both paths.
  - ML-KEM public API (FIPS 203 §7).
    - `mlkem_keygen_spec` (Algorithm 19) returns `Err(Rng)` on RNG failure. Otherwise it runs KeyGen_internal with d ‖ z from the RNG.
    - `mlkem_encaps_spec` (Algorithm 20) returns `Err(Rng)` on RNG failure. Otherwise it runs Encaps_internal(ek, m). `encaps` draws randomness before the §7.2 check, so RNG failure returns `Rng` even if ek is invalid. The exact correspondence between a failed key check and `InvalidKey` applies when the RNG returns bytes successfully.
    - `mlkem_encaps_internal_spec` and `mlkem_decaps_spec` (Algorithm 21) return `Err(InvalidKey)` exactly when the specification gives `none` (failed input check) and otherwise give `Ok` with the specified bytes.
  - X-Wing.
    - `from_seed_spec` equates dk_M, x, pk_M and pk_X stored by `SecretKey::from_seed` with expandDecapsulationKey(seed).
    - `generate_spec` and `sk_from_bytes_spec` give expansion of the RNG seed or 32-byte input. Other input lengths return `Err(InvalidKey)`.
    - `sk_to_bytes_spec` returns the seed itself.
    - `public_key_spec`, `encode_spec` and `pk_to_bytes_spec` give the public-key encoding pk_M ‖ pk_X.
    - `pk_from_bytes_spec` parses each 1,216-byte input as a public key with that encoding. Other lengths return `Err(InvalidKey)`.
    - `combiner_spec` gives SHA3-256(ss_M ‖ ss_X ‖ ct_X ‖ pk_X ‖ XWingLabel).
    - `encapsulate_derand_spec` and `encapsulate_spec` give EncapsulateDerand, with eseed from the RNG in the latter.
    - `decapsulate_spec` gives Decapsulate(seed, ct) for a secret key expanded from a seed. `SecretKey` has private fields and construction goes through `from_seed`.
    - `sk_drop_spec` gives clearing of the seed, dk_M and the X25519 secret key on `Drop` under the zeroize model.
  - **Additional trusted premises.** `XWingSpec.lean` faithfully transcribes the draft. `TypesExternal.lean` models `std::io::Error` as opaque (streaming code forwards the error value unchanged) and `Zeroizing<T>` as `T`.
- **File format** (`src/format.rs`, specification `QumProofs/StreamSpec.lean`, proofs `QumProofs/Stream.lean`).
  - The specification defines whole-plaintext functions.
    - header = MAGIC ‖ X-Wing ciphertext.
    - key = SHA3-256("QUM-v1 payload key" ‖ ss).
    - aad = SHA3-256(header).
    - Plaintext splits into 64 KiB blocks with only the final block shorter, possibly empty. nonce_i = 0x000000 ‖ u64_be(i) ‖ last_flag.
    - Decryption requires all blocks to authenticate, all nonfinal blocks to be full and the final block to be short.

    AEAD is a parameter `A : Spec.AeadPrims`.
  - `exec_aeadOK : AeadOK RFC8439.aead` supplies the concrete instance for the file-format theorems. For plaintext lengths up to 65536 bytes and ciphertext blocks including tags up to 65552 bytes, Rust Seal and Open compute the corresponding `RFC8439.aead` operations. Seal adds 16 bytes and a successful Open recovers a plaintext 16 bytes shorter than its input. The two length laws and the round-trip premise that Open inverts Seal are stated for all inputs, a broader domain than RFC 8439's. The executable specification satisfies them over the entire domain. The encrypt length premise describes arithmetic capacity (`Usize.max`). Rust additionally requires `Vec` allocations to fit within `isize::MAX`, and allocation may fail.
  - Two properties hold for the specification itself.
    - `nonce_inj` proves that nonce(i, b) = nonce(j, c) implies i ≡ j (mod 2⁶⁴) and b = c. Within counter bounds, distinct chunks in a file use distinct nonces, including a short final chunk numbered `u64::MAX`. The in-memory length premise excludes 2⁶⁴ full chunks. Streaming aborts at `checked_add` after writing the 2⁶⁴th full chunk.
    - `decryptFile_encryptFile` gives decrypt(encrypt(pt)) = pt if AEAD is correct (Open inverts Seal) and X-Wing decapsulation recovers the encapsulated secret. ML-KEM-768 has a very small probability of decapsulation failure (FIPS 203 Table 1), so the theorem concerns functional correctness under those premises. Detection of truncation, reordering and splicing depends on the authentication security of ChaCha20-Poly1305 and nonce uniqueness. These functional theorems alone do not give that security property.
  - Properties for Rust include the following.
    - `encrypt_bytes_derand_spec` proves byte-for-byte agreement with the specification for `encrypt_bytes_derand` on plaintext satisfying 1140 + L + ⌊L/4096⌋ ≤ Usize.max, where L is the byte length.
    - `encrypt_bytes_spec` proves RNG failure, including partial fill, gives `Err(Rng)`. Success matches calling `encrypt_bytes_derand` with the 64 bytes obtained. The preceding theorem then relates the result to the file specification.
    - `decrypt_bytes_spec` gives the specified plaintext or error from `decrypt_bytes` for a seed-expanded secret key and arbitrary input slice. A short header or invalid magic gives `Format`, X-Wing rejection gives `InvalidKey` and a block shorter than a tag or AEAD.Open failure gives `Decryption`.
    - `decrypt_encrypt_bytes` proves the Rust round trip.
    - `payload_key_spec`, `nonce_spec`, `make_header_spec`, `seal_chunk_spec` and `open_chunk_spec` prove the individual components.
  - **Allocation and wiping.** Encryption reserves the complete ciphertext length for the header, plaintext and 16-byte tag per chunk, including an empty final chunk. In-memory decryption reserves the post-header ciphertext length for plaintext. For both successful opening branches, `dec_loop_spec` proves that the length after append stays within that reservation. The accumulated plaintext length is at most the consumed ciphertext length, and each opened block is smaller by a tag. Aeneas models `Vec::with_capacity` as an empty vector and cannot observe addresses or capacity. Rust unit tests compare pointer and capacity with the original allocation after every append, including empty final chunks, multiple chunks and a later tag failure. On tag error or truncation, `wipe_vec` calls `Vec<u8>::zeroize` from locked zeroize 1.9.2. It clears spare capacity and initialized bytes and sets length to zero. The caller wipes successfully returned plaintext.
  - **Streaming I/O** (`src/stream_core.rs` and `QumProofs/{StreamIO,StreamChunks,StreamFile,FiniteStream}.lean`).
    - `read_full_spec` covers arbitrary short reads. Every positive return takes bytes from the start of remaining input, `Interrupted` retries and zero means EOF. On success it returns exactly the smaller of the requested and remaining lengths. Read errors propagate unchanged. Termination assumes finite input, returning I/O calls and a reader's natural-number measure that decreases on positive reads and interrupted retries.
    - `encrypt_derand_spec` and `encrypt_spec` prove that on I/O success, the written bytes equal `Spec.encryptFile` byte for byte and a successful flush follows the final chunk. Public-key check failure gives `InvalidKey`. In the randomized API, RNG failure returns `Rng` before any reads or writes.
    - `decrypt_spec` matches the status and plaintext of `Spec.decryptFile` on successful I/O. `decryptionTranscript` also gives the exact bytes written on format errors. Header or decapsulation failure leaves the output empty. Otherwise each AEAD.Open uses the corresponding counter and last flag and the output concatenates exactly the plaintexts from successful opens before the first failed block. A block shorter than the tag fails immediately. Error paths do not flush.
    - `DeviceModel` specifies the effects of individual read, write_all and flush calls. Starting with the pre-call writer contents, `Delivered` records bytes accepted by the writer and the number of successful flushes. On a read, write or flush error, the overall operation returns `Error::Io(e)` containing the same error value, and the bytes written form a prefix of the corresponding output. A failed write_all may already have written some of the current block. The final flush may fail after all bytes are written. The model measures bytes accepted by the writer. Persistence depends on the concrete writer.
    - `FiniteStream.encrypt_finite` and `FiniteStream.decrypt_finite` instantiate the general theorems with concrete fault-free readers and writers for arbitrary finite byte lists and finite read plans. Positive plan entries cap the next read's length and zero inserts an interruption. After the plan, reading continues to EOF. Only a single chunk buffer needs to fit in memory.
    - **Length premises** (`WithinCounter`) require ⌊plaintext length / 65536⌋ < 2⁶⁴ for encryption and ⌊max(0, file length − 1124) / 65552⌋ < 2⁶⁴ for decryption. A short final chunk can use `u64::MAX`. When the premise fails, the `checked_add` guard aborts after writing the 2⁶⁴th full chunk. The specification uses a natural-number counter. For exactly 2⁸⁰ plaintext bytes the specification still has an empty final chunk's tag. A ciphertext payload of 2⁶⁴ authenticated full chunks has no final chunk at EOF and the specification gives `decryption`. A boundary experiment sets the starting counter to `u64::MAX` in a temporary copy. A final chunk of 65535 bytes succeeds and a full chunk of 65536 bytes triggers the guard after writing.
    - **Trust boundary.** `src/stream.rs` passes the caller's reader and writer to the extracted driver. The adapter calls `Read::read` once and recognizes `ErrorKind::Interrupted`. A reported count above the supplied slice length becomes an `InvalidData` I/O error. The adapter forwards writes and flushes to `Write::write_all` and `Write::flush`. It is a premise that adapters, the standard library and devices comply with these contracts. Retry, chunking, authentication, counting and error handling are extracted. Rust tests with actual `Read` and `Write` adapters also cover interruptions, short reads, oversized counts in encryption and decryption, partial writes, flush errors and bytes remaining after authentication failure.
  - The file-format proofs assume `Rfc8439.lean` faithfully transcribes RFC 8439 and `StreamSpec.lean` faithfully describes QUM's chunking and file format.
- `ntt_inv_ntt_spec` (`QumProofs/RoundTrip.lean`) is the **end-to-end round trip**. For any valid f, Rust's `ntt` followed by `ntt_inv` succeeds and returns **the original array f**, with equality of each U16.

**Mathematical property** (`QumProofs/Inverse.lean`, specification only). `Spec.nttInv_ntt` proves NTT⁻¹(NTT(f)) = f for any f in R_q, so FIPS 203 Algorithm 10 inverts Algorithm 9. The algebraic proof checks in about six seconds.

1. Each NTT layer has a pointwise closed form. For block b the first half is f[n] + ζ_b·f[n+L] and the second half is f[n−L] − ζ_b·f[n]. Each NTT⁻¹ layer has an analogous form.
2. At the same L, the inverse layer after the forward layer gives 2f provided the twiddle factors used on the same block multiply to −1. Kernel computation checks the 127 equalities over seven layers (`zeta_pairs`).
3. Removing layers from the inside out gives 2⁷·f = 128·f. Final multiplication by 3303 = 128⁻¹ (`inv128`) recovers f.

**The NTT turns multiplication in R_q into pointwise multiplication** (`QumProofs/PolyMul.lean`, specification only). `Spec.ntt_polyMul` proves NTT(f·g) = MultiplyNTTs(NTT(f), NTT(g)) for arbitrary f, g ∈ R_q. The product f·g is (f(X)·g(X)) mod (X²⁵⁶+1) in Mathlib polynomials (`Spec.polyMul`), using the mathematical definition of R_q in FIPS 203. The proof has three steps.

1. Closed form (`ntt_closed`). Coefficients 2c and 2c+1 of NTT(f) are the two coefficients of f mod (X² − γ_c). Induction on seven layers uses invariant `LevelInv`. Each layer factors X^{2L} − w into (X^L − z)(X^L + z) with z² = w. Kernel computation verifies all z² = w relations and the final w = γ_c (`split_facts`).
2. Multiplicative homomorphism (`ev_polyMul`). Mathlib's `QuadraticAlgebra Zq γ 0` represents Z_q[X]/(X² − γ) with elements x + yω and ω² = γ. Since γ_c¹²⁸ = −1, ω²⁵⁶ + 1 = 0, so f ↦ f mod (X² − γ_c) preserves multiplication on R_q.
3. Multiplication (a₀ + a₁ω)(b₀ + b₁ω) in that algebra is BaseCaseMultiply (`multiplyNTTs_closed`).

**End-to-end multiplication in R_q in Rust** (`QumProofs/RustPolyMul.lean`). `rust_poly_mul_spec` proves that for valid arrays f and g, Rust's `ntt_inv(multiply_ntts(ntt f, ntt g))` succeeds, gives a valid output and equals f·g over Z_q. ML-KEM uses this path for polynomial multiplication.

An independent linearity and 256-basis-vector proof experiment requires roughly one minute per vector and peaks at 12.5 GB of kernel computation. The algebraic proof avoids this cost.

`Spec.ntt`, `Spec.nttInv` and `Spec.multiplyNTTs` (`QumProofs/Spec.lean`) depend only on Mathlib and transcribe Algorithms 9, 10 and 11/12 line by line. They work over `ZMod 3329`, use ζ = 17 and implement BitRev7 from §2.3.

| Level | Theorem | Content |
|---|---|---|
| Arithmetic | `div_q_spec`, `modq_spec` | Division-free reduction gives ⌊a/q⌋ and a mod q (a < 2²⁶). `omega` decides the core equalities. |
| Butterflies | `ct_butterfly_spec`, `gs_butterfly_spec` | Over ZMod q the outputs satisfy x = a + ζb, y = a − ζb and x = a + b, y = ζ(b − a), respectively, and are below q. |
| Constant table | `zetas_spec` | All 128 ZETAS equal ζ^BitRev7(i) by Lean kernel computation using `decide +kernel`, without `native_decide`. |
| Inner loop | `ntt_inner_spec` | One block loop equals Algorithm 9 lines 7–11. |
| Middle loop | `ntt_middle_spec` | The loop for one len equals lines 4–12. |
| Outer loop | `ntt_outer_spec` | The seven-layer loop equals lines 3–13. |
| Three NTT⁻¹ loops | `ntt_inv_inner_spec`, `ntt_inv_middle_spec`, `ntt_inv_outer_spec` | They equal Algorithm 10 lines 7–11, 4–12 and 3–13, respectively. |
| NTT⁻¹ scaling | `ntt_inv_scale_spec` | The final loop multiplies every coefficient by 3303 (line 14). |
| Base case multiplication | `base_case_spec` | This agrees with Algorithm 12, c0 = a0b0 + a1b1γ and c1 = a0b1 + a1b0, and outputs below q. |
| γ constant table | `gammas_spec` | All 128 GAMMAS equal ζ^(2·BitRev7(i)+1) by kernel computation. |
| NTT-domain multiplication | `multiply_ntts_loop_spec` | The loop equals Algorithm 11. Rust's initial zero array corresponds to `replicate 256 0`. |
| Injectivity | `toPoly_inj` | `toPoly` is injective on valid arrays, so equality in Z_q implies equality of the Rust arrays. |

The **trusted base** includes the Lean kernel, Mathlib, correctness of Charon/Aeneas translation and the specification transcriptions for standards and file formats. `Fips202.lean` corresponds to FIPS 202, `Spec.lean` and `KemSpec.lean` to FIPS 203, `Fips204.lean` to FIPS 204, `Fips205.lean` to the SHAKE sets of FIPS 205 and `XWingSpec.lean` to X-Wing draft-11 and `FrodoSpec.lean` to FrodoKEM draft-03. `Rfc8439.lean`, `X25519.lean`, `Rfc7693.lean` and `Rfc9106.lean` correspond to their four RFCs. `StreamSpec.lean` describes the v2 format. V3 trusted transcriptions include `KeySpec.lean`, `EnvelopeSpec.lean`, `RecordSpec.lean` and `PolicySpec.lean`. These transcriptions require manual review. The x86-64 instantiation trusts CPU and OS feature detection, caching and the `target_feature` wrappers to call the same closure once on the selected instruction set. `FunsExternal.lean` defines this contract as `inst.call_once body ()`. Concrete instances also depend on finite SampleNTT witnesses, the streaming I/O adapter and device contracts and the handwritten models in `FunsExternal.lean` and `TypesExternal.lean` for wiping, `declassify`, `Zeroizing` and the identity semantics of `ct_barrier`. Proofs for RNG wrappers assume the opaque call returns `ok (success, bytes)`. OS RNG randomness is a security premise. Physical erasure depends on deployed dependency features and the `zeroize` implementation. Lean describes buffer values after wiping. Extracted Rust proofs cover ML-KEM-768, ML-KEM-1024, ML-DSA-44/65/87, all six SLH-DSA SHAKE sets, X-Wing, deterministic FrodoKEM-1344-SHAKE, SHA-3/SHAKE, ChaCha20-Poly1305, X25519, unkeyed BLAKE2b and the Argon2id data path. `Axioms.lean` and `verify.sh` check 369 main theorems by name. Only `propext`, `Classical.choice` and `Quot.sound` are permitted.

Lean extraction stops at the core library. The C API has separate Miri, Kani and Memcheck checks. [Caller premises and model boundaries](#c-binding-pointers-and-callbacks)

For JavaScript, the Rust code and wasm-bindgen glue in the separate bindings repository are part of the trusted base outside formal verification. Randomness depends on host Web Crypto. Copying, exception mapping and secret-key disposal depend on the bindings and runtime. Node.js tests cover both JS byte array types, key lengths and encodings, truncated file headers and authentication tags, and bidirectional interoperation with the native CLI. For representable inputs the core checks lengths before indexing keys, headers or chunks. wasm32 plaintext lengths in memory cannot overflow the streaming counter. The wasm-bindgen loader first requests Wasm memory based on the JS input length. The release build enables debug assertions in wasm-bindgen itself so invalid allocation layouts raise JS exceptions. A test uses a sparse array of length 2³¹ and reuses the key after the exception. Recovery from whole-host or later cryptographic computation memory exhaustion is outside scope. [Binding implementation](https://github.com/vaderyang/qum-bindings/blob/v0.9.0/wasm/src/lib.rs) · [Integration tests](https://github.com/vaderyang/qum-bindings/blob/v0.9.0/wasm/tests/binding.test.cjs)

**Mutation tests.** Swapping the butterfly outputs, changing the `ntt` starting twiddle index from 1 to 0, changing the `ntt_inv` scaling constant from 3303 to 3302, and replacing GAMMAS with ZETAS in `multiply_ntts` each fail the proofs after re-extraction. Both tables contain valid values, so range properties alone still hold. Changing the inverse NTT specification's starting twiddle index from 127 to 126 breaks `nttInv_ntt`. Removing γ from c0 in BaseCaseMultiply breaks `ntt_polyMul`. Reversing `poly_sub` to compute b − a breaks `poly_sub_spec`. Changing the `compress` rounding offset to Q/2 + 1, omitting reduction modulo q in `byte_decode` for d = 12, changing the `rej_sample` acceptance condition to d ≤ q or swapping x and y in `cbd` also fails the proofs. All eight composition mutations fail after re-extraction.

- Change ê's nonce from 3+i to 4+i.
- Generate Â[i][j] with SampleNTT(ρ‖i‖j).
- Use Â in encryption in place of Âᵀ.
- Swap the `ct_select` key and reject inputs.
- Omit rejection in `check_ek`.
- Store H(dk_PKE) in dk in place of H(ek).
- Use z in place of h in the decapsulation input to G.
- Compress v with d_u in place of d_v.

All nine public API and X-Wing mutations fail.

- Swap ss_X and ct_X in Combiner.
- Change one label byte.
- Swap the two halves of eseed.
- Write ciphertext as ct_X ‖ ct_M.
- Pass the X25519 secret key as pk_X to Combiner in decapsulation.
- Swap d and z in key expansion.
- Offset public-key parsing by 32 bytes.
- Return the wrong error from `decaps` when a check fails.
- Reuse the same random bytes as d and z in `keygen`.

All nine file-format mutations fail.

- Invert the last flag.
- Make the nonce little-endian.
- Change a byte of the key label.
- Omit magic from the encryption aad.
- Mark full chunks as last.
- Remove the tag-length check from decryption.
- Use a counter stride of two.
- Remove the magic check.
- Use the wrong aad in decryption.

Three additional streaming driver mutations each change one Rust behavior, re-extract and compile the generated Lean files, and check the corresponding loop proofs. All three are rejected.

- Overwrite the accumulated length with `used = n` after a short read. The filled-prefix invariant in `read_loop_spec` fails.
- Pass `false` to `transform` for every chunk. `chunks_loop_spec` cannot match the specified final chunk nonce.
- Return success on a flush error. `chunks_loop_spec` cannot prove that the original I/O error is returned.

The mutation checks use isolated source copies. The unmodified model passes the full verification suite.

**Independent proof review.** The 2026-11-28 record covers the three NTT main theorems. It finds no critical or high-severity issues in those theorems. It includes a full Lean and axiom check, a specification comparison against FIPS 203 Algorithms 9–12 and Appendix A, and a check that Aeneas's `⦃⦄` excludes failure and nontermination. The `toPoly` bijection relates valid arrays to length-256 Z_q lists. On proved inputs, release arithmetic agrees with the model because the bounds exclude overflow and the disabled `debug_assert!` conditions are true.

The 2026-11-29 record covers K-PKE and ML-KEM composition, the public API, X-Wing and the v2 format. It checks standard axioms for 51 theorems, agreement of the extraction with source, and the `SKOf` invariant for public `SecretKey` construction. It checks matrix transposition, PRF nonces, dk offsets 0/1152/2336/2368, hash inputs, implicit rejection, the X-Wing seed split and Combiner label, and the file-format fields.

The release code wipes `jin = z ‖ c` and the candidate decapsulation key, plus dk_PKE and z on the early hash-check error. The v2 streaming writer wipes the payload key on a header write error. The `wipe_vec` model sets the vector length to zero, and callers discard the return value. `checked_add` guards the 2⁶⁴-chunk counter limit. `verify.sh` rejects an unavailable Lean toolchain unless `QUM_SKIP_LEAN=1` explicitly allows a local skip. Its whitelist compares literal axiom names, deduplicates theorem names and rejects malformed lists. The parameterized `PrimsOK` contracts are premises, with the concrete instances subject to the boundaries above.

**Reproduction.** Run `cd proofs/lean && ./extract.sh && lake build`. `verify.sh` includes these steps. Extraction links the chosen Aeneas backend at `.lake/aeneas` so Lake can share its Mathlib packages. Re-run extraction when changing `AENEAS`. Source-location comments in generated files preserve crate versions and line numbers and omit Cargo mirror directory names.

**Open proofs.**

- The `src/stream.rs` adapter, standard library, OS and concrete reader and writer behavior remain outside proof scope, as detailed under streaming I/O. cargo-fuzz differentially tests real std I/O adapters. It varies inputs and read lengths and simulates retry after `Interrupted`. It checks identical ciphertext on encryption, identical plaintext on successful decryption, identical error types on rejection, and a valid plaintext prefix for bytes already written before failure, against the proved in-memory implementation. [Commands, corpus and coverage](FUZZING.md)
- See the boundaries above for SampleNTT termination, OS RNG entropy, physical erasure, constant-time selection and I/O premises.

### Keccak mutation tests

Each of the four mutations changes one Rust operation in an isolated source copy, re-extracts the model and compiles the relevant proof. The unmutated source passes the same build. The first empty-message SHA3-256 bytes for the four mutations are EA, 38, AD and B3, respectively. RustCrypto gives A7.

| Rust mutation | Lean check result |
|---|---|
| Rotate source lane 6 by 45 instead of 44 | `rho_pi_spec` exhausts its deterministic heartbeat budget on the mutated symbolic equality and fails to build. |
| Change the second round constant from 0x8082 to 0x8083 | The `rc_spec` constant-table equality fails. |
| Change 0x80 in the final byte to 0x40 | `absorb_spec` cannot prove the final padding bit. |
| Change the H rate from 136 to 168 | `h_spec` cannot establish equality with SHA3-256. |

### In-tree hash performance

The hash comparison uses an AMD EPYC 9654, Rust 1.96.0 release and logical CPU 18. KEM inputs are fixed across builds. The baseline uses RustCrypto with the same benchmark. Each measurement is the median of nine batches of 500 KEM operations or 2,000 hashes. The two programs alternate for three rounds and the results are medians across those rounds. Individual rounds vary on the shared host.

| Input → output (bytes) | RustCrypto, ns/call | QUM, ns/call |
|---|---:|---:|
| SHA3-256, 32 → 32 | 365 | 460 |
| SHA3-256, 1184 → 32 | 3553 | 3956 |
| SHAKE128, 34 → 504 | 1105 | 1324 |

| Operation | RustCrypto baseline, µs/call | In-tree hash, µs/call |
|---|---:|---:|
| ML-KEM KeyGen | 45.04 | 48.40 |
| ML-KEM Encaps | 53.86 | 57.24 |
| ML-KEM Decaps | 71.77 | 74.80 |
| X-Wing key expansion from seed | 67.77 | 65.84 |
| X-Wing Encaps | 125.25 | 131.65 |
| X-Wing Decaps | 125.30 | 130.80 |

In the comparison, standalone hashes take about 11–26% longer, the three ML-KEM operations 4–7% longer, and X-Wing encapsulation and decapsulation about 4–5% longer.

### Keccak wiping cost

The comparison uses in-tree Keccak without and with wiping. Both use the same CPU, compiler, batch sizes and fixed inputs described above. The baseline and wiping builds alternate in that order for three rounds on logical CPU 18. Each column gives the median across three rounds. Measure the wiping configuration with `taskset -c 18 cargo test --locked --release --lib --test hash_bench -- --ignored --nocapture`.

| Hash and input → output (bytes) | Without wiping (ns/call) | With wiping (ns/call) | Time change |
|---|---:|---:|---:|
| SHA3-256, 32 → 32 | 460 | 463 | +0.7% |
| SHA3-256, 1184 → 32 | 3949 | 4047 | +2.5% |
| SHAKE128, 34 → 504 | 1318 | 1322 | +0.3% |

| Operation | Without wiping (µs/call) | With wiping (µs/call) | Time change |
|---|---:|---:|---:|
| ML-KEM KeyGen | 48.066 | 48.436 | +0.8% |
| ML-KEM Encaps | 56.919 | 57.308 | +0.7% |
| ML-KEM Decaps | 74.641 | 74.962 | +0.4% |
| X-Wing key expansion from seed | 65.941 | 65.833 | −0.2% |
| X-Wing Encaps | 129.813 | 128.764 | −0.8% |
| X-Wing Decaps | 129.559 | 129.377 | −0.1% |

Shared-host variation between rounds exceeds some changes in medians. For example, ML-KEM KeyGen with wiping measures 48.350, 53.542 and 48.436 µs in its three rounds.

### RFC 8439 file streaming throughput

The same AMD EPYC 9654 logical CPU 18 and default rustc 1.96.0 release configuration run the same benchmark against RustCrypto 0.11.0 and the in-tree implementation for three alternating rounds each. Each round calls the public `stream::encrypt` and `stream::decrypt` nine times each on 16 MiB in memory, including per-file KEM and chunk handling, with reused output vectors. The table gives the median of three per-round medians.

| Payload AEAD | Encrypt (MiB/s) | Decrypt (MiB/s) |
|---|---:|---:|
| RustCrypto 0.11.0 | 1038.7 | 905.1 |
| In-tree scalar implementation | 254.7 | 246.6 |

The batched implementation comparison uses the scalar implementation as its baseline. With the same CPU 18, Rust toolchain and default release profile, the two programs alternate for seven rounds each, still using a median of nine calls per round. The table gives the seven-round medians and ranges of per-round medians. Measurements vary on the shared host.

| Payload AEAD | Encrypt (MiB/s) | Decrypt (MiB/s) |
|---|---:|---:|
| Scalar baseline | 254.1 (231.2–255.2) | 244.6 (222.4–245.2) |
| 16 parallel counters, word-sized multipliers and carries | 692.9 (672.3–697.2) | 631.2 (551.3–634.6) |
| Throughput ratio | 2.73× | 2.58× |

Callgrind counts for scalar CLI encryption of a 1 MiB file attribute 56%, 29% and 10% of executed instructions to the ChaCha20 block function, Poly1305 message loop and outer XOR loop, respectively. For the same input the scalar and optimized full CLI encrypt paths execute about 49.63 million and 23.75 million instructions. A single stream run directly loading full Poly1305 words gives 302.4/290.9 MiB/s (encrypt/decrypt). Four interleaved ChaCha states give 375.8/355.6 MiB/s and 16 counters laid out by word give 546.6/521.7 MiB/s. The final configuration also adds back and XORs output by word, reserves tag capacity in advance and implements all nine Poly1305 limb products as 64×64-bit widening multiplies. Storing the sum of the low limb and folded carry, proved below 2⁵⁴, in a `u64` raises three-round median throughput from 657.2/600.2 to 688.9/628.6 MiB/s.

`objdump -Cd` on the default x86-64 release benchmark shows `paddd`, `pxor`, `pslld` and `psrld` for the 16-way double rounds, with state exchanged between XMM registers and the stack. Poly1305 limb multiplication uses `mul` and the final reduction uses masks. On valid ciphertext, Open verifies the tag before generating the payload keystream once. The chunk uses a single output vector. Tails shorter than 1,024 bytes use the scalar path.

Reproduce with `taskset -c 18 cargo test --locked --release --test stream_bench -- --ignored --nocapture`. The comparison uses the same benchmark for both builds. [Benchmark](tests/stream_bench.rs)

### x86-64 runtime dispatch

The benchmark uses AMD EPYC 9654 logical CPU 18, rustc 1.96.0 and the default release profile. Each round encrypts and decrypts 16 MiB nine times each, taking separate medians that include KEM, I/O loops and chunk authentication. Four configurations rotate their starting order across eight rounds. The table gives eight-round medians and ranges. The three instruction-set variants use one binary and the baseline uses the same benchmark with an undispatched implementation. [Benchmark source](tests/stream_bench.rs)

| Configuration | Encrypt MiB/s (range) | Decrypt MiB/s (range) |
|---|---:|---:|
| Generic (SSE2) | 663.8 (571.8–673.0) | 609.8 (474.7–613.5) |
| AVX2 | 916.5 (782.5–923.4) | 809.8 (682.1–819.1) |
| AVX-512F+VL | 1037.7 (895.0–1047.3) | 914.6 (806.2–920.2) |
| Undispatched baseline | 665.0 (571.8–701.0) | 595.7 (517.9–637.1) |

The current x86-64 default selects AVX2 on capable hosts and generic code otherwise. AVX-512 selection is test-only while BINSEC support and the invalid-tag timing signal remain open. A separate measurement reads CPU 18's `scaling_cur_freq` from another core every 20 ms during six rounds per variant. All three medians are 3.70 GHz. These are Linux driver samples. Frequency and throughput on other processors require separate measurement.

`objdump -dC -M intel target/release/qum` examines the ordinary release CLI. The 16-way ChaCha20 double rounds use XMM `paddd` for generic, YMM `vpaddd` and `vpshufb` for AVX2 and ZMM `vpaddd` and `vprold` for AVX-512. Poly1305 uses a direct scalar call with `mul` for widening limb products. The specialized NTT-domain multiplications use YMM and ZMM `vpmuludq`, respectively.

The commands below force each path on x86-64 hosts with the required features. Only library unit tests, ctgrind builds and builds with explicit `qum_simd_test` read `QUM_SIMD`. Forced selection still checks the features. In a normal build `OnceLock` caches automatic detection. Wasm and AArch64 call the closure directly.

```sh
for backend in generic avx2 avx512; do
    QUM_SIMD="$backend" RUSTFLAGS="--cfg qum_simd_test" taskset -c 18 \
        cargo test --locked --release --test stream_bench -- --ignored --nocapture
done
```

A separate experiment on the same host wraps Keccak-f[1600], forward and inverse NTT, and NTT-domain multiplication in specialized dispatch wrappers. The table is in nanoseconds per operation over five alternating rounds, each taking the median of nine batches of 2,000 calls. Hash inputs pass through `black_box`, forward and inverse transforms run in fixed-size buffers, and the product passes to `black_box`.

| Operation | Generic | AVX2 | AVX-512 |
|---|---:|---:|---:|
| SHA3-256, 32 bytes | 440.9 | 431.1 | 760.6 |
| SHA3-256, 1184 bytes | 3817.4 | 3741.7 | 6724.7 |
| Forward NTT | 2581.9 | 2315.8 | 2522.9 |
| Inverse NTT | 2855.3 | 2275.9 | 2443.7 |
| NTT-domain multiplication | 393.2 | 123.7 | 115.2 |

Both K-PKE products share `multiply_ntts_dispatched`. It uses the same dispatch contract as ChaCha20 batching and Lean proves it equals `multiply_ntts` by `rfl`. Keccak gains about 2% on AVX2 and takes longer on AVX-512. AVX2 is the fastest option for both forward and inverse NTT, with smaller gains than domain multiplication and extra wrapper handling for mutable borrows. Keccak and the forward and inverse NTTs use direct calls. Running `--test hash_bench` with forced dispatch as above for six alternating rounds gives ML-KEM KeyGen/Encaps/Decaps medians of 52.55/61.35/78.06 µs for generic, 45.76/54.03/70.96 µs for AVX2 and 45.65/53.76/70.94 µs for AVX-512.

The x86-64 unit tests initialize the real dispatcher once per available backend in a fresh process. Each runs RustCrypto differential tests, RFC 8439 §2.8.2 and Appendix A.5 AEAD vectors, and compares NTT-domain products with generic. The AArch64 compile check covers the library and CLI using nightly sources with `cargo +nightly-2026-11-25 check --locked -Zbuild-std --target aarch64-unknown-linux-gnu --lib --bins`.

### ML-KEM implicit-rejection decapsulation performance

The benchmark uses AMD EPYC 9654 logical CPU 18 and the original selection implementation as the baseline. Both builds compile the same benchmark with Rust 1.96.0 release and `--cfg qum_simd_test`. For each backend they alternate starting order over five rounds. Each round takes the median of nine batches of 500 decapsulations of the same valid ciphertext. The table gives five-round medians and ranges in µs per call.

| Decapsulation | Backend | Baseline (range) | In-tree selection (range) |
|---|---|---:|---:|
| ML-KEM | Generic | 74.705 (74.681–78.781) | 73.077 (73.020–81.378) |
| ML-KEM | AVX2 | 70.770 (70.693–75.968) | 70.214 (69.056–75.545) |
| ML-KEM | AVX-512 | 70.812 (70.681–79.548) | 69.001 (68.971–74.006) |
| X-Wing | Generic | 130.007 (129.782–144.033) | 131.491 (128.260–135.960) |
| X-Wing | AVX2 | 126.046 (125.777–131.203) | 128.407 (124.034–142.743) |
| X-Wing | AVX-512 | 125.886 (125.793–129.010) | 136.107 (124.315–137.521) |

These are full API timings on a shared host. The ranges for the two builds overlap for every backend. To repeat, run the command for each build and alternate the resulting benchmark programs. [Benchmark source](tests/hash_bench.rs)

```sh
QUM_SIMD=generic RUSTFLAGS="--cfg qum_simd_test" taskset -c 18 \
    cargo test --locked --release --test hash_bench -- --ignored --nocapture
```

Set `QUM_SIMD` to `avx2` or `avx512` to measure the corresponding path on a host that supports it.

### X-Wing performance with in-tree X25519

Both builds run `tests/hash_bench.rs` with Rust 1.96.0 release on AMD EPYC 9654 logical CPU 18, using the Dalek implementation as the comparator. Each measurement uses fixed inputs and a median of nine batches of 500 calls. The binaries alternate for three rounds and the table gives the medians across three rounds, in µs per call.

| X-Wing operation | Dalek | In-tree X25519 | Time change |
|---|---:|---:|---:|
| Key expansion from seed | 65.496 | 103.282 | +57.7% |
| Deterministic encapsulation | 128.663 | 166.785 | +29.6% |
| Decapsulation | 129.283 | 129.859 | +0.4% |

Dalek specializes base-point multiplication. QUM uses a 255-step Montgomery ladder for both the base point and arbitrary u-coordinates. Key expansion and encapsulation each include one base-point multiplication and decapsulation uses only general point multiplication. Individual rounds vary on the shared host. The three Dalek decapsulation measurements are 129.079, 144.939 and 129.283 µs. Measure the in-tree implementation with `taskset -c 18 cargo test --locked --release --test hash_bench -- --ignored --nocapture`.

### AEAD keys and key files

File AEAD borrows the payload key. Batched ChaCha20 overwrites the same 16×16-word state between batches, then wipes the entire matrix and the initial 16-word state after the batched prefix. The scalar path wipes both state arrays and the used keystream. The counter-zero block is wiped after tag generation. Poly1305 wipes its 16-byte tail-padding buffer, clamped multiplier and accumulator. Low-level wiping calls `zeroize`. X25519 uses `wipe32` and `wipe_lanes` to clear scalar copies, coordinates and field arithmetic scratch arrays. Register and compiler-generated temporary copies can remain.

The main crate depends directly on `zeroize` with default features disabled. The `alloc` profile enables zeroize's allocation support. `cargo tree --locked -e normal,build` shows no `zeroize_derive` or `syn` in the main crate's production dependency tree. In the standalone `compare/` program `fips203` enables `zeroize_derive`.

The CLI generates keys first, opens the secret and public files with exclusive creation, writes and calls `sync_all` on both. On creation, write or synchronization errors it cleans up only paths it created. Integration tests cover a pre-existing public-key path and a Linux size limit that makes the public key write fail after a partial write. `strace` on the Linux release CLI shows two successful `fsync` calls, one for each key file. Injecting `EIO` into `getrandom`, the first `fsync` or the second `fsync` makes the CLI exit with an error and leaves neither key file. The two files are created and synchronized separately. Process termination or a system crash can leave an incomplete key pair.

### In-memory encryption and I/O boundary checks

V2 files from in-memory encryption decrypt through both in-memory and streaming interfaces, including empty input, full chunks and cross-chunk messages. The C and Wasm v2 whole-file encryption entry points call `stream::encrypt_bytes`. Binding checks cover the C header and link modes, host RNG failure in JavaScript and bidirectional interoperation with the native CLI. [QUM bindings](https://github.com/vaderyang/qum-bindings)

## 3. Constant time (`ctcheck/`, Valgrind ctgrind method)

In a `qum_ctgrind` build the checker registers a safe Rust callback in the library's `OnceLock` before running checks. On the main thread, the callback invokes a C shim to mark public bytes and check release widths and counts. Release before registration or duplicate registration panics. In ordinary builds, `declassify` inlines to a no-op and Lean's external model returns `ok ()`. `verify.sh` checks that `unsafe` in `src/` only occurs in `src/simd.rs`. [Library registration](src/lib.rs) · [Check driver](ctcheck/src/main.rs) · [Release boundaries](ctcheck/POLICY.md)

Memcheck runs with secret bytes marked uninitialized and reports branches and memory addresses that depend on marked secrets. It checks the full executed program, including in-tree Keccak, ChaCha20, Poly1305 and X25519. The paths include the following.

- ML-KEM-768 and ML-KEM-1024 key generation, encapsulation and decapsulation for valid ciphertext and implicit rejection of tampered ciphertext.
- FrodoKEM-1344-SHAKE key generation, encapsulation and decapsulation for a valid ciphertext and one edit in each of `c1`, `c2` and salt. The hook counts both key-generation releases and the encapsulated ciphertext, and all decapsulations keep the comparison and key secret. [FrodoKEM release boundaries](ctcheck/POLICY.md)
- X-Wing key expansion, encapsulation and decapsulation.
- Stream encryption and decryption for valid files and files with a tampered final tag.
- BLAKE2b hashing with marked 0-, 3-, 128- and 257-byte messages and zero expected releases. Argon2id chooses memory addresses from secret state starting in the second half of the first pass. [Release boundaries](ctcheck/POLICY.md)
- Internal ML-DSA-44, ML-DSA-65 and ML-DSA-87 signing with the secret key, message and randomness marked. The check verifies the combined verdict each iteration and the count of released hint rows on acceptance. [Signing timing boundaries](#ml-dsa) · [Release boundaries](ctcheck/POLICY.md)
- SLH-DSA-SHAKE-128s, 128f, 192f and 256f key generation and signing. The check verifies the address, length and count of R releases in the signature buffer. [Signing timing boundaries](#slh-dsa) · [Release boundaries](ctcheck/POLICY.md)
- V3 recipient scanning and QSK unlocking, including compatible KEM decapsulation, duplicate matches and seed expansion after the full-tag verdict. [Release boundaries](ctcheck/POLICY.md#v3-recipient-lookup-and-key-unlock)

With no project suppressions loaded, Memcheck reports no branches or memory accesses depending on marked secrets on these executed paths.

- The deterministic API derives the payload key and encrypts with marked eseed and plaintext. The public streaming APIs also exercise valid files and files with a tampered final tag.
- The library marks public-key fields `rho` and `ek` public. `valid_tag` reduces the XOR differences of all 16 tag bytes and marks only the final 0/1 byte public before deciding whether to decrypt. The Memcheck build reloads that byte from its public address to avoid stale shadow marking on a register copy. In rustc 1.96.0 x86-64, Thumb, RV32 and Wasm release artifacts, `aead_open` accumulates all 16 differences and tests zero after `ct_barrier`. The comparison has no difference-dependent branch. The verdict branch reads the full comparison result. [Tag comparison](src/chacha.rs) · [Check driver](ctcheck/src/main.rs)

`ctcheck/run.sh` runs automatic dispatch and forced generic dispatch. The Linux release record uses Valgrind 3.18.1 and automatic AVX2. The separate experimental AVX-512 measurement uses Valgrind commit `7990c1dae` with patch attachment 198823. Its AVX-512 results apply to that patch and measurement binary. Standard Memcheck covers automatic AVX2 and forced generic. The patch experiment also reports the expected leak and exits 97 when a marked 512-bit input passes through ZMM `vpaddd` and `vprold` into a lookup index. [Valgrind patch and limitations](https://bugs.kde.org/show_bug.cgi?id=383010#c131)

`run.sh` first executes a deliberately secret-dependent branch and fails unless it detects this control. The control checks the marking and instrumentation against compiler constant folding and register copies bypassing marks placed through shared references.

The dynamic check applies only to executed paths. It monitors branches and memory addresses and excludes hardware variable-latency instructions. Secret modular reduction in `src/ntt.rs` uses multiplication and shifts. Disassembly checks apply to specific release and debug builds and run separately from `verify.sh`.

### Release constant-time checks

`ctcheck/binsec/run.py` builds the normally dispatched QUM 0.10.1 release CLI and standalone ML-KEM-1024, ML-DSA and FrodoKEM probes in separate target directories. It uses Linux x86-64, rustc 1.96.0 (`ac68faa20`, LLVM 22.1.2), opt-level 3, global target features fxsr/sse/sse2 and no extra rustflags. Symbolic checks use BINSEC 0.11.3, unisim_archisec 0.0.14 and Z3 4.15.4. The ELF record includes the exact build commands, the four ELF SHA-256 values, all region entry and end conditions and the known AVX-512 decoder stop. Two clean builds reproduce the ELF hashes, and both runs pass `compare.py`. [Baseline](ctcheck/binsec/baseline.json) · [Results and commands](ctcheck/binsec/README.md)

On fixed public layouts, each of 39 regions completes one path with zero pending, aborted or assertion-failing paths. Regions include the entire Keccak-f permutation, AVX2 NTT-domain multiplication, forward ML-KEM NTT, five full-polynomial compression widths, full `ct_select` for both parameter sets, the tag-branch prefix, the swap and single step inside the X25519 ladder, one 1,024-byte ChaCha20 batch each for generic and AVX2, and both Poly1305 regions on the shared scalar tag body with fixed 32-byte AAD and 17-byte ciphertext. The standalone ML-DSA probe covers full forward and inverse NTT, product reduction modulo `q = 8380417`, one Power2Round key generation row, and one signing row of decomposition, rounding, norm and MakeHint for each `gamma2`. It also checks the combined verdict prefix and the full 39-, 49- and 60-round SampleInBall scans from SHAKE output. The three FrodoKEM regions check the CDF and sign, a complete 1,344-coefficient row update and the full re-encryption compare/select. Three v3 regions cover the masked selector and full 32-entry scans under two public layouts, asserting 32 or 16 private opens respectively. Each open's candidate key and mask are independent symbolic secrets. The tag assertion requires that ZF equal the equality of both full 128-bit operands. With that decision kept secret, continuing to the branch reports exactly that branch. The separate deliberate-leak leaf reports its designated branch. Both controls reach both successors. AVX-512 NTT stops at the unsupported EVEX store at entry offset `+0x4` and completes zero paths. Whole KEM calls, streams and signing calls, other lengths and address layouts, overall AVX-512 coverage and microarchitectural timing remain open. [Public inputs and releases](ctcheck/POLICY.md) · [Lean tag-loop prototype](research/ct/REPORT.md)

`objdump -dwC -Mintel` on these ELFs shows the generic, AVX2 and AVX-512 paths call the same `ct_select` after NTT-domain dispatch returns. The function uses SSE2 to read 64 bytes from each ciphertext per iteration over 17 iterations. Its only conditional jump uses the public loop count. Subtract and shift produce the mask. Both candidate keys are loaded from fixed addresses and combined bitwise. The ordinary release and Memcheck builds use the same selector, emitted as its own symbol for artifact checks. BINSEC marks the received ciphertext symbolic public and the recomputed ciphertext and both candidate keys symbolic secret. All 18 control-flow and 285 memory-address checks pass. The 1024 SSE2 selector processes 24 groups of 64 bytes and a 32-byte tail. All 26 control-flow and 405 memory-address checks pass.

The `Release binary constant-time checks` job runs on `v*` tag pushes or manual triggers and archives the CLI, probes, detection controls, configuration and raw logs. Its comparison requires a baseline with the run's `Cargo.lock` digest. The committed baseline records the 0.9.0 digest. `./ctcheck/run.sh` under Valgrind 3.18.1 detects the deliberate leak and passes automatic AVX2 and forced generic. The marking script checks release counts and widths for library rho, public keys and the full-tag verdict. [Workflow](.github/workflows/ct-release.yml)

#### Cross-target disassembly

`./ctcheck/targets.sh` checks 249 bodies in the x86-64 generic and AVX2/AVX-512 code and the `alloc`-enabled Thumb, RV32 and standalone Wasm libraries. The bindings repository checks 70 more in linked Node.js and browser Wasm. It covers v3 recipient scanning, masked selection and the private tag mask. All four library builds also check QSK unlocking and its full-tag verdict. The inventory includes v3 seed expansion, signing dispatch, composite hedges and SLH-DSA signing in linked Wasm. Thumb uses a separate base-point wrapper, and x86-64 prepares the base point inline before calling the checked X25519 ladder. Tag comparison uses `black_box` to preserve the full XOR-difference reduction. RV32 X25519 and Poly1305 propagate carries explicitly over four 32-bit words. SampleInBall selects with masks and its Thumb comparisons use the sign bit of a widened difference. ML-DSA NTT modular reduction uses masked correction. Lean checks the semantics of RV32 addition and the SampleInBall comparisons.

The CI `Cross-target release control flow` job checks each ledger body and its conditional instructions. A missing symbol or a modified conditional branch operand fails the check. The division check covers 332 bodies, including ML-DSA signing and key generation. The Thumb signing body has no integer division and retains secret-dependent `IT` predication. Memory addresses, hardware timing and instructions emitted by the Wasm JIT require separate verification. [Instruction inventory, reproduction and scope](ctcheck/TARGETS.md)

Remaining source division and remainder operations use public constants, dimensions, lengths, and loop counters. They include file and ChaCha block sizing, Keccak and BLAKE2b byte and round indexes, NTT and sampling counters, FrodoKEM and X25519 addressing, SLH-DSA digest sizes and public path indexes, and Argon2id parameter math and address-block scheduling. Poly1305 and X25519 carry propagation use explicit shifts and masks. The cross-target scan records exceptions for the public Wasm divisions in FrodoKEM and X25519. [Public inputs](ctcheck/POLICY.md) · [Wasm exceptions](ctcheck/TARGETS.md#reproduction)

#### Manual dudect timing

The two-set timing measurement runs `taskset -c 24 ctcheck/dudect/run.sh --mlkem-only generic avx2` and exits 0. Each run copies the complete `src/` into a fresh directory. The executable's SHA-256 is `a03e246c171bcd89d42be8f8d395a9a490a8186e902c41c7a90818c72e4013b4`. The table gives the largest absolute Welch t-statistic reported across batches.

| Operation | Generic | AVX2 |
|---|---:|---:|
| Deliberate leak control | 237.31 | 233.57 |
| ML-KEM-768 encapsulation | 1.85 | 2.70 |
| ML-KEM-768 decapsulation | 2.70 | 2.05 |
| ML-KEM-1024 encapsulation | 2.91 | 2.95 |
| ML-KEM-1024 decapsulation | 1.90 | 3.28 |

Both controls exceed the threshold of 10 and all eight ML-KEM measurements stay below it. Results apply to this shared-host measurement. [Timing inputs and classes](ctcheck/dudect/README.md)

The ML-KEM-1024 measurement runs `taskset -c 24 ctcheck/dudect/run.sh --mlkem1024-only generic avx2` and exits 0. The timing executable's SHA-256 is `5ecbded33f7a059da81c7edb4796305dd45bc59c9610b2fc518ddebd4557cee0`. The table gives the largest absolute Welch t-statistic across reported batches.

| 1024 operation | Generic | AVX2 |
|---|---:|---:|
| Deliberate leak control | 236.47 | 228.76 |
| encaps_internal | 2.39 | 3.26 |
| decaps | 3.10 | 3.13 |

Encapsulation fixes ek and compares fixed and random m. Decapsulation fixes ct, ek and H(ek) and compares fixed and varying s and z. The controls reach the detection threshold of 10 and all four KEM measurements stay below it. Results apply only to this shared-host measurement. [Timing inputs and classes](ctcheck/dudect/README.md)

The implicit-rejection measurement runs `taskset -c 24 ctcheck/dudect/run.sh generic avx2 avx512` on logical CPU 24 of a shared AMD EPYC 9654. The table gives the maximum absolute Welch t-statistic across all reported batches.

| Operation | Generic | AVX2 | AVX-512 |
|---|---:|---:|---:|
| Deliberate leak control | 233.56 | 226.05 | 232.17 |
| ML-KEM decaps | 2.84 | 2.47 | 3.38 |

Decapsulation stays below the detection threshold of 10 on all three backends. The full script exits 1, with AVX2 ML-KEM encapsulation reaching 11.32 and AVX-512 invalid-tag open reaching 19.51. Five isolated runs of each case on the same core and timing executable (SHA-256 `07f9b207b760dc770ee2451ecc2b4f5a06b3c4b1bd1a4e9602c0f957e59a7eba`) give AVX2 encapsulation peaks of 2.88, 2.86, 3.22, 2.15 and 2.37, and AVX-512 invalid-tag open peaks of 2.48, 2.07, 2.33, 1.56 and 2.37. Both threshold crossings await dedicated-host follow-up. [Timing inputs and classes](ctcheck/dudect/README.md)

##### Full-backend timing screen

`taskset -c 24 ctcheck/dudect/run.sh` forces generic, AVX2 and AVX-512 in turn on logical CPU 24 of a shared AMD EPYC 9654. The table gives the maximum absolute Welch t-statistic from the last reported batch of each process. In this record the invalid-tag classes both flip the final tag bit. The current harness places the mismatch at opposite ends of the tag across the two rejection classes. [Full deterministic API timing code, key construction and classes](ctcheck/dudect/README.md)

| Operation | Generic | AVX2 | AVX-512 |
|---|---:|---:|---:|
| Deliberate leak control | 233.38 | 228.97 | 235.46 |
| ML-KEM encaps | 2.64 | 1.77 | 1.79 |
| ML-KEM decaps | 2.41 | 2.06 | 2.36 |
| X-Wing encapsulate | 2.00 | 1.91 | 1.66 |
| X-Wing decapsulate | 2.02 | 1.79 | 3.02 |
| AEAD open, valid tag | 2.05 | 1.59 | 1.51 |
| AEAD open, invalid tag | 1.98 | 2.44 | **244.12** |
| X25519 | 2.48 | 1.57 | 2.04 |

The script correctly exits 1 because AVX-512 invalid-tag open exceeds the threshold of 10. Both tag classes are invalid. Five separate reruns on the same core with the same timing executable (SHA-256 `ad61802e27cb5fb049086f7de104c8b43e790f3dc2ace5752b77802fe12188ce`) peak across all batches at 1.84, 2.18, 2.22, 1.85 and 2.00. A separate all-backend trial also stays below the threshold. The cause is unknown and the threshold crossing awaits dedicated-host follow-up. The timing screen runs outside CI.

## 4. Protocol security under published results

- **X-Wing.** QUM follows the draft and passes its test vectors. The post-quantum result of Barbosa et al. assumes ML-KEM-768 is IND-CCA secure and SHA3-256 can serve as a secure PRF. The classical result uses the strong Diffie–Hellman assumption in X25519's nominal group and the random oracle model. [X-Wing security analysis](https://eprint.iacr.org/2024/039)
- **Chunked encryption.** V2 uses STREAM (Hoang, Reyhanitabar, Rogaway and Vizár, CRYPTO 2015). Each file's payload key depends on fresh encapsulation randomness. Reusing the deterministic API's eseed with the same public key repeats the key and nonces. Each nonce concatenates three zero bytes, the counter and final-chunk flag. Assuming the underlying AEAD is secure, STREAM provides nOAE security and detects reordering, truncation and splicing.

### v3 envelope header

The executable header specification covers the preamble, canonical stanza encoding, both KEM widths, the HMAC key schedule, the sealed audience and the aggregate recipient verdict. Lean proves that each accepted encoding reserializes to the received bytes, that selection accepts exactly one valid wrap, and that an honest recipient with that unique wrap, authenticated header and matching distinct audience recovers the file key. The coverage theorem identifies the exact input of the complete header digest. The extracted Rust digest and full-width equality mask have refinement theorems. For all admitted stanza and audience lengths, the fixed-width open computes the full RFC 8439 ChaCha plaintext for both tag outcomes and returns the full mask exactly when the complete tag matches. Rust tests also construct an authenticated header with two valid wraps for one key and a duplicate audience. [Header specification](proofs/lean/QumProofs/EnvelopeSpec.lean) · [Rust refinement](proofs/lean/QumProofs/Envelope.lean)

Lean additionally proves that every structurally valid header and every header produced by the reference writer parses back to itself. For any addressed recipient, matching KEM secrets and at most one successful wrap imply recovery of the writer’s file key. The proof derives the commitment, header MAC, core digest agreement, audience validity and the matching index from the construction with concrete RFC 8439. The reference writer produces headers between 1,490 and 54,142 bytes for the registered KEMs. The translated reader's declared size and count are bounded before allocation. The translated writer's size calculation returns an invalid-key error or a capacity of at most 65,536 bytes for `seal_header`. The selector refines the all-byte choice and the lookup visits each public index once in order under the primitive results. Full Rust parser/serializer refinement and the link from the complete Rust writer, decapsulation and audience scan to those reference theorems remain open. [Encoding and round-trip laws](proofs/lean/QumProofs/EnvelopeLaws.lean) · [Lookup](proofs/lean/QumProofs/Lookup.lean) · [Header bounds](proofs/lean/QumProofs/HeaderBounds.lean)

For an honest encapsulation, the round-trip contract requires that decapsulation return the encapsulated shared secret. FIPS 203 §3.2 Table 1 gives estimated honest decapsulation failure rates of 2⁻¹⁶⁴·⁸ for ML-KEM-768 and 2⁻¹⁷⁴·⁸ for ML-KEM-1024 under its random-function heuristic. X-Wing uses the 768 result in its combiner. A different decapsulation result changes the input to the stanza-key derivation. The receiver then applies the specified wrap and aggregate checks. An unconditional theorem over every seed would require a stronger KEM correctness premise than FIPS 203 provides. The v3 design and the v2 theorem explicitly require matching KEM secrets. [FIPS 203 §3.2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf#page=24) · [v2 stream contract](proofs/lean/QumProofs/StreamSpec.lean)

### v3 records, signature and publication

The executable record spec checks each length, counter, nonce and AEAD tag, then parses the entire remainder as the footer. Its ML-DSA signed-release theorem requires successful record opens, the exact signature width through EOF, the fingerprint of an enrolled pin and FIPS 204 verification over the complete transcript. For every successfully sealed finite input, opening the encoded records recovers the original plaintext and record sequence and leaves exactly the supplied trailer. The proof uses the concrete RFC 8439 open/seal law. The extracted Rust framing predicate refines the spec at every u32 input. The extracted publication driver aborts on rejection, flush failure and commit failure. After validation and a successful flush it calls commit. Lean proves that `v3::encrypt_bytes_derand` and `v3::decrypt_bytes` use the corresponding extracted streaming drivers with an in-memory slice and sink. The extracted `v3_bytes` wrappers have no corresponding refinement theorem. [Record specification](proofs/lean/QumProofs/RecordSpec.lean) · [Rust refinements](proofs/lean/QumProofs/Records.lean)

The finite decryption driver starts with an empty vector and appends each authenticated record to its private sink. On growth it reserves a fresh vector fallibly and retries with the exact required size if the larger allocation fails. It copies the accumulated bytes and wipes the previous allocation, including spare capacity, before freeing it. On rejection the staging driver calls `abort` to wipe staged bytes. The external Lean reservation model preserves bytes and assumes available memory within the representable length limit. The allocation and wipe-on-growth code is outside extraction and the target scan. The record refinement constrains successful runs and gives no private-buffer erasure postcondition on failure. The Linux regression rejects 64 MiB of non-QUM input with `Error::Format` in a process limited to 112 MiB of address space. [Staging driver](src/v3.rs) · [Reservation and wipe](src/primitives.rs) · [Lean model](proofs/lean/Qum/FunsExternal.lean) · [Allocation regression](tests/v3_negative.rs)

The reference policy treats a nonempty sender list as a signature requirement even when the explicit flag is false. The ML-DSA specialization retains `signed_release_requires` and `pinned_release_requires` with their original FIPS 204 conclusions. The extended reader has `pinned_slhdsa_release_requires` and `pinned_composite_release_requires`, each under a premise identifying the header signature profile. They identify an enrolled key, the exact header digest and parsed records, the registered trailer width and successful FIPS verification. For the composite this includes both component keys and checks on the same prefixed message and context. The extracted composite-message builder refines the reference prefix and ID binding. `pinned_v2_dispatch` rules out the v2 reader when pins are enrolled. [Policy and release theorems](proofs/lean/QumProofs/PolicySpec.lean) · [Message refinement](proofs/lean/QumProofs/RecordInputs.lean)

For arbitrary finite readers satisfying the short-read contract, the translated fill loop consumes exactly the requested prefix through EOF, independent of fragmentation. The translated exact-field reader returns the specified bytes, rejects early EOF and propagates input errors. [Fragmented reads](proofs/lean/QumProofs/FragmentedInput.lean)

The extracted single-record driver can change the sink only by delivering plaintext authenticated under the current counter, exact four-byte length and received ciphertext. A write error can publish only a prefix of that authenticated plaintext to its sink. On success the next reader state and signed transcript advance by the exact same record. [Authenticated record effects](proofs/lean/QumProofs/AuthenticatedRecords.lean)

For every successful run of the translated record driver, from initialized transcript and index zero, the reference parser yields exactly the plaintext delivered, the on-wire record sequence accumulated in the signed transcript and the unconsumed footer. This applies to arbitrary short reads under the finite-reader contract. The extracted pure ML-DSA verification API refines FIPS 204 for arbitrary public keys, contexts, messages and signatures, including an oversized context and incorrect key or signature lengths. [Pure signature verification](proofs/lean/QumProofs/MldsaVerify.lean) The converse record theorem under successful I/O and the end-to-end composition of the generic signed reader, footer, trusted pin and publication effects remain open. The generic Rust writer also lacks a proof relating its complete sequence of writes, including its final signature and partial-write errors, to `sealRecords` and the specified trailer. The generic staging trait requires its implementer to keep writes private until commit. Rust integration tests exercise premature EOF, altered signatures, wrong pins, re-tagged content and each staging error.

### v3 command-line and binding boundaries

The CLI uses an exclusive private staging file in the destination directory, or in the current directory for stdout. On success a file destination is published with a no-clobber hard link. Decryption to stdout copies the verified staging file and can report an output error after publishing a verified prefix. The CLI attempts to unlink the private staging name on drop. Process termination or failed cleanup can leave a private partial file. Filesystem access control, synchronization, process termination and publication are outside Lean. The Unix staging paths and passphrase-file mode have integration coverage. The Unix prompt reads `/dev/tty` directly into bounded zeroizing storage, strips the line ending in place and drains any overlong line with echo disabled. A scope guard restores the saved settings on return, including read errors. SIGINT or another signal that terminates the process can bypass restoration since `std` provides no signal handler. Windows uses a protected DACL and takes hidden input from `CONIN$`. It clears the mutable UTF-16 and UTF-8 buffers and the BSTR used during conversion. The Rust parent reads the pipe into bounded zeroizing storage. Windows runtime behavior is untested in this qualification.

`reprotect` checks for a regular file and rejects symbolic links and, on Unix, files with multiple hard links. It opens the key once, reads from that handle and preserves the authenticated Argon2id costs. On Unix it checks device and inode against the named key after opening. After flushing the staged file it checks both open handles against `symlink_metadata` of their respective paths and immediately renames the staging path. After replacement it checks that the destination names the staged inode and the original handle has no remaining links. Each pathname lookup and the rename are separate system calls. With `std` alone, a concurrent change to either path or a parent directory can still race the rename. In-place writes can keep the same identity, and a failed post-rename check can only report the problem after replacement. Directory entries can change again after the checks. Windows uses the regular-file and symbolic-link checks. CLI regressions cover both Unix link types and a passphrase change at 128 MiB, four passes and two lanes. [CLI](src/main.rs) · [CLI tests](tests/cli.rs)

The C and JavaScript v3 byte interfaces in the bindings repository share the Rust staged in-memory driver. Both support mixed recipient lists and every registered signing profile. They generate raw typed seeds and default signing generation to ML-DSA-87. C retains its borrowed-input and empty-output-slot contract. Rust, CLI, C and Node tests exercise pin-based rejection of unsigned v3 and v2. The Rust tests also cover the explicitly unsigned online reader and the empty required pin set. [Rust tests](tests/v3.rs) · [CLI tests](tests/cli.rs) · [C tests](https://github.com/vaderyang/qum-bindings/blob/v0.9.0/ffi/tests/ffi.c) · [Node tests](https://github.com/vaderyang/qum-bindings/blob/v0.9.0/wasm/tests/binding.test.cjs)

### v3 vector and release qualification

Rust reconstructs each frozen envelope using development-only SHA-3/SHAKE, X25519, ML-KEM, ML-DSA, SLH-DSA and AEAD libraries. It opens the 32-recipient fixture with every recipient. The executable Lean runner checks the same eight accepted files and their transcript and key files. The authenticated duplicate-audience fixture is rejected. The 33 shared registry edits exercise envelope dispatch and admission, QPK parsing and QSK framing. Three edits use the unassigned ID `0x0107`. The four signing key vectors compare QPK bytes and fingerprints, seed-derived keys and QSK bytes in Rust. The Lean format runner verifies the SLH-DSA and composite trailers from the independent producer with both executable FIPS verifiers as applicable. It checks QSK framing and AEAD with the independent Argon2id output. The compiled FIPS 205 runner also re-expands the four QPKs’ SLH-DSA components from their fixture seeds. [Fixtures](tests/data/v3) · [Independent generator](tests/format_v3_vectors.rs) · [Lean runner](proofs/lean/CheckFormatV3.lean)

For every QSK accepted by the translated Rust parameter parser, Lean identifies the exact source bytes for the magic, algorithm, protection suite, version, cost fields and seed-dependent length. Conversely every byte layout with these exact fields passes the actual parser with the stated algorithm and costs. Both directions cover the expanded registry. Separate theorems relate the extracted QPK and trailer widths to the format tables. These checks precede the KDF. [Parameter parser](proofs/lean/QumProofs/KeyBounds.lean)

The key-file specification also proves that the exact RFC 9106 password, salt and cost arguments, RFC 8439 protection and serialized AAD recover the enrolled seed. This is a specification round trip. The end-to-end Rust key-file theorem listed above is still open. One Linux x86-64 release run measured 0.25 s and 67,476 KiB peak RSS at 65,536 KiB / 3 passes / 4 lanes. At 262,144 KiB / 6 passes the one-lane and four-lane runs used 2.59 s / 264,276 KiB and 1.86 s / 264,248 KiB respectively. These measurements include key expansion. [Key container theorem](proofs/lean/QumProofs/ProtectedKeys.lean)

The Memcheck harness executes the real compatible decapsulations and wrap checks, including multiple matches. It marks the derived QSK key after Argon2id and checks tag handling and seed re-expansion. Argon2id uses data-dependent matrix addresses in its RFC-defined phases. Memcheck also covers all four SLH-DSA and composite v3 signing paths, with the SLH-DSA seed and both component hedges marked for the composite. It checks the exact R release address in the emitted trailer. The three v3 BINSEC regions cover the masked selector and the 32-stanza scan under two fixed public layouts with symbolic private primitive results. [Marking boundary](ctcheck/POLICY.md) · [Binary qualification](ctcheck/binsec/AUDIT-2026-11-30.md#v3-recipient-lookup)

The bounded-parser fuzz target compares short-read staged decryption and finite decryption on raw bytes and on signed or unsigned envelopes generated from fuzzer data. It also checks each registered SLH-DSA and composite trailer width with a valid, corrupted, truncated or extended trailer. It requires zero publication after a rejected input. [Fuzz target](fuzz/fuzz_targets/format_v3.rs)

### v3 signing benchmarks

Rust 1.96.0 release on an AMD EPYC 9654, pinned to CPU 24. The in-memory driver seals or opens a 1 MiB file with one X-Wing recipient. The measurements are medians of five timed runs after one warmup and exclude key generation and QSK unlocking.

| Signing type | Encrypt and sign, ms | Open and verify, ms |
| --- | ---: | ---: |
| SLH-DSA-SHAKE-128s | 1186.450 | 9.303 |
| SLH-DSA-SHAKE-192s | 1863.584 | 10.419 |
| SLH-DSA-SHAKE-256s | 1755.984 | 10.989 |
| ML-DSA-87 + SLH-DSA-SHAKE-256s | 1703.826 | 11.365 |

```sh
taskset -c 24 cargo test --locked --release --test format_v3_vectors bench_v3_signing -- --ignored --nocapture
```

The pre-freeze algorithm-agility assessment traces the wire fields to their authenticated inputs and identifies the verification work for proposed KEMs, signatures and key encodings. [v3 agility assessment](docs/FORMAT-v3-AGILITY.md)

The standalone FrodoKEM primitive has its own qualification. The proposed v3 hybrid requires separate combiner, framing, recovery and scan evidence. [Standalone qualification](#frodokem-1344-shake) · [FrodoKEM design](docs/FRODOKEM-DESIGN.md#5-lean-specification-and-refinement)
