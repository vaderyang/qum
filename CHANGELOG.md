# Changelog

## 0.10.1 (2026-12-16)

- The default x86-64 dispatcher selects AVX2 when available and generic code otherwise. AVX-512 remains available to tests. Poly1305 authenticates directly in scalar code.
- `qum reprotect` reads the original key through one open handle and checks the original and staged file identities around replacement on Unix. The CLI documents the remaining pathname race.
- The Unix prompt reads into bounded zeroizing storage and drains overlong input before restoring echo. The Windows prompt uses a console input handle and clears the mutable passphrase buffers used for UTF-8 conversion and transfer.
- Staged plaintext growth retries an exact reservation if the larger allocation fails. QSK protection and unlock report Argon2id allocation failures as `Error::Allocation`.
- The v3 standard reader reports impossible read counts as `Error::Io` with `InvalidData`. `frodokem_alloc` forbids unsafe code.
- The dudect invalid-tag screen varies the mismatch across timing classes. The v3 fuzz target checks plaintext recovery for intact envelopes and private rejection of invalid signature trailers. The verification records qualify the updated binary regions and document the proof and target-scan boundaries.

## 0.10.0 (2026-12-08)

### Breaking changes

- `qum::Error::Allocation` reports failed reservations for staged plaintext.
- `qum::Error` is `#[non_exhaustive]`. Downstream matches require a catch-all arm.

### Security

- ML-DSA signing replaces division on secret coefficients with exact
  multiply-and-shift decomposition for both rounding parameters, avoiding
  operand-dependent division timing on Cortex-M. The release target scan
  rejects integer division in signing and other selected secret-handling routines.
- Argon2id reduces password-derived reference indexes without division.
- `v3::decrypt_bytes` reserves plaintext storage only as records authenticate.
  It returns `Error::Allocation` if growth fails and wipes each retired
  plaintext buffer before freeing it.
- `qum reprotect` rejects symbolic links. On Unix, it also rejects key files
  with multiple hard links and checks file identity before replacement.
- `qum reprotect` preserves the authenticated QSK's Argon2id memory, pass
  and lane costs.

### Packaging

- The crates.io package includes registry metadata, the library and CLI
  sources, the lockfile and library test fixtures. Docs.rs builds with all
  features, and the README uses release-tagged links.
- GitHub Actions uses crates.io Trusted Publishing for version tags.
  [Release instructions](docs/RELEASE.md#cratesio-package)

## 0.9.0 (2026-12-02)

### Added

- The MIT-licensed Rust library and Linux x86-64 CLI provide ML-KEM-768,
  X-Wing draft-11 and STREAM encryption. Standalone ML-KEM-1024 shares the
  const-generic K-PKE implementation with ML-KEM-768. Deterministic KEM
  and signature entry points support heap-free `no_std`, and `alloc`
  enables in-memory file APIs.
- Standalone salted FrodoKEM-1344-SHAKE supports deterministic heap-free
  operation with caller workspace and heap-backed `alloc` and `rng`
  adapters. It has 46 Lean results, shared C-reference fixtures, Rust
  differential tests and dedicated constant-time checks. The release
  CBOM lists it in the source archive inventory. [Verification](VERIFICATION.md#frodokem-1344-shake)
- Standalone FIPS 204 ML-DSA-44/65/87 and all six pure FIPS 205
  SLH-DSA-SHAKE parameter sets support deterministic and caller-hedged
  signing and optional system randomness.
- V3 suite 1 supports up to 32 X-Wing or ML-KEM-1024 recipients, an
  encrypted audience, a file-key commitment, HMAC-SHA3-512 and
  length-prefixed STREAM records. Optional signatures cover the entire
  header and ciphertext transcript. The signing registry includes
  ML-DSA-65 and -87, SLH-DSA-SHAKE-128s, -192s and -256s, and an AND
  composite of ML-DSA-87 and SLH-DSA-SHAKE-256s.
- Canonical QPKs and Argon2id-protected QSKs support key enrollment,
  explicit v2 key import and passphrase rotation. Rust and the CLI support
  pinned senders, version policies and private staged publication.
- Byte-exact v2 and independent v3 interoperability and rejection
  fixtures, shared NIST and RFC vectors, Lean specifications and
  refinements, 12 core Kani harnesses, five fuzz targets, Memcheck and
  separate release-binary checks.
- Reproducible CLI and source archives, SHA-256 manifests with optional
  OpenSSH signatures, MIT notices, CycloneDX inventories, and locked
  dependency checksum, yank and cargo-vet checks. The C and Wasm packages
  have separate releases and checks. [QUM bindings](https://github.com/vaderyang/qum-bindings)

### Changed

- The CLI writes v3. V2 decryption requires `--allow-v2` and an unsigned
  input policy. The v2 library and binding APIs remain available.
- CLI `qum keygen --sign`, C `qum_v3_generate_seed(0, …)` and Wasm
  `generateSeedV3()` default to ML-DSA-87. Explicit ML-DSA-65 remains
  available. V3 file and key fingerprint encodings are tied to their
  registered IDs.
- Core SHA-3/SHAKE, X25519 and ChaCha20-Poly1305 have Lean refinements.
  x86-64 runtime dispatch covers batched ChaCha20, Poly1305 and NTT-domain
  multiplication.

### Security

- Any enrolled pin requires a valid signature under that pin set,
  including when `require_signature` is false. Enrolled pins reject
  unsigned v3 and all v2 files. An explicit signature requirement with
  no pins rejects every input. `Policy::require_sender` constructs a
  pinned policy.
- The suite-1 writer enforces the header cap before allocation and
  checks registered and actual encapsulation widths. The reader rejects
  unsupported or disallowed IDs in every stanza before lookup.
- Exclusive output creation preserves existing paths. CLI key generation
  synchronizes both files and removes the files it creates on failure.
  Oversized read counts return an I/O error and unrepresentable Wasm
  allocations raise JavaScript errors.
- QUM wipes named key-generation, hash, X25519 and AEAD state and
  preallocates v2 byte decryption output to avoid reallocating
  plaintext during growth. Compiler copies remain outside the guarantee.
- The library's only `unsafe` sites are the two guarded calls in
  `src/simd.rs`. The Memcheck harness owns the Valgrind client requests,
  and verification checks the library's unsafe inventory.

### Known limitations

- V3 awaits independent review before wire-format freeze. Full Rust
  parser, signed reader and writer composition, and end-to-end QSK
  unlocking remain open proofs. Windows runtime behavior is untested
  in the release qualification. [Verification report](VERIFICATION.md)
- AVX-512 symbolic checking stops at an unsupported instruction.
  Shared-host dudect timing signals await dedicated-host follow-up.
  Argon2id uses data-dependent addresses, ML-DSA signing exposes its
  retry count and the Thumb signing body has secret-dependent predication.
  [Timing coverage](VERIFICATION.md#3-constant-time-ctcheck-valgrind-ctgrind-method)
- FrodoKEM is available through the standalone Rust API. A v3 recipient
  profile and the clause-by-clause ISO review remain open. [Design](docs/FRODOKEM-DESIGN.md)
