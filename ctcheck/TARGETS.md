# QUM 0.10.1 release control flow across targets

The four core release libraries have 249 bodies in the control-flow ledger and 332 bodies subject to the integer-division check. The linked Node.js and browser modules have separate records for 35 bodies each. The core ledger records the complete instruction fingerprint and the offset, mnemonic and reasoning for every reviewed conditional instruction. Multiple entries under one symbol are separate compiled bodies, such as the five compression widths, both ML-KEM decapsulation selectors and the x86-64 feature specializations. [Core ledger](target-branches.json) · [Linked Wasm ledger and review](https://github.com/vaderyang/qum-bindings/blob/v0.9.0/ctcheck/TARGETS.md)

| Build | Feature profile | Control flow | Integer division |
|---|---|---:|---:|
| `x86_64-unknown-linux-gnu` | AVX2 by default on capable CPUs, generic fallback, AVX-512 test-only selection | 67 | 89 |
| `thumbv7em-none-eabihf` | `no_std` with `alloc` | 60 | 81 |
| `riscv32imac-unknown-none-elf` | `no_std` with `alloc` | 62 | 82 |
| `wasm32-unknown-unknown` library | `no_std` with `alloc` | 60 | 80 |

## Reproduction

Use Rust 1.96.0 (`ac68faa20c58cbccd01ee7208bf3b6e93a7d7f96`, LLVM 22.1.2) on Linux x86-64 with its pinned LLVM disassembler. `LLVM_OBJDUMP` can select an existing copy of that tool. The **Cross-target release control flow** job runs the same script.

```sh
rustup component add llvm-tools
rustup target add wasm32-unknown-unknown thumbv7em-none-eabihf riscv32imac-unknown-none-elf
./ctcheck/targets.sh
```

`targets.sh` uses an empty `CARGO_ENCODED_RUSTFLAGS`, `CARGO_INCREMENTAL=0`, the repository's release profile and default target features. It builds each library in a fresh target directory and runs `llvm-objdump -dCr` on each archive. The build commands, using a fresh directory in place of `DIR`, are as follows.

```sh
cargo build --locked --release --target x86_64-unknown-linux-gnu --target-dir DIR --lib
for target in thumbv7em-none-eabihf riscv32imac-unknown-none-elf wasm32-unknown-unknown; do
    cargo build --locked --release --target "$target" --target-dir DIR \
        --lib --no-default-features --features alloc
done
```

The control-flow checker rejects missing and extra selected bodies, gaps, unrecognized instructions, changed fingerprints and changed decisions. Fingerprints cover each selected body and its recorded relocations. This catches predicate changes even at an unchanged offset. Review resolves call slots and data references, including coefficient and vector tables, diagnostics, the complete QSK AAD label and the RV32 SLH-DSA jump table. The x86-64 `compress_poly` entries are distinguished by their actual vector constants. Wasm review resolves function indices and linear-memory references, including the SLH-DSA parameter tables. For a compiler or code change, inspect the `.asm` files in `target/ct-targets/` and run `python3 ctcheck/target-scan.py DIR --inspect` to list bodies, decisions and division sites. [Runner](targets.sh) · [Scanner](target-scan.py)

The division check requires `sign_core`, `sign_internal` and `keygen_internal` for ML-DSA. It also checks emitted ML-DSA signing and key-generation helpers and every body in the control-flow ledger. It rejects integer division and remainder instructions and calls to division helpers identified by symbol or relocation. The instruction checks cover Thumb `udiv` and `sdiv`, x86-64 `div` and `idiv` including width suffixes, RV32 `div`, `divu`, `rem` and `remu`, and Wasm signed and unsigned `i32` and `i64` division and remainder. The checked Thumb `sign_core` body contains zero `udiv` instructions. [Scanner](target-scan.py) · [ML-DSA arithmetic](../src/mldsa/arith.rs)

The Wasm exceptions are two divisions on public row and column offsets in FrodoKEM `product_as` and two divisions on the public bit counter in X25519 encoding and decoding. Each exception is tied to its reviewed instruction offset and fingerprinted body. ML-DSA `verify_core` processes public inputs. Argon2id segment sizing, the lane reciprocal and QSK cost validation use public parameters. The division inventory excludes `verify_core`, `kdf::algorithm` and QSK cost validation. Argon2id reference-index arithmetic is also outside the scan. [FrodoKEM](../src/frodokem.rs) · [X25519](../src/x25519.rs) · [Argon2id](../src/kdf/algorithm.rs)

## Reviewed bodies and public decisions

- **ML-KEM.** Both selectors scan the complete ciphertexts, keep equality private and combine both candidate keys with masks. The checked ML-KEM bodies include all five compression widths (1, 4, 5, 10 and 11), forward and inverse NTT, and NTT-domain multiplication. Coefficient and twiddle addresses and loop decisions use public indices and lengths. The x86-64 dispatch uses public CPU and OS features and the address of the `OnceLock` `BACKEND` for initialization. The generic coefficient loop uses the 256-byte GAMMAS table. In the native AVX2 and AVX-512 NTT leaves `rdi` is the output pointer, `rsi/rdx` point to the two inputs, `rax` counts public coefficients and `rcx` is the table base. [Native registers and regions](binsec/AUDIT-2026-11-30.md#keccak-and-ml-kem)
- **X25519.** The inventory covers the ladder from decoding through encoding and the emitted helpers. Thumb uses predicated shifts on the public bit index. Its dedicated base-point wrapper writes the 32-byte encoding to a fixed stack slot and calls the ladder at `+0x2e` without conditional instructions. The x86-64 callers prepare the base point inline and call the checked ladder directly. The RV32 ladder step allocates limbs and spills differently while using fixed frame slots and branch-free word carries. The enclosing RV32 function's conditions use the public input and output byte counters and ladder bit index.
- **AEAD.** The two `aead_open` decisions use the public length and the released equality bit of the full 16-byte tag. `open_masked` uses public sealed-length checks and folds the full tag into a private mask. The checked Poly1305 bodies cover public lengths around a partial block. The ledger includes the x86-64 SIMD specializations of ChaCha20 and NTT multiplication and the shared scalar Poly1305 path.
- **V3 recipients and keys.** The recipient scanner uses the public stanza count and index. Per-stanza dispatch uses the public algorithm and public ciphertext and wrap bounds. The 32-byte selector has no conditional instructions. The QSK unlock driver checks public framing, lengths, allocation and KDF status and the opened buffer's length or capacity. It releases the full tag verdict before seed expansion. On Thumb, RV32 and Wasm the public parser result uses discriminator 8 for an error. The x86-64 unlock calls the parameter parser and seed import out of line. The inventory covers fixed-width seed expansion, generation and wiping, explicit composite hedges and the signing dispatcher. Linked Wasm byte bindings take raw seeds directly. [V3 bounds and lookup](../VERIFICATION.md#v3-envelope-header) · [QSK driver](../src/keys/wire.rs)
- **ML-DSA.** Checked bodies include both NTT reductions, the matrix-product row and SampleInBall. The NTT uses masked modular correction. SampleInBall uses masks for its private index and cursor, and its memory scan uses public addresses and bounds.
- **SLH-DSA.** The library inventory includes key generation and signing bodies, message and address hashing, WOTS+ digit decoding and the fixed 15-step chain. The chain masks selection on its secret range, including Thumb. Conditional instructions depend on the step counter, public parameters and public byte counts. The released R makes the tree indices public in signing. [Release policy](POLICY.md)

## Standalone FrodoKEM control flow

The four libraries each contain 24 reviewed FrodoKEM bodies, including all three deterministic entry points, both row-update widths, the noise fills, matrix and message codecs and full compare/select. The CDF and sign sampler is branch-free on each target. Matrix, codec and wipe decisions consume public indices, bounds and buffer lengths. The noise-fill decisions use the public SHAKE256 cursor and rate. In `select_key`, public row and column counters drive the full matrix scans. The XOR differences and selected key remain private. [FrodoKEM source](../src/frodokem.rs) · [Marking policy](POLICY.md) · [Native regions](binsec/AUDIT-2026-11-30.md#standalone-frodokem-probe)

The release fingerprints include diagnostic and constant relocations and the Wasm call and linear-memory offsets. The Wasm X25519 decoder, ladder and encoder use public decisions at `+0xe8`, `+0x3db1` and `+0x55e2`. Public counters bound decoding and encoding, and the ladder's counter decrements from 254 through 0. The x86-64 `chacha::tag` body calls Poly1305 directly. Its decisions use public AAD and ciphertext lengths, padding and slice bounds. The two SIMD families each contain two specialized bodies, for ChaCha20 and NTT multiplication. On RV32 the X25519 arithmetic uses different registers and spill slots, with the same four decisions on public indices and a branch-free ladder step. The RV32 release keeps `poly1305::authenticate` as a separate checked body. [Instruction ledger](target-branches.json) · [Native dispatch and frame review](binsec/AUDIT-2026-11-30.md#x25519-and-chacha20-poly1305)

## Source techniques and scope

`valid_tag` passes the full OR accumulator through the safe `core::hint::black_box` identity before testing zero. LLVM needs the accumulated value for the barrier, which prevents substituting a short-circuit test in these builds. The comparison and final release use the full Boolean equality. `#[inline(never)]` on a plain identity still permits optimization of its result, and a volatile load requires `unsafe`. `black_box` is a best-effort compiler hint. The evidence applies to the pinned build's instruction bodies. Lean models the barrier as the identity. [Rust 1.96.0 source](https://github.com/rust-lang/rust/blob/1.96.0/library/core/src/hint.rs) · [Lean model](../proofs/lean/Qum/FunsExternal.lean)

RV32 X25519 and Poly1305 use explicit 32-bit word sums with carries from widened sums, avoiding LLVM's conditional branch on an intermediate carry when lowering native 128-bit addition. The extracted word routine refines addition modulo 2¹²⁸. SampleInBall's widened differences avoid Thumb predication in its unsigned comparisons. The ML-DSA NTT's masked correction persists through code generation. [Wide arithmetic](../src/wide.rs) · [Word proof](../proofs/lean/QumProofs/Wide.lean) · [SampleInBall](../src/mldsa/sampling.rs)

The pinned Wasm disassembler prints untyped opcode `0x1b` as `f32.select`. The ledger includes these decisions for public transform bounds, Poly1305 block length and SLH-DSA key field lengths. The control-flow check relies on review of predicates. Instruction latency, data-dependent addresses, dependency bodies, other feature combinations and Wasm engine native code are outside its scope. Thumb `sign_core` is covered by the division check and includes secret-dependent `IT` predication on data operations. Whole-call timing remains unqualified on the bare-metal targets. ML-DSA key generation's ExpandS uses rejection-dependent branches and writes. Separate Linux checks cover symbolic regions, exercised paths and timing distributions. [Policy](POLICY.md) · [BINSEC](binsec/README.md) · [Memcheck](run.sh) · [Dudect](dudect/README.md)
