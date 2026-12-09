# Bare-metal QUM feasibility

Deterministic ML-KEM-768 and X-Wing APIs build without the standard library or a heap on `thumbv7em-none-eabihf` and `riscv32imac-unknown-none-elf`. With `alloc` they support the in-memory file format. In the Cortex-M4 link experiment, six KEM entry points share 75,908 bytes of code and have estimated call-chain stack use of 15,168–22,728 bytes, excluding caller buffers and the interrupt stack. A separate experiment connects the allocator-enabled streaming core to device error codes and replays the full-buffer read proof. An in-place AEAD interface would serve smaller device RAM budgets and requires a separate refinement. The generated Cortex-M3 wide multiply has operand-dependent latency. The experiment has no board timing data. The experiment's default-model comparison differs only in source locations. The three experimental configurations produce byte-identical Lean definitions from the host and 32-bit Thumb targets.

## Bare-metal release profiles

Use `qum = { path = "../qum", default-features = false }` (adjust the path) for a **heap-free deterministic KEM**. ML-KEM supplies `keygen_internal(d, z)`, `encaps_internal(ek, m)` and `decaps(dk, ct)`. X-Wing supplies `SecretKey::from_seed`, `PublicKey::encode/from_bytes`, `encapsulate_derand` and `decapsulate`. The builds pass on both 32-bit targets with pinned Rust 1.96.0. The RV32 test passes all three X-Wing draft vectors under QEMU. The Thumb footprint experiment links a freestanding executable with all six operations.

| Cargo configuration | Available to callers | Platform provides |
|---|---|---|
| No defaults | Fixed-size deterministic KEM and signature APIs, generic dispatch | Fresh cryptographic seed material, stack, panic handler in the final binary |
| No defaults + `alloc` | Also `PublicKey::to_bytes`, v2 byte APIs, v3 and key containers | Global allocator with enough contiguous memory |
| Add `rng` to either | Also randomized KEM wrappers, plus `encrypt_bytes` when allocating | Supported `getrandom` backend |
| Default `std` | Existing library paths, randomized APIs, `Read`/`Write` streams and CLI | Host I/O, RNG, allocator. x86-64 also uses runtime SIMD dispatch |

The portable device-backed streaming driver is a research experiment. QUM 0.10.0 file APIs require allocation. Cargo features are additive across users of the same dependency. Inspect the final firmware dependency tree when another crate may enable QUM's defaults.

## V2 and KEM implementation boundaries

| Boundary | Source and behavior |
|---|---|
| Fixed-size computation | `ntt`, `codec`, `sampling`, `kpke`, `keccak`, `mlkem`, `hybrid` and `x25519` operate on arrays, integers and slices. K-PKE's `Poly` is 512 B, `PolyVec` 1,536 B, and 3×3 matrix 4,608 B. ML-KEM keys occupy 1,184 / 2,400 B, ciphertext 1,088 B. X-Wing's expanded secret contains 32 + 2,400 + 32 + 1,216 B. `PublicKey::encode` returns an array. Its `to_bytes` convenience method makes a heap copy. `SecretKey::to_bytes` returns a zeroizing 32-byte array. |
| Randomness | `primitives::random_fill` is the single production call to `getrandom::fill`. Callers are ML-KEM keygen/encaps, X-Wing generate/encapsulate, and randomized file/stream encryption. Decapsulation needs no RNG. The optional dependency allows builds for targets lacking any OS backend. Tests have a separate dev dependency for differential inputs. |
| Allocation and AEAD | `chacha::crypt` reserves message length + 16, appends/XORs the batched prefix, and appends the scalar tail. Dispatch returns that Vec. Seal appends the tag, open verifies then returns `Option<Vec<u8>>`. Poly1305 uses fixed arrays and integer limbs. It is enabled with its AEAD caller. The tag's ctgrind-only reload can use `core::hint::black_box`. |
| In-memory format | `seal_chunk`, `open_chunk`, `encrypt_bytes{,_derand}`, `decrypt_chunks` and `decrypt_bytes` use Vec results or accumulators. Encryption reserves the encoded file size. Decryption reserves the ciphertext payload length, wipes the temporary plaintext chunk and wipes accumulated output on authentication failure. `primitives::wipe_vec` needs the allocating zeroize implementation. |
| Streaming | `stream_core::Device` has three effects. `ReadStep::Failed`, `read_full`, `write`, `flush` and `Error::Io` transport `std::io::Error`. `chunks` allocates a read buffer and `Mode::transform` allocates a second Vec. At full width, encrypt requests at least 65,536 + 65,552 B. Decrypt requests 65,552 + 65,552 B (the crypt routine reserves tag headroom even on open). Key storage, stack, allocator rounding and the user's I/O buffers add to these figures. |
| I/O adapter and errors | `stream.rs` implements the driver with `Read`, `Write::write_all` and `flush`. It retries interrupted reads through the driver and rejects a count larger than the supplied slice. The default `From<std::io::Error>` and original error payload are retained. `Display` and the `Error` trait use `core::fmt` and `core::error`. Profiles without I/O omit the `Io` variant. |
| SIMD and other opaque helpers | On std x86-64, `is_x86_feature_detected!` detects CPU/OS support and `OnceLock` caches the chosen backend. Test/ctgrind builds can consult the environment or log the choice. Other architectures and all no_std builds invoke the closure directly. `declassify` has a ctgrind-only external hook. The release uses in-tree byte comparison and selection. QUM disables default features on `zeroize`, enables `zeroize/alloc` with its allocating profile and retains array and slice wipes and `Zeroizing` without a heap. |
| Host-only code | `main.rs` uses files, buffered I/O, arguments, Unix file permissions and process exit status. The binary requires `std`. Unit/integration tests and benchmarks use host facilities such as time, vectors, subprocesses and reference implementations. FFI, Wasm, fuzzing, comparison and ctgrind are separate consumers with their existing defaults. |

The bare Thumb footprint experiment links `zeroize 1.9.2` and `subtle 2.6.1` (with `i128`). In that experiment `subtle` defaults to `std` and `i128` and `zeroize` defaults to `alloc`. The experiment disables their defaults and forwards the needed features. Its combined ELF has no named undefined symbols or allocator or entropy imports. The QUM 0.10.0 heap-free production dependency is `zeroize`. Dev dependencies can enable additional features in a host test build, so the separate target builds and link matter.

## Footprint

Byte counts for Cortex-M4, Thumb hard-float ABI, nightly-2026-11-25 (rustc 1.102.0-nightly `739adecd4`, LLVM 23.1.6), release, `target-cpu=cortex-m4`, `panic=abort`, no application LTO override. Each row roots exactly one public operation with arbitrary inputs. Stack paths come from the combined ELF built with the same flags.

| Operation | Linked `.text` B | Estimated stack B |
|---|---:|---:|
| ML-KEM keygen_internal | 17,072 | 17,560 |
| ML-KEM encaps_internal | 23,304 | 15,168 |
| ML-KEM decaps | 30,000 | 19,472 |
| X-Wing from_seed | 49,860 | 22,728 |
| X-Wing encapsulate_derand | 57,528 | 17,624 |
| X-Wing decapsulate | 63,424 | 19,552 |
| All six, shared code counted once | **75,908** | **22,728** largest path |

The linker garbage-collects unreachable sections. Counts include reachable compiler builtins, bounds-panic support and the minimal panic handler. The combined ELF also has 1,176 B `.rodata` and 16 B `.ARM.exidx`. A boot vector, board runtime, RNG, allocator, application and interrupt handlers would add their own costs.

LLVM's `.stack_sizes` records each function's static frame. The measurement sums the frames on the longest direct-call path from each root, including cross-function tail branches conservatively. The script checks reached symbols for missing frame records and register/table branches. For X-Wing key expansion, the largest chain consists of `from_seed` (5,176), K-PKE's `keygen_internal` (15,456), `gen_matrix` (1,488), Keccak-f (600), and `__aeabi_memclr8` (8). In decapsulation's nested re-encryption, the ML-KEM wrapper, internal decaps and K-PKE encrypt contribute 56 + 7,400 + 9,920 B before matrix generation. Inline callees are already in their containing frame.

These are static estimates for synchronous calls. The caller owns the return slots and input storage. For example, placing the ML-KEM key pair on the caller's stack adds 3,584 B to the keygen path before other application state. Interrupt stacking, RTOS context, ABI differences, spills in callers, opt-level and LTO need a budget on the final image. A 16 KiB firmware stack cannot cover several of these paths. Use a high-water measurement on the intended board before choosing a stack size.

### ML-KEM-1024 footprint

The deterministic `mlkem1024` API builds with `--no-default-features` on
Thumb v7E-M hard-float and RV32IMAC in Rust 1.96.0. Linked sizes and call-chain
estimates below use nightly-2026-11-25, release and panic-abort. The Thumb
measurement targets Cortex-M4. The RV32IMAC measurement uses linker relaxation
to resolve direct calls and tail branches for the stack analysis.

| Entry point | Thumb .text B | Thumb stack B | RV32IMAC .text B | RV32IMAC stack B |
|---|---:|---:|---:|---:|
| `keygen_internal` | 21,468 | 24,040 | 13,298 | 24,560 |
| `encaps_internal` | 25,732 | 21,688 | 16,112 | 21,584 |
| `decaps` | 35,064 | 26,928 | 19,010 | 26,896 |

Each size roots one operation with unknown inputs. The combined nine-entry
ELFs have 109,244 bytes of text on Thumb and 108,644 on RV32IMAC. Each stack
estimate sums compiler-reported static frames on the longest reachable
direct-call chain in the combined ELF. Caller-owned input and return slots,
interrupts and board runtime add to these figures. The 1024 key pair alone
occupies 4,736 bytes in caller storage. No board-level stack or timing
measurements were taken.

```sh
./research/nostd/measure.sh
./research/nostd/measure.sh riscv32imac-unknown-none-elf
```

## Extraction and proof impact

1. **Canonical proof build.** The footprint experiment's default model covers twelve modules. Its `Qum/{Funs,Types}.lean` match the experiment’s standard-library reference after dropping source-location comments. The KEM, RFC 8439, FIPS 202, X25519 and streaming theorems apply to those computations. The full release has its own canonical extraction and axiom gate.
2. **Alternate profiles.** The pinned Charon/Aeneas pair independently extracts the deterministic core and alloc profiles for x86-64 Linux and Thumb v7E-M from their respective MIR. The LLBC target records report 8-byte and 4-byte pointers. For each profile, both targets produce byte-identical `Funs.lean` and `Types.lean`. Lean elaborates each generated `Types` and `Funs` against the existing external models with the generic dispatcher name. Of the default 240 declarations in `Funs`, core retains 158 and alloc retains 226. Comparing signatures and bodies by name, ignoring comments and whitespace, the only value-level difference is the callee `simd.dispatch` in place of `simd.x86.dispatch` (one KEM site, two additional AEAD sites). Both contracts call the closure once. Of the shared types only `Error` differs, losing the I/O payload. Omitted wrappers include those requiring RNG. These experiments elaborate the reduced models. The experiment's 119-theorem suite applies to its canonical model. Its `Usize` reasoning allows 32 or 64 bits. File-size/counter hypotheses and the SampleNTT termination assumption still apply. Cross-compilation and source-model equivalence give no timing or machine-code refinement theorem.
3. **Core error experiment.** The research patch substitutes `u32` for the device error in the no_std+alloc profile. On Thumb the library builds. On the host, 73-byte reads after an interruption produce the exact in-memory ciphertext. A failing flush returns its original code 17. Corrupting the final tag releases exactly the preceding authenticated chunk. The host and Thumb extractions of this driver also match byte for byte. Aeneas translates `Failed U32`, `Error.Io U32`, the device's result types, and the same state-threading loops. Using the original byte-view definitions and specializing the `IOError` abbreviation in a scratch copy, Lean checks the proof body of `read_full_spec` with only `propext`, `Classical.choice`, and `Quot.sound`. Transcript and finite-stream refinement remain open for the experimental device. Device implementations in this experiment must honor the existing count and progress contract. Keep the production std adapter's overreport/interruption checks.
4. **Caller buffers.** `crypt_batches`, `copy_bytes` and `read_full` demonstrate extraction of mutable slices. Aeneas threads the updated slice back in the result. A new seal/open API returning a length or detached tag changes the statements needed at the Rust boundary. The proofs must relate the output prefix to spec bytes, establish capacity and unchanged suffix, specify output on error, and track in-place aliasing without overlapping Rust borrows. `ChaChaCrypt`, `ChaChaBatchCrypt`, `ChaChaAead`, the `AeadOK` bridge in `Stream`, and the Vec length/append lemmas are the main sites. Pure ChaCha block, Poly1305, Keccak, KEM, nonce and protocol specs can be reused. A buffer-based stream also touches `StreamIO`, `StreamChunks`, `StreamFile` and `FiniteStream` (I/O journal, authenticated prefix and partial writes). Preserve the Vec-returning entry points and their existing theorems by proving that their allocating wrappers call the new functions with sufficient capacity. Allocation-free AEAD, file format and streaming refinement are outside the release.

## Device and allocation tradeoffs

| Option | API / integration impact | Proof impact | Main risk |
|---|---|---|---|
| Deterministic KEM, generic dispatch, feature CI | Use existing fixed-array APIs with caller-supplied and caller-wiped seeds | Keep canonical extraction, compare reduced definitions | Real firmware stack and seed quality |
| Existing file format with alloc | Existing byte APIs with application-selected allocator | Same Vec-based AEAD and framing proofs | OOM and contiguous RAM, especially near 32-bit capacity limits |
| Device with a small concrete error and allocating buffers | Add a device adapter and preserve the full std error on the host | Specialize error payload and replay journal/finite-stream proofs (read loop tested) | Lost native error detail if codes are mapped poorly |
| Device with an associated error type | Keep HAL/TEE error values. Instantiate for `std::io::Error` and translate at the public adapter | Parameterize `ReadStep`, stream status and journal over the error, specialize existing theorems | More trait dictionary/types in generated terms |
| Allocation-free AEAD and whole-file format | Add in-place chunk + detached tag and checked `*_into` APIs. Keep Vec wrappers | Prove new slice/length invariants, authentication-before-release and allocating wrapper equivalence | Capacity arithmetic, partial output and wiping on late failure |
| Allocation-free streaming, after in-place AEAD and Device | Caller lends a 65,552 B chunk workspace outside the firmware stack | Reuse chunk-spec lemmas and re-establish per-write prefix and failure/flush proofs | A full authenticated chunk is large for small MCUs |
| Entropy integration via getrandom / injected RNG | Optional `rng` enables current wrappers. An additive fallible fill method can borrow a HAL/TEE RNG | Opaque fill contract already models result and post-call bytes. A new trait needs a wrapper refinement | Partial initialization, device startup/health and seed reuse |
| Fixed CPU features / runtime x86 dispatch without std | Fixed-target build flags, or new runtime detection and caching | Retain the call-once closure contract and trust the detector | Illegal instructions if CPU, OS vector state, or TEE permission assumptions fail |
| Reduce KEM stack if required | Caller-owned scratch or generate matrix rows on demand | Reprove affected K-PKE loops and representation equivalence | Speed–RAM tradeoff and secret lifetime in reusable storage |

For a slice API, check output size before writing. For a plaintext of length `n`, encryption needs exactly `1124 + n + 16 * (n / 65536 + 1)` bytes using integer division. Use checked arithmetic and a distinct short-buffer error or a reported required length. Keep `open` authenticate-before-decrypt. On a late whole-file failure wipe the written plaintext prefix and return no usable length, or offer an explicit two-pass authenticated operation. For a forward-only I/O source, withholding an unauthenticated chunk requires staging its plaintext or ciphertext until its tag arrives. Smaller RAM budgets need rereadable/external storage or a different API contract. Reducing the 64 KiB chunk size would change the wire format.

For a fixed x86 target the generic closure compiled with authorized target features avoids a detector. A dynamic `core::arch` version needs CPUID leaf checks, OSXSAVE and XGETBV/XCR0 tests for the relevant AVX and AVX-512 register state, plus synchronization suited to the target. Some TEEs virtualize or restrict these instructions. Keep generic dispatch until the platform can guarantee the vector state and justify the speedup.

The prototype exposes randomness in two ways. A board can fill `d,z` (32 B each), `m` (32 B), the X-Wing private seed (32 B) or `eseed` (64 B) directly using its cryptographic RNG. These seeds need the freshness, independence and secrecy required by the corresponding randomized algorithm. Repeating an encapsulation seed for the same recipient in the file format can repeat the payload key and nonces. Alternatively, enable `rng` with a supported getrandom backend. Version 0.4.3 selects `custom` by target rustflags. The final application defines exactly one `__getrandom_v03_custom` and must fill the entire possibly uninitialized buffer on success. The prototype cross-build covers that selection. A production hardware backend still needs link and health/failure tests. On suitable x86 targets the crate provides `rdrand`, including support for its SGX target. A TEE using a secure service can supply an adapter. A future trait should return fill failures and wipe partially filled seed buffers as the current randomized wrappers do. [getrandom 0.4.3 backend and integration contracts](https://docs.rs/crate/getrandom/0.4.3/source/README.md)

## Embedded timing and memory hygiene

The 32-bit builds handle Rust `u128`. X25519 multiplies 51-bit limbs and Poly1305 widens 64-bit operands into 128-bit products, with shifts and carries for reduction. The table counts *static instructions* in the release assembly of three named functions. Counts within an inlined or unrolled function do not give the dynamic count per operation.

| Compiler / ISA | NTT forward | X25519 ladder function | Poly1305 padded-block loop |
|---|---|---|---|
| Rust 1.96.0, Thumb v7E-M hard float | 3 UMULL | 677 UMULL, 506 UMLAL | 21 UMULL, 18 UMLAL |
| Nightly 2026-11-25, Cortex-M3 soft float | 3 UMULL | 573 UMULL, 756 UMLAL | 21 UMULL, 27 UMLAL |
| Rust 1.96.0, RV32IMAC | 7 MUL, 3 MULHU | 1,371 MUL, 1,146 MULHU | 36 MUL, 39 MULHU |

These builds contain no references to `__multi3`, `__aeabi_lmul` or wide division helpers in these three QUM assembly files. The limb products lower inline. The linked M4 KEM ELF includes EABI memory-copy/clear routines. Their length and address patterns are a separate consideration. For a build that calls a wide-multiply helper, inspect the *resolved helper body* for operand-dependent shortcuts/branches as well as the underlying instructions. Compiler, target CPU, arithmetic implementation and optimization flags can all change this result.

A fourth build, Thumb v6-M with `target-cpu=cortex-m0`, **does call a multiplication helper**. The alloc library assembly has 3 calls to `__aeabi_lmul` in forward NTT, 1,309 in the X25519 function, and 39 in the Poly1305 padded loop. The helper linked into the X-Wing decapsulation ELF uses six MULS, fixed stack offsets, adds/carries and shifts. Its only control transfer is the return. For that helper the instruction and address sequences are operand-independent. Arm specifies a one-cycle or 32-cycle MULS according to the M0 multiplier implementation. The linked `__aeabi_llsl` and `__aeabi_llsr` do branch on the shift count. Timing analysis must also establish which counts are public at each call site. Whole-binary secret-flow analysis for M0 remains open. [Arm Cortex-M0 TRM, multiplier and instruction timings](https://documentation-service.arm.com/static/5e8e294afd977155116a6a5b)

**Cortex-M3 is a concrete timing concern.** Arm specifies a one-cycle low-word MUL and 3–5 cycles for UMULL and 4–7 for UMLAL with operand-dependent early termination. These long multiplies actually occur on secret-derived field/NTT values in the compiled code above. On M4, Arm lists one cycle for UMULL and UMLAL under the manual's instruction timing assumptions. RV32IMAC specifies multiplication functionality. Data-independent execution latency has its own architectural contract, Zkt. The target triple alone establishes no board-level timing guarantee. [Arm Cortex-M3 TRM, table 3-1](https://documentation-service.arm.com/static/5e8e107f88295d1e18d34714) · [Arm Cortex-M4 TRM, table 3-1](https://www.keil.com/dd/docs/datashts/arm/cortex_m4/r0p1/ddi0439c_cortex_m4_r0p1_trm.pdf) · [RISC-V scalar cryptography specification, §31.1.5](https://docs.riscv.org/reference/isa/v20260120/unpriv/scalar-crypto.html)

The Lean proofs establish functional results under their hypotheses. The project's host ctgrind checks exercise branch/address behavior. Neither measures instruction latency, cache/flash stalls, power/EM leakage or interrupts on these devices. A board qualification should inspect the final ELF (including conditional selection, tag comparison and builtins), measure fixed-length classes on the actual core, and record chip revision, firmware, toolchain and memory placement.

Array/slice zeroize and `SecretKey::drop` work without a heap. The allocating wipe covers a Vec's capacity. The caller still owns returned seeds, ML-KEM secret arrays, shared secrets, plaintext, DMA buffers and reused scratch. Copies made by a move, compiler spills, saved exception registers and crash dumps may retain data. A final firmware must supply a panic handler and use an abort strategy. Aborting or losing power can bypass `Drop`. A heap allocation can fail even when a modeled length fits `Usize`. A byte Vec is also limited by `isize::MAX`. The allocation proof abstracts over allocator success. Budget memory or design an explicitly fallible buffer API. The stream's existing fewer-than-2⁶⁴-full-chunks precondition still applies. [zeroize 1.9.2 guarantees and limitations](https://docs.rs/zeroize/1.9.2/zeroize/)

## Reproduction

Run from the repository root. Stable 1.96.0 had both Thumb v7E-M and RV32IMAC target libraries installed. The measurement and M3 probe use the installed nightly's rust-src. The measurement also uses its llvm-tools component, Python 3 and a populated Cargo cache.

```sh
rustup target list --installed
for t in thumbv7em-none-eabihf riscv32imac-unknown-none-elf; do
    cargo build --locked --release --lib --no-default-features --target "$t"
    cargo build --locked --release --lib --no-default-features --features alloc --target "$t"
    cargo rustc --locked --release --lib --no-default-features --features alloc --target "$t" -- --emit=asm
done
cargo tree --locked --no-default-features --target thumbv7em-none-eabihf -e normal,build,features
# Execute the heap-free RV32 code against the repository's draft-11 vectors.
t=riscv32imac-unknown-none-elf
cargo build --locked --lib --release --no-default-features --target "$t"
rlibdir=target/$t/release
rustc --edition 2024 --target "$t" -Copt-level=3 -Cpanic=abort -C link-arg=--entry=_start \
    research/nostd/rv32_vectors.rs --extern qum="$rlibdir/libqum.rlib" \
    -L dependency="$rlibdir/deps" -o "$rlibdir/rv32-vectors"
qemu-riscv32-static "$rlibdir/rv32-vectors"

RUSTFLAGS='--cfg getrandom_backend="custom"' cargo build --locked --release --lib \
    --target thumbv7em-none-eabihf --no-default-features --features alloc,rng

CARGO_TARGET_DIR="$PWD/target/nostd-m3" RUSTFLAGS='-Ctarget-cpu=cortex-m3 -Cpanic=abort' \
    cargo +nightly-2026-11-25 rustc --locked --offline -Zbuild-std=core,alloc --release --lib \
    --target thumbv7m-none-eabi --no-default-features --features alloc -- --emit=asm
./research/nostd/measure.sh

# Inspect the helper actually linked for a Cortex-M0. The manifest is created by measure.sh.
(
    export CARGO_TARGET_DIR="$PWD/target/nostd-m0" RUSTFLAGS='-Ctarget-cpu=cortex-m0 -Cpanic=abort'
    t=thumbv6m-none-eabi
    cargo +nightly-2026-11-25 rustc --locked --offline -Zbuild-std=core,alloc --release --lib \
        --target "$t" --no-default-features --features alloc -- --emit=asm
    cargo +nightly-2026-11-25 rustc --locked --offline -Zbuild-std=core --release --target "$t" \
        --manifest-path target/nostd-measure/Cargo.toml -- -C link-arg=--entry=xw_decaps
    llvm=$(rustc +nightly-2026-11-25 --print sysroot)/lib/rustlib/x86_64-unknown-linux-gnu/bin
    "$llvm/llvm-objdump" -d --disassemble-symbols=__aeabi_lmul,__aeabi_llsl,__aeabi_llsr \
        "$CARGO_TARGET_DIR/$t/release/measure"
)
```

QEMU 6.2.0 Linux-user supplies the RV32 test stack and implements its exit syscall. The executable checks the encoded public key, ciphertext, encapsulated secret and decapsulated secret for every vector.

The measurement writes the ELF files, disassembly, frame records and symbol sizes to `target/nostd-measure/`. Each output line includes the per-operation text size or the frame chain. To inspect the arithmetic above, find `qum-*.s` under each target's release directory and inspect the bodies whose names contain `3ntt3ntt`, `6x255196x25519` and `8poly13056padded`. The two stable builds use LLVM 22.1.2.

```sh
cargo test --locked --release --no-default-features
cargo test --locked --release --no-default-features --features alloc
cargo clippy --locked --all-targets -- -D warnings
cargo clippy --locked --no-default-features --all-targets -- -D warnings
cargo clippy --locked --no-default-features --features alloc --all-targets -- -D warnings

export PATH="$HOME/.elan/bin:$HOME/.cargo/bin:$PATH"
./verify.sh
./research/nostd/extract.sh
```

The release verification record covers default re-extraction, 323 theorem axiom checks, executable specifications, Rust tests, Kani and Memcheck. [Release results](../../VERIFICATION.md#release-qualification)

The host tests cover all 80 ACVP cases, the ML-KEM known answers and implicit rejection, and all three X-Wing draft vectors with the no_std library. The alloc test encrypts an exactly full chunk, checks the file digest against the experiment’s standard-library reference, opens it and rejects a damaged final tag. The research extraction script copies the device experiment under `target/`, cross-builds it, runs its host test, compares each profile’s host and Thumb extractions, elaborates the three models and replays the read proof. It uses the same mathlib and pinned Charon/Aeneas as the default extract. The experiment reports passing Clippy with warnings denied for the default, core, alloc, rng, and alloc+rng host configurations and for both core and alloc on Thumb and RV32. The C and Wasm bindings have separate locked release checks. Physical target execution, board timing, allocator stress and entropy validation remain open.

## Device qualification boundaries

The release builds the deterministic core and allocator-enabled profiles for Thumb and RV32. Board qualification requires stack high-water measurements with real callers and interrupts, entropy and failure-path validation, and review of the final ELF for the actual CPU. Matrix-row generation or caller-owned polynomial workspace are options if KEM stack size limits device use.

Devices with a heap can use the byte format. Generalized streaming devices require preservation of the concrete std error object and the verified prefix and flush contracts. Heap-free file support requires in-place AEAD and caller-buffer refinement, with 65,552 B of full-chunk staging or a different I/O contract. The link and assembly experiments identify substantial RAM requirements and an operand-dependent long multiply on Cortex-M3. They report no discrepancy between the Rust algorithms and executable specifications. [Release target review](../../ctcheck/TARGETS.md)
