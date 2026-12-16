# Qualifying the release CLI and standalone probes

On Linux x86-64 use Rust 1.96.0, Python 3.10 or later, GNU binutils, opam, make, a C/C++ compiler, pkg-config, GMP headers, curl, unzip and tar. An existing OCaml 5.3.0 on PATH speeds up installation. Otherwise the installer builds it in the local switch.

```sh
ctcheck/binsec/install.sh
ctcheck/binsec/run.py --out target/binsec-release
ctcheck/binsec/compare.py target/binsec-release/results.json
```

Choose a fresh output directory or omit `--out` to allocate one automatically. The installer verifies SHA-256 on the BINSEC 0.11.3 and unisim_archisec 0.0.14 source distributions and the Linux x86-64 Z3 4.15.4 wheel. It resolves OCaml dependencies against the pinned opam repository snapshot. The GitHub job caches these tools and builds the locked release CLI and the ML-KEM-1024, ML-DSA and FrodoKEM probes in separate target directories. The probes link the corresponding QUM modules through the public APIs. The tagged source tarball prints the literal `Binsec version %VERSION%`. The runner checks its opam package version and records the installed executable digest alongside the literal output. [Tool pins](install.sh) · [Release workflow](../../.github/workflows/ct-release.yml)

The installer keeps the pinned tools in the checkout's ignored `ctcheck/binsec/.work` directory. The runner sets Dune's plugin site and OCaml's library path from that switch so BINSEC can load `checkct` after cache restoration.

Each archive contains all four Rust ELFs, the separately linked detection control, exact Rust compiler invocations, scripts, generated checker inputs, raw transcripts and `results.json`. JSON records the ELF SHA-256 values, rustc commit/LLVM version, target features, codegen flags, script digests, checker and solver identities, entries, expected/reached endpoints, path counts, checks and time. Repeated runs compare coverage and build settings with the committed baseline. The comparison prints binary identities so a differently linked artifact can be traced back to its own run. Elapsed time and absolute load addresses may differ. [Baseline](baseline.json) · [Comparison](compare.py)

## Modeled execution

BINSEC checks architectural control flow and effective addresses in two executions with equal public context. Full leaves use disjoint fixed buffers, an aligned public stack and a synthetic return address. Inline checks start and stop at instruction boundaries in their enclosing production function. Read-only constants come from that ELF. All default-public machine state outside the declared inputs is shared between executions. The v3 scans substitute the private candidate result at the return of `open_candidate`. All other regions execute the instructions between their entry and endpoints directly. [Entry states](regions.py) · [Public/release policy](../POLICY.md)

The runner resolves unique symbols using their Rust names and follows calls from each dispatcher to distinguish specializations. It checks fingerprints of the enclosing machine-code functions before using symbol-relative offsets or assigning register and stack inputs. Fingerprints retain instruction boundaries, opcodes, registers and frame offsets and normalize link displacements. The runner checks both `ct_select` and its caller, `kpke::decaps_internal_for`. Generic, AVX2 and AVX-512 decapsulation all reach the same direct call site after NTT dispatch. Re-audit callers, live registers, stack slots, endpoints and disassembly before changing a fingerprint, model, compiler or codegen baseline. [Layout guards](layout.py)

A completed row requires the expected endpoints on every path, a secure result, all branch and address checks passed, and zero pending paths, discontinued paths or failed assertions. The two finding rows must reach both successors and flag exactly the designated branch. The AVX-512 probe must reproduce the identified decoder stop to count as the known gap. An empty exploration, different stop or tool failure fails the job. The depth limit is 40,000 instructions by default, 200,000 for FrodoKEM to cover the full comparison, and 800,000 for ML-DSA to cover the full transforms and scalar masked scans. The checker time limit is 120 seconds per region. Limits that truncate exploration leave the region unknown.

## Qualified regions

The v3 regions cover the full masked 32-byte selector and two 32-stanza scans. The scanner substitutes secret candidate bytes and a private mask at the fixed-width open boundary. It checks control flow and memory addresses of every actual selection and asserts the exact count of compatible opens.

The baseline uses the QUM 0.10.1 manifest version and has 39 completed regions, two detection controls and the known AVX-512 decoder stop. Two clean locked builds reproduce the four ELF hashes, and both runs pass `compare.py`. The commit field identifies the checkout base. The ELF hashes identify the artifacts qualified from the working sources. Memcheck and the cross-target disassembly inventory cover the marked v3 SLH-DSA signing paths. [QUM 0.9.0 release binary audit](AUDIT-2026-11-30.md) · [Cross-target review](../TARGETS.md)

| ELF | SHA-256 |
|---|---|
| `qum` | `49349daface6b5cdcfe1684d2a4a64a83d29a143c89c5a11d17d452fd0f78623` |
| `binsec_mlkem1024` | `25283b427c5ae493d23498904754a46b461c9a7edf98a0739ce6e3bf4d2f2026` |
| `binsec_mldsa` | `f7e1970ad67bd73a8276ea1d1a7014591b874dd81c3b6b3b8844fc48354f71a4` |
| `binsec_frodokem` | `e167791ec7b0d77f7f175244c653e14a5ccf6e498dd36b8158e42ece61bee0f2` |

The recorded builds use rustc 1.96.0 (`ac68faa20`, LLVM 22.1.2), x86_64-unknown-linux-gnu, opt-level 3, the ordinary Cargo release profile and no extra rustflags. The global target features are fxsr, sse and sse2. The runtime dispatcher defaults to AVX2 on capable hosts and generic code otherwise. AVX-512 selection is test-only. Its function-level NTT specialization remains available to the symbolic probe. Counts are dynamic BINSEC checks passed/attempted. Times are checker seconds in the baseline. Refresh the lockfile and script digests and audit the ELFs and their instruction layouts when rerunning qualification. [Baseline](baseline.json) · [Layout ledger](layouts.json)

| Region | Result | Paths completed | Control | Memory | Seconds |
|---|---|---:|---:|---:|---:|
| keccak | completed | 1 | 25/25 | 2168/2168 | 0.134 |
| ntt-avx2 | completed | 1 | 9/9 | 1320/1320 | 0.099 |
| ntt-avx512 | unknown | 0 | 0/0 | 0/0 | 0.036 |
| tag-prefix | completed | 1 | 0/0 | 8/8 | 0.074 |
| tag-verdict | finding | 2 | 0/1 | 8/8 | 0.129 |
| leaky-control | finding | 2 | 0/1 | 0/0 | 0.057 |
| ct-select | completed | 1 | 18/18 | 285/285 | 0.045 |
| x25519-cswap | completed | 1 | 0/0 | 32/32 | 0.093 |
| x25519-ladder-step | completed | 1 | 0/0 | 914/914 | 0.803 |
| poly1305-avx2 | completed | 1 | 29/29 | 112/112 | 0.164 |
| poly1305-generic | completed | 1 | 28/28 | 88/88 | 0.162 |
| chacha-batch-avx2 | completed | 1 | 28/28 | 5572/5572 | 1.341 |
| chacha-batch-generic | completed | 1 | 540/540 | 6310/6310 | 0.259 |
| ntt-reductions | completed | 1 | 1980/1980 | 4838/4838 | 0.191 |
| compress-1 | completed | 1 | 65/65 | 394/394 | 0.061 |
| compress-4 | completed | 1 | 97/97 | 586/586 | 0.083 |
| compress-10 | completed | 1 | 97/97 | 608/608 | 0.081 |
| ct-select-1024 | completed | 1 | 26/26 | 405/405 | 0.051 |
| compress-5 | completed | 1 | 97/97 | 586/586 | 0.092 |
| compress-11 | completed | 1 | 97/97 | 608/608 | 0.130 |
| mldsa-ntt | completed | 1 | 2567/2567 | 12079/12079 | 0.127 |
| mldsa-ntt-inv | completed | 1 | 3847/3847 | 11533/11533 | 0.132 |
| mldsa-matrix-y | completed | 1 | 1807/1807 | 14336/14336 | 0.104 |
| mldsa-product-s1 | completed | 1 | 258/258 | 1281/1281 | 0.057 |
| mldsa-product-s2 | completed | 1 | 257/257 | 1283/1283 | 0.055 |
| mldsa-product-t0 | completed | 1 | 256/256 | 1280/1280 | 0.052 |
| mldsa-power2round | completed | 1 | 256/256 | 2048/2048 | 0.052 |
| mldsa-highbits-44 | completed | 1 | 64/64 | 268/268 | 0.045 |
| mldsa-highbits-65-87 | completed | 1 | 64/64 | 268/268 | 0.044 |
| mldsa-norm-z | completed | 1 | 256/256 | 1282/1282 | 0.053 |
| mldsa-hints-44 | completed | 1 | 256/256 | 6149/6149 | 1.267 |
| mldsa-hints-65-87 | completed | 1 | 256/256 | 6149/6149 | 1.328 |
| mldsa-verdict-prefix | completed | 1 | 352/352 | 2818/2818 | 0.163 |
| mldsa-ball-44 | completed | 1 | 26872/26872 | 95219/95219 | 4.465 |
| mldsa-ball-65 | completed | 1 | 33272/33272 | 118639/118639 | 5.347 |
| mldsa-ball-87 | completed | 1 | 40081/40081 | 143939/143939 | 6.101 |
| v3-select | completed | 1 | 1/1 | 13/13 | 0.040 |
| v3-scan-xwing | completed | 1 | 290/290 | 1645/1645 | 0.075 |
| v3-scan-mixed | completed | 1 | 210/210 | 1101/1101 | 0.077 |
| frodo-cdf | completed | 1 | 1/1 | 13/13 | 0.057 |
| frodo-row-mac | completed | 1 | 43/43 | 1009/1009 | 0.076 |
| frodo-compare-select | completed | 1 | 673/673 | 24265/24265 | 0.377 |

- **Keccak and ML-KEM NTT.** The full Keccak-f[1600] leaf takes 200 secret bytes. AVX2 NTT-domain multiplication takes two secret 512-byte polynomials. The forward generic NTT covers all seven layers and their inlined reciprocal reductions on a secret 512-byte polynomial. The ML-KEM implementation uses a reciprocal multiply and shift in `div_q` and `modq`.
- **ML-KEM select and codec.** Each checked selector runs from entry through return. The 768 scan reads 17 groups of 64 bytes from each ciphertext. The 1024 scan reads 24 groups of 64 bytes and a 32-byte tail. The received ciphertexts are symbolic public inputs, and both recomputed ciphertexts and candidate keys are secret. The final masks, candidate-key loads and writes of the selected 32 bytes are in scope. The five regions follow the specialized compression calls through all 256 coefficients. Widths 4, 5, 10 and 11 include the preceding addition with both inputs secret. All five include the scratch wipe before compression.
- **FrodoKEM.** The CDF sampler takes a symbolic secret 16-bit draw. The row kernel runs all 1,344 updates with symbolic secret row, accumulator and scalar. The comparison scans all 21,632 received matrix bytes and the two secret reconstructed matrices, and selects between two secret 32-byte keys before returning. The final SHAKE256 and the complete API calls are outside these regions. [Selector entry state](#frodokem-selector-entry-state)
- **X25519.** Two nested prefixes of a single ladder iteration start at the scalar-byte load setup. The public bit index ranges from 0 to 254. The frame, private limbs, swap state and scalar bytes are symbolic secret. The shorter check ends after the two inlined coordinate swaps. The longer includes the field arithmetic and decrement up to the loop-back branch. Final swaps after the loop, inversion, encoding and the full scalar multiplication remain open.
- **Poly1305.** Both regions cover all updates, the length block and finish with arbitrary one-time key, 32 bytes of AAD and 17 ciphertext bytes. The guards trace `aead_open+0x38` and `aead_seal+0x55` to the same scalar tag body. Both regions start at `tag+0x41`, just after the counter-zero ChaCha20 block. The arbitrary one-time key occupies `rsp+0x90`, the output pointer is in `rsp+0x38`, the AAD pointer and its length are in `rsp+0x48` and `r12`, and the ciphertext pointer and its length are in `rsp+0x40` and `rsp+0x110`. The `poly1305-generic` region stops at `tag+0x5b8` after the result and accumulator wipes. The `poly1305-avx2` region follows the same scalar code through the one-time-key wipe and return. It asserts that the entire 64-byte key slot is zero at `tag+0x5f1`. Other length schedules remain open.
- **ChaCha20.** Each inlined region starts after allocation, copying and scratch zeroing, with a secret 64-byte base state and 1024 secret message bytes. It covers initialization, ten double rounds and XOR serialization for one full batch. Allocation, partial batches, tails and composition with tag generation remain open.
- **AEAD release and control.** The comparison starts with a secret computed tag and symbolic public received tag. At the release instruction it asserts ZF equals equality of both entire 128-bit operands. Including the branch with the verdict still secret must produce exactly one finding. The separate deliberately leaky assembly function must also trigger a control-flow finding. Inverting the equality assertion in a scratch run produced one failed assertion. Cutting Keccak at depth five produced one discontinued path. Changing the control's test operand triggered a layout rejection.
- **ML-DSA.** The probe checks the two full transforms, the seven-column matrix product row and the products with `s1_hat`, `s2_hat` and `t0_hat`, including the shift-and-mask folds modulo 8380417. It checks one full Power2Round row in key generation and one full HighBits row for each `gamma2` in signing. The `z` norm and fused LowBits, residual norm and MakeHint loops process all 256 coefficients of a row. The attempt-verdict prefix checks the accumulated norm, hint weight and sampler predicates before release. SampleInBall covers every scan and insertion for each supported `tau`, starting at the secret SHAKE output and ending after the byte wipe. Full signing and microarchitectural timing remain open. [Signing entry states and endpoints](#ml-dsa-signing-entry-states)
- **v3 lookup.** The full selector uses two symbolic secret keys and an arbitrary secret byte mask. The two scanner regions execute the production iteration, compatibility check, selector, index and count updates, and candidate wipes. They model independent secret primitive outputs for each of 32 or 16 compatible opens and assert that call count at return. [Entry states](regions.py)
- **AVX-512.** The NTT probe stops at an uninterpreted EVEX `vmovups [rdi+0x1c0],zmm0` at entry `+0x4`. It completes zero paths. The AVX-512 NTT and ChaCha20 paths remain outside completed BINSEC coverage. Full KEM/stream paths, alternate layouts, other targets and microarchitectural timing are outside this ledger. The dedicated-host timing screen runs separately. [Statistical screen](../dudect/README.md)

### ML-DSA signing entry states

The inline regions use offsets from `qum::mldsa::sign_core` and halt before the endpoint instruction. Each polynomial occupies 1,024 bytes. The products write one full row of reduced coefficients and stop at the loop exit before the corresponding inverse transform. HighBits stops at the next row test. The response norm and hint regions stop at the next row's index update. [Executable models](regions.py)

| Region | Entry → endpoint | Secret inputs | Public entry state |
|---|---|---|---|
| `mldsa-product-s1` | `+0x2412 → +0x24ce` | Challenge at `rsp+0x9f0` and `s1_hat` at `rsp+0x9638` | Column count 7 at `rsp+0x28` and response base `rbp=rsp+0xdf0`. |
| `mldsa-product-s2` | `+0x25b0 → +0x2657` | Challenge at `rsp+0x9f0` and `s2_hat` at `rsp+0xb638` | Row index `rcx=0`, `rbp=rsp+0xb638`, hint output base `r13=rsp+0x2df0` and `w` base `rax=rsp+0x3638`. |
| `mldsa-product-t0` | `+0x266c → +0x26f7` | Challenge at `rsp+0x9f0` and `t0_hat` at `rsp+0xd638` | `r12=rsp+0xd638`. |
| `mldsa-highbits-44`, `mldsa-highbits-65-87` | `+0x1531 → +0x15eb` | `w` at `rsp+0x3638` | Input and output shifts at `rsp+0x80/+0xc0` and four lanes each of `2*gamma2`, reciprocal and `gamma2-1` at `rsp+0x90/+0xa0/+0xb0`. |
| `mldsa-norm-z` | `+0x24db → +0x2553` | `y` at `rbx=rsp+0xdf0`, `cs1` at `rsp+0x5f0` and accumulated norm flags in `r14d` | Response base in `rbx` and symbolic norm bounds at `rsp+0xec/+0xe8`. |
| `mldsa-hints-44`, `mldsa-hints-65-87` | `+0x270f → +0x28ac` | `w`, `cs2` and `ct0` at `rsp+0x3638/+0x5f0/+0x1f0`, hint weight in `rbx` and accumulated norm flags in `r14d` | `r12d=q`. The hint and `w` row pointers are at `rsp+0x30/+0x40`. Input shift, reciprocal, output shift, `2*gamma2` and `gamma2-1` are at `rsp+0xe4/+0x78/+0x10/+0xe0/+0x110`. Symbolic LowBits norm bounds are at `rsp+0x5c/+0x70`, and `gamma2` and `q-gamma2` are at `rsp+0xd8/+0x68`. |
| `mldsa-verdict-prefix` | `+0x28f4 → +0x2de7` | Hint weight in `rbx`, norm flags in `r14d` and 0/1 sampler result at `rsp+0x1f` | Symbolic `omega` at `rsp+0xf8`. |

The HighBits and hint models use the values selected before the signing loop from public `gamma2`. The input shift, reciprocal and output shift are `(11, 2819, 18)` for 44 and `(9, 32801, 25)` for 65 and 87. The shared SSE2 HighBits loop processes four coefficients at a time, masks the wrap at `q-1` using ELF read-only data, and writes all 256 outputs. The scalar hint loop uses the same reciprocal arithmetic for LowBits and the two HighBits calculations that produce each MakeHint byte. It accumulates both residual norm tests and every hint byte's contribution to the weight. [Decomposition and hint arithmetic](../../src/mldsa/arith.rs) · [Signing loop](../../src/mldsa.rs)

The verdict region folds `weight > omega` into the norm accumulator and wipes `ct0`, `cs1/cs2` scratch, the challenge and all eight `w` rows. It asserts at the first release branch that ZF equals sampler exhaustion and that the norm accumulator is zero exactly when the norms pass and the hint weight is at most `omega`. [Public inputs and releases](../POLICY.md)

### FrodoKEM selector entry state

`qum::frodokem::decaps_internal+0x38e` calls `qum::frodokem::select_key` directly. The caller passes its stack output in `rdi` and the received ciphertext in `rsi`. It passes the reconstructed matrices in `rdx` (workspace at `r14+0x5400`) and `rcx` (stack at `rsp+0xc0`), and the candidate and fallback keys in `r8` and `r9`. The caller's fingerprint includes its `Ok(())` return tag in `eax` at `+0xae8`. [Caller and selector](../../src/frodokem.rs) · [Layout guard](layout.py)

The leaf starts at `select_key+0x0` and runs through the `ret` at `+0x124e` to the synthetic return at `0x900000`. It takes fixed, disjoint pointers and 21,632 symbolic public received matrix bytes. The reconstructed matrices (21,504 and 128 bytes) and both 32-byte keys are independently symbolic secret. The comparison reduces the full difference to a private mask and uses it to write the complete selected key. [Executable model](regions.py)
