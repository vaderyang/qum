# Timing screen on a dedicated x86-64 Linux host

From the repository root, reserve a physical core and run, for example,

```sh
taskset -c 24 ctcheck/dudect/run.sh generic avx2 avx512
taskset -c 24 ctcheck/dudect/run.sh --mlkem-only generic avx2
```

Choose a core and supported backends on the host. With no arguments the script selects every backend the host supports. `--mlkem-only` runs encapsulation and decapsulation for both parameter sets with the leak-detection control. `--mlkem1024-only` runs the two 1024 APIs with the same control. Each API/backend gets a fresh process. QUM confirms the dispatch selection at startup. X25519 uses scalar code on all three. Use the same core, frequency policy and workload isolation for comparisons. Each run creates a fresh directory under `.work` with a complete copy of `src/`, the executable, timing logs, compiler version and measurement binary hash. Runs share the checksum-pinned dudect header.

dudect randomly interleaves fixed and random classes, up to six batches of 40,000 calls each. Upstream discards the first batch for warm-up. A control whose loop count depends on an input byte must cross the upstream threshold (absolute Welch statistic 10). The script returns nonzero if a control misses or any real operation crosses. Repeat and investigate crossings on an isolated machine. A quiet result bounds the screen's sensitivity for these classes and sample count.

| Timed operation | Classes and public context |
|---|---|
| ML-KEM-768 and ML-KEM-1024 `encaps_internal`, X-Wing `encapsulate_derand` | Fixed recipient key. All-zero versus random 32-byte message or 64-byte coins. |
| ML-KEM-768 and ML-KEM-1024 `decaps`, X-Wing `decapsulate` | Fixed received ciphertext, ek, stored hash and recipient public coordinate. One class uses the corresponding key. The other XORs a random 64-byte mask into private polynomial bytes and rejection seed, and perturbs the X-Wing scalar. This exercises secret-dependent selection in the full call. X-Wing's second class uses synthetic expanded private fields, since the constructor ordinarily derives the public fields from the seed. |
| ChaCha20-Poly1305 `aead_open` | Fixed 1024 ciphertext bytes, nonce and AAD. Fixed versus random key. Prepare the matching tag for each trial outside the timer. The valid stratum uses it unchanged. In `open-invalid`, the fixed-key class flips bit 0 of tag byte 15 and the random-key class flips bit 7 of tag byte 0. Both classes reject, and an early-exit comparison would examine different numbers of tag bytes. |
| `x25519` | Fixed public u coordinate, fixed versus random scalar. |

Preparation precedes each batch. Timed decapsulation looks up its precomputed expanded key by trial number in both classes. The harness consumes whole outputs with `black_box`. The measurement crate copies the production function bodies and adds accessors for private primitives and fixtures inside its ignored build directory. Its test dispatcher uses `qum_simd_test`. The archived BINSEC ELF is built independently with the normal dispatcher. The timing screen runs manually, outside shared-runner CI. [Marking policy](../POLICY.md)
