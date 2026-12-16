# Fuzzing QUM

The five cargo-fuzz targets under `fuzz/` call the core Rust APIs. The separate bindings repository runs its own C and JavaScript integration tests. [QUM bindings](https://github.com/vaderyang/qum-bindings)

The file targets compare streaming and finite decryption for v2 and v3. The KEM targets exercise parsing and key validation. A panic, sanitizer finding, or failed assertion fails a run.

## QUM v3

The `format_v3` target bounds input at 256 KiB. It feeds the same bytes to QPK, QSK cost and concatenated-recipient parsers, then compares fragmented staged decryption with the finite API. Deterministically generated unsigned envelopes use an empty sender-pin set. Signed envelopes pin the sender and exercise ML-DSA-65 and the four SLH-DSA or composite signature widths. Intact files must recover the known plaintext. A changed, truncated or extended signature trailer must be rejected. In the separate comparison, successful calls must agree on every plaintext byte and the sender, and rejected calls must discard staging and publish zero bytes. [Harness](fuzz/fuzz_targets/format_v3.rs) · [Interoperability files](tests/data/v3)

```sh
cargo +nightly-2026-11-25 fuzz run format_v3 -- -runs=256
```

## QUM v2 file comparisons

Both targets use a fixed recipient derived from the public test seed `[7; 32]`. The first input byte counts the following read-schedule bytes, up to the number available. The remaining bytes are the payload. A zero count lets the fuzzer supply any payload verbatim. The reader cycles through the schedule. Values 1–254 cap a read at the square of the value in bytes. Zero allows the entire requested read. A value of 255 returns `Interrupted` once, then allows the entire read on retry. An empty schedule always allows the entire read. A `Vec<u8>` captures the output. Permanent I/O failures and short writes are outside these comparisons.

- **encrypt** supplies the same plaintext, public key and fixed encapsulation coins `[9; 64]` to both implementations. Both must succeed and the complete ciphertexts must match byte for byte, including the final tag. A `#[cfg(fuzzing)]` entry point calls the deterministic I/O loop that `stream::encrypt` uses after obtaining its coins.
- **decrypt** gives the same file bytes to `stream::decrypt` and `decrypt_bytes`. Both must accept with identical plaintext or reject with the same error variant. On failure, the stream may already have emitted a prefix. Its length must be a multiple of 64 KiB. For a nonempty prefix, the harness takes the original header and one original ciphertext chunk per emitted chunk. It authenticates an empty final chunk at the next counter using the header's decapsulated key, then requires `decrypt_bytes` to accept this completed file and return exactly the emitted bytes. This checks which bytes were released. Returning an empty prefix on error is allowed.

## KEM comparisons

The first input byte selects public-key processing (even) or secret-key processing (odd). Fixed-width fields are taken in order and padded with zeros if short. The X-Wing key parsers receive slices of the actual remaining length.

- **mlkem** checks `encaps_internal(ek, m)` against an independent unpacking of the two 12-bit coefficients in each three-byte group of the key. Encapsulation must succeed exactly when all coefficients are below 3329. For `decaps(dk, ct)`, acceptance must agree with the SHA3-256 hash check on the public key embedded in `dk`. When bit 1 of the odd selector is set, the harness first writes the correct hash into the key so mutations can reach decapsulation. The other odd selectors preserve the supplied hash. Both operations must return `InvalidKey` on a failed key check.
- **xwing** takes 64 bytes of encapsulation coins or 1120 bytes of ciphertext, followed by the key bytes. Public-key parsing must accept exactly 1216 bytes and secret-key parsing exactly 32 bytes. Other lengths must yield `InvalidKey`. Accepted keys must re-encode byte for byte. Encapsulation with a parsed public key must succeed exactly when its ML-KEM coefficients pass the same independent bounds check, and otherwise return `InvalidKey`. Decapsulation with a parsed secret seed must succeed for any fixed-width ciphertext. For each successful encapsulation the harness checks the ephemeral public key with x25519-dalek. It recomputes the combiner using QUM's ML-KEM shared secret, Dalek's DH output, and RustCrypto SHA3-256 and checks all 32 shared-secret bytes.

## Reproducing the campaign

To compile all five targets with the locked dependencies, run `(cd fuzz && cargo build --locked)`. The package-local Cargo configuration enables the deterministic stream entry point for this build.

From the repository root, use Rust nightly 2026-11-25 and cargo-fuzz 0.13.2. The default cargo-fuzz build on x86_64 Linux enables AddressSanitizer, debug assertions and overflow checks.

```sh
cargo +nightly-2026-11-25 install cargo-fuzz --version 0.13.2 --locked
cargo +nightly-2026-11-25 fuzz build
```

Six compact inputs are checked in under `fuzz/corpus/`, one short file case per stream target and one input for each KEM operation. LibFuzzer's per-target corpus merge retained all six (8,350 bytes total). The generator reproduces these and adds empty, exact 64 KiB, and two-full-chunk cases. One decrypt fixture has two authentic full chunks and a corrupted final tag. A source-coverage replay of the five decrypt fixtures confirms execution of the prefix check and retry on interrupted reads.

The following Bash commands start from a fresh corpus directory. The three workers for each target share discoveries. Each worker has a 15-minute time budget and a 1 GiB RSS limit.

```bash
set -e
mkdir -p target
run_dir=$(mktemp -d target/fuzz-run-XXXXXX)
cargo run --locked --release --manifest-path fuzz/Cargo.toml --example seed -- "$run_dir/corpus"

pids=()
for target_name in decrypt encrypt mlkem xwing; do
    case "$target_name" in
        decrypt|encrypt) limit=200000 ;;
        mlkem) limit=3489 ;;
        xwing) limit=1600 ;;
    esac
    for seed in 1 2 3; do
        cargo +nightly-2026-11-25 fuzz run "$target_name" "$run_dir/corpus/$target_name" -- \
            -seed="$seed" -max_len="$limit" -max_total_time=900 -timeout=15 \
            -rss_limit_mb=1024 -print_final_stats=1 > "$run_dir/$target_name-$seed.log" 2>&1 &
        pids+=("$!")
    done
done
status=0
for pid in "${pids[@]}"; do wait "$pid" || status=1; done
test "$status" -eq 0
```

## Results on 2026-11-29

All 12 workers exited successfully after 901 seconds of fuzzing each. Across **18,508,672 executions**, the four targets reported **zero failures** (panics, comparison failures, sanitizer findings or timeouts). The highest peak RSS reported by any worker was 436 MiB.

| Target | Executions, 3 workers | Final cov | Final ft | Live corpus inputs by worker (seeds 1 / 2 / 3) | Shared corpus (files / bytes) | After merge (files / bytes) |
|---|---:|---:|---:|---|---:|---:|
| decrypt | 887,711 | 1,191 | 2,520 | 60 / 60 / 63 | 519 / 2,701,295 | 74 / 1,072,160 |
| encrypt | 451,857 | 1,373 | 2,300 | 60 / 55 / 58 | 275 / 6,181,721 | 72 / 1,469,408 |
| mlkem | 9,960,019 | 698 | 819 | 130 / 133 / 129 | 1,028 / 1,068,910 | 132 / 139,571 |
| xwing | 7,209,085 | 1,812 | 2,033 | 109 / 109 / 109 | 217 / 224,712 | 103 / 125,422 |

`cov` counts covered libFuzzer edges and `ft` counts feedback features across the instrumented binary, including the harness and dependencies. All three workers for each target reported the same final `cov` and `ft`. The shared corpus was counted on disk after all workers exited. The last column gives the size after a separate libFuzzer `-merge=1` into an empty directory. Parallel workers exchange inputs during the run, so repeated campaigns with the same seeds can produce different counts.
