# FrodoKEM-1344-SHAKE fixtures

`case0.bin` contains one QUM-generated case. In order, the fields are the
112-byte `s || seedSE || z`, 96-byte `u || salt`, 21,520-byte public key,
43,088-byte expanded secret key, 21,696-byte ciphertext and 32-byte shared
secret. Three more 32-byte outputs follow. Each uses an independent XOR of
`0x01` at zero-based byte 21,503 (`c1`), 21,631 (`c2`) or 21,695 (salt).
Both runners read the same file. [Rust](../../frodokem.rs) · [Lean](../../../proofs/lean/CheckFrodokem.lean)

The fixture driver links the salted SHAKE128 matrix reference from the
FrodoKEM team's Microsoft repository at
`e1edeb3af1fae0d5727683bd2f5465280ec2437a`. The reference has an MIT
license. The driver supplies the two fixed RNG draws and verifies the
valid decapsulation before recording the three rejection outputs. The
upstream responses and DRBG sources remain in the external download.
[Reference source](https://github.com/microsoft/PQCrypto-LWEKE/tree/e1edeb3af1fae0d5727683bd2f5465280ec2437a/FrodoKEM)
· [Microsoft license](https://github.com/microsoft/PQCrypto-LWEKE/blob/e1edeb3af1fae0d5727683bd2f5465280ec2437a/LICENSE)

From the repository root, run the following on Linux x86-64. The script
prints the exact compiler invocations and supports `--source PATH` for an
already unpacked copy of the pinned archive.

```sh
./scripts/frodokem-reference.py fixtures
./scripts/frodokem-reference.py qualify
```

The first command rebuilds the fixture and compares its bytes with the
committed file. The second downloads the same revision, verifies the
response-file digest and uses the upstream harness's AES-256 CTR-DRBG to
replay both draws of each of the 100 salted records. It compares all key,
ciphertext and shared-secret fields against QUM, including decapsulation.
The qualification command requires OpenSSL development headers and runs
separately from `verify.sh`.

The qualification uses GCC 11.4.0. With the archive unpacked under `$ref`
and the output directory under `$scratch`, this command builds the driver.

```sh
gcc -std=c11 -O3 -fwrapv -DNIX -D_AMD64_ -D_REFERENCE_ -D_SHAKE128_FOR_A_ \
    -I "$ref/FrodoKEM/src" scripts/frodokem/fixtures.c \
    "$ref/FrodoKEM/src/frodo1344.c" "$ref/FrodoKEM/src/util.c" \
    "$ref/common/sha3/fips202.c" -o "$scratch/fixtures"
```

`-fwrapv` gives signed C integer intermediates defined wraparound before
their reduction to words. The driver reads the seed and coins in one stdin
stream. These bytes come from SHAKE256 of the ASCII strings
`QUM FrodoKEM-1344-SHAKE fixture seed 0` and
`QUM FrodoKEM-1344-SHAKE fixture coins 0`, squeezed to 112 and 96 bytes
respectively. [Fixture and replay commands](../../../scripts/frodokem-reference.py)

| Input or output | SHA-256 |
| --- | --- |
| Pinned source tar.gz fetched from codeload.github.com | `f70a2c66f14780930111e9bcbdfbc2c2ff8fe38ccabaa9afeed014118882e53c` |
| QUM fixture driver source | `4f0c5e8905d0e1dbc0387cb97cf9d301093cb01722d750fe5bb4c5263ecc3214` |
| QUM replay driver source | `5c2da056c377b161692ab064b268b523fa48e9dfea5a8676ecfa4fca868a7b0b` |
| Seed draw | `12f85f0f8683ba0dac0a96835066c4e0755af48a4b92d0177f4a80230a33e951` |
| Coins draw | `bab9b24959ea4d343d9a64a61ab8a496b59168223ac9c3ea1eccd27713afbbfa` |
| `case0.bin` | `3270eac40203e743de46d9ee8f1e130e4a9f49ad07be6e9083c061c4a67cf248` |
| Upstream `PQCkemKAT_43088_shake.rsp` | `05cdb3dad681f448da3b86eaa8404e6555593199b4311b6738fcfabf79f288dd` |
