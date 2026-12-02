# QUM v2 file format

The current writer emits v3. Its normative encoding and interoperability fixtures are in the [v3 format specification](FORMAT-v3.md).

This specification defines the binary encodings of QUM v2 encrypted files and
their recipient key files. Offsets start at zero. Lengths are in bytes, `||`
means byte concatenation, and quoted strings encode literal ASCII without a
terminating NUL. The capitalized requirement words have their BCP 14 meanings.
[RFC 2119](https://www.rfc-editor.org/rfc/rfc2119.html), [RFC 8174](https://www.rfc-editor.org/rfc/rfc8174.html)

## Recipient key files

| File | Offset | Length | Contents |
|---|---:|---:|---|
| `.sec` | 0 | 32 | X-Wing decapsulation seed |
| `.pub` | 0 | 1184 | FIPS 203 ML-KEM-768 encapsulation key |
| `.pub` | 1184 | 32 | RFC 7748 X25519 public key |

These are raw byte files of exactly 32 and 1216 bytes. Importers MUST reject
other lengths, including trailing bytes or a newline. The extensions are CLI
conventions. There are no magic bytes, version fields, text armor, or checksums
in these encodings. The entire secret file is unencrypted. A generator MUST
draw the seed uniformly at random from a cryptographically secure source.

To recover the expanded keys, compute `SHAKE256(seed, 96 bytes)` and split the
result into consecutive 32-byte fields `d || z || x`. Use `(d, z)` in FIPS 203
`ML-KEM.KeyGen_internal` for ML-KEM-768 and compute the X25519 public key as
`X25519(x, 9)`, with 9 encoded as the RFC 7748 base point. Concatenate the two
public keys in the order in the table. Encapsulation MUST perform the FIPS 203
ML-KEM encapsulation key check even if a length-only import already succeeded.
[X-Wing draft-11 §§5.1–5.4](https://www.ietf.org/archive/id/draft-connolly-cfrg-xwing-kem-11.html#section-5), [FIPS 203](https://doi.org/10.6028/NIST.FIPS.203), [RFC 7748 §5](https://www.rfc-editor.org/rfc/rfc7748.html#section-5)

## Encrypted file

| Offset | Length | Contents |
|---:|---:|---|
| 0 | 4 | Magic and version, hex `51 55 4d 02` |
| 4 | 1088 | ML-KEM-768 ciphertext |
| 1092 | 32 | X25519 ephemeral public key |
| 1124 | Variable | Consecutive sealed chunks through the end of the file |

The first 1124 bytes are the header. The 1120 bytes after the magic are the
X-Wing encapsulation ciphertext `ct_M || ct_X`. Every file has one recipient
and one or more sealed chunks. The end of the supplied byte stream delimits
the file. There are no stored lengths, chunk counters, or flags.

### Encapsulation and payload inputs

Encapsulate to the recipient public key using X-Wing draft-11. For
`EncapsulateDerand`, the first 32 bytes of the 64-byte `eseed` are the ML-KEM
encapsulation randomness and the remaining 32 bytes are the X25519 ephemeral
scalar input. A production encryptor MUST use fresh, independent, uniformly
random encapsulation bytes for every file and MUST keep them secret. Reuse
with the same recipient repeats the payload key and the stream's nonces.

The X-Wing combiner and the QUM payload derivation use these exact inputs.

```text
XWingLabel = hex(5c 2e 2f 2f 5e 5c)
ss         = SHA3-256(ss_M || ss_X || ct_X || pk_X || XWingLabel)
key        = SHA3-256("QUM-v1 payload key" || ss)
aad        = SHA3-256(header)
```

Here `ss_M` is the ML-KEM shared secret, `ss_X` the X25519 shared value and
`pk_X` the recipient X25519 public key bytes. The payload key, shared secret
and AAD are each 32 bytes. The historical `v1` in the 18-byte key label is
literal in v2. SHA3-256 and SHAKE256 are the FIPS 202 functions.
[X-Wing draft-11 §§5.3–5.5](https://www.ietf.org/archive/id/draft-connolly-cfrg-xwing-kem-11.html#section-5.3), [FIPS 202](https://doi.org/10.6028/NIST.FIPS.202)

### Sealing and opening chunks

An encryptor MUST split plaintext into all available 65536-byte chunks and
then a single final chunk of 0 to 65535 bytes. The final chunk is empty for
empty plaintext and whenever the plaintext length is an exact multiple of
65536. Seal each chunk independently with RFC 8439 ChaCha20-Poly1305 using the
same payload key and the same AAD.
[RFC 8439 §2.8](https://www.rfc-editor.org/rfc/rfc8439.html#section-2.8)

```text
nonce(i, final) = hex(00 00 00) || u64_be(i) || flag
sealed_chunk   = ciphertext || 16-byte Poly1305 tag
```

`i` starts at zero and increases by one after each full chunk. `u64_be(i)`
is exactly eight bytes, most significant first. The last nonce byte is
`00` for every full chunk and `01` for the final chunk. Each nonce is 12
bytes. A full sealed chunk is 65552 bytes and a sealed final chunk is 16
to 65551 bytes, inclusive. Even an empty final chunk has a tag.

A decryptor MUST validate the header and decapsulate it before opening the
payload. It MUST read up to 65552 bytes per chunk, accumulating short reads
until the buffer is full or EOF occurs. A full buffer uses flag `00`, even
if it ends at the last byte in the file. A buffer shorter than 65552 at EOF
MUST use flag `01` and contain at least 16 bytes. Each chunk MUST pass tag
verification at its own counter and flag. Completion requires a verified
short final chunk at EOF. Appended bytes are part of the supplied payload,
so they MUST be included in the framing and authentication checks.

## Failure and plaintext release

The names below correspond to the Rust API error variants and describe the
failure classes for interoperable implementations. The representation of an
error is local to the API.

| Error | Meaning |
|---|---|
| `Format` | EOF before all 1124 header bytes, or an unsupported magic/version |
| `InvalidKey` | Wrong key file length or a key check that causes X-Wing encapsulation or decapsulation to reject |
| `Decryption` | Fewer than 16 bytes left for the final chunk, or any failed chunk authentication |
| `Rng` | The random source could not provide seed or encapsulation bytes |
| `Io` | Stream read, write or flush failed |

For a well-formed key, a wrong recipient, an altered encapsulation ciphertext,
or a damaged, truncated or extended payload generally results in
`Decryption`. ML-KEM ciphertext mismatch uses implicit rejection, so it can
produce a replacement shared secret and fail at chunk authentication. The
X-Wing draft-11 X25519 calculation uses the RFC 7748 input behavior, including
all-zero outputs. A streaming implementation MUST distinguish EOF from read
failure. The Rust adapter retries interrupted reads and propagates other read
failures. Streaming success requires the output flush to succeed.

A streaming decryptor MAY release a chunk as soon as its tag passes. It MUST
release only authenticated bytes, in order. When read and write operations
succeed up to a format or authentication failure, QUM's writer has received
exactly the plaintext of the earlier verified chunks. It receives zero bytes
on a header rejection. I/O failure can leave a partial write or make delivery
uncertain. An authenticated prefix does not establish that the file is
complete. Consumers that require an entire file MUST stage this output and
publish it only after successful completion. The Rust whole-file interface
returns plaintext only after authenticating the entire file.

Authentication covers file integrity under the derived key. Anyone with the
recipient public key can create a valid file, so the format conveys no sender
identity.

## Limits

With a plaintext length `L`, the encrypted file is
`1124 + L + 16 * (floor(L / 65536) + 1)` bytes. The minimum is 1140 bytes.
A valid v2 file MUST have fewer than `2^64` full chunks. Thus
`L < 2^80` and the encrypted payload length (excluding the header) is
less than `2^64 * 65552`. The short final chunk MAY use counter
`2^64 - 1`. Implementations MUST prevent counter wrap. The current Rust
streaming code panics if it tries to advance the counter after processing a
full chunk at `2^64 - 1`. Whole-file APIs are further limited by platform
slice sizes and available memory.

## Versioning and extensions

The version discriminator is the fourth header byte (offset 3), immediately
after ASCII `QUM`.
A v2 reader MUST require `02`, rejecting `01` and other versions with
`Format`. V2 has no extension bytes, algorithm negotiation, or trailing
records. A different layout or cryptographic suite requires its own version
discriminator and specification. Key files have no embedded version, so a
reader must obtain the expected key encoding from its format or API context.
The standalone Rust `qum::mlkem1024` module provides a direct KEM API.
QUM v2 recipients use the X-Wing key and ciphertext layouts above. Pure
ML-KEM-1024 recipients are planned for QUM v3.

## Proofs and test vectors

The Lean specification defines the header constants (`magic`, `headerLen`),
derivation (`keyLabel`, `payloadKey`), nonce (`be64`, `nonce`) and framing
(`sealChunks`, `openChunks`). `encryptFile`, `decryptFile` and `FileError`
specify whole-file results. The streaming proof models authenticated writes
and failures, with finite-stream equivalence within the stated counter bound.
[StreamSpec.lean](../proofs/lean/QumProofs/StreamSpec.lean), [StreamFile.lean](../proofs/lean/QumProofs/StreamFile.lean), [FiniteStream.lean](../proofs/lean/QumProofs/FiniteStream.lean)

The interoperability fixture contains test-only recipient and encapsulation
seeds and the encoded recipient public key as hex. For each `valid` entry,
generate `plaintext_len` bytes, with byte `i` equal to
`(multiplier * i + addend) mod modulus` from `plaintext_pattern`. Concatenate
and hex-decode the strings in `ciphertext_hex` to obtain the entire file.
For each `invalid` entry, select the valid file by `base_plaintext_len`
and apply the indicated `mutation`. `xor` changes one byte (zero-based
`offset`) by `mask`, `truncate` retains the first `length` bytes, and
`append` adds one `byte`. Check the `expected_error` and, for streaming
decryption, the first `authenticated_prefix_len` bytes of the base plaintext.
[format-v2-vectors.json](../tests/data/format-v2-vectors.json)

Run the vectors or explicitly regenerate the checked-in fixture from the
derandomized Rust API with the following commands.

```sh
cargo test --locked --test format_v2_vectors
QUM_UPDATE_FORMAT_V2_VECTORS=1 cargo test --locked --test format_v2_vectors
```
