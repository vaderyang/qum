# QUM file format v3

This specification defines suite 1 for `QUM\x03` envelopes, QPK public keys and QSK protected seeds. The wire format awaits independent review before freezing. All integers on the wire are unsigned big-endian. All sizes are bytes unless stated otherwise. `U16`, `U32` and `U64` encode integers of the indicated width. `||` concatenates bytes. `D(s)` appends one zero byte to the literal ASCII string. `Z12` is twelve zero bytes. [Design rationale and freeze criteria](FORMAT-v3-DESIGN.md#9-design-rationale-and-freeze-criteria)

| Key ID | Algorithm and role | Public key | Secret seed | Encapsulation or signature |
| --- | --- | ---: | ---: | ---: |
| `0x0001` | X-Wing draft-11, KEM | 1216 | 32 | 1120 |
| `0x0002` | FIPS 203 ML-KEM-1024, KEM | 1568 | 64 | 1568 |
| `0x0101` | FIPS 204 pure ML-DSA-65, signature | 1952 | 32 | 3309 |
| `0x0102` | FIPS 204 pure ML-DSA-87, signature | 2592 | 32 | 4627 |
| `0x0103` | FIPS 205 pure SLH-DSA-SHAKE-128s, signature | 32 | 48 | 7856 |
| `0x0104` | FIPS 205 pure SLH-DSA-SHAKE-192s, signature | 48 | 72 | 16224 |
| `0x0105` | FIPS 205 pure SLH-DSA-SHAKE-256s, signature | 64 | 96 | 29792 |
| `0x0106` | FIPS 204 pure ML-DSA-87 + FIPS 205 pure SLH-DSA-SHAKE-256s, composite signature | 2656 | 128 | 34419 |

Each registry entry fixes its role, algorithm revisions, sizes, canonical encoding and permitted suites or containers. The profiles use X-Wing draft-11 and the August 13, 2024 final publications of FIPS 203, 204 and 205. All entries use QPK v1 and QSK v1 with protection suite `0x0001`. File suite `0x0001` admits KEM IDs in recipient stanzas and signing IDs in the signature field. [FIPS 203](https://doi.org/10.6028/NIST.FIPS.203) · [FIPS 204](https://doi.org/10.6028/NIST.FIPS.204) · [FIPS 205](https://doi.org/10.6028/NIST.FIPS.205)

Key ID `0x0000` is reserved. The signature field uses zero to indicate an unsigned envelope. Key IDs `0x0003–0x00ff` are reserved for future KEMs and `0x0107–0x01ff` for future signatures, including composites. The SHAKE `s` parameter sets prioritize smaller trailers. The faster `f` sets have larger signatures and can be assigned future IDs. Key IDs `0x0100` and `0x0200–0xffff` are unassigned. Zero is reserved in each of the separate file-suite and QSK protection-suite registries.

An unassigned, unsupported, wrong-role or policy-disabled ID rejects the entire envelope, QPK or QSK in which it appears. Check the policy and registered KEM width for every stanza before scanning for the local recipient. The scan can skip a stanza only if its KEM passed those checks and differs from the local key algorithm.

File suite `0x0001` uses SHA3-512 for `H`, full RFC 2104 HMAC-SHA3-512 for `MAC` with a 72-byte block, and RFC 8439 ChaCha20-Poly1305 for `Seal` and `Open`. A sealed field contains the ciphertext followed by its 16-byte tag. `first32` takes the first 32 output bytes. [FIPS 202](https://doi.org/10.6028/NIST.FIPS.202) · [RFC 2104](https://www.rfc-editor.org/rfc/rfc2104.html) · [RFC 8439](https://www.rfc-editor.org/rfc/rfc8439.html)

## Key files

```text
public_file = "QPK\x01" || U16(key_alg) || U16(len(pk)) || pk
fp = H(D("QUM public key fingerprint v1") || public_file)

secret_header = "QSK\x01" || U16(key_alg) || U16(1) || U32(0x13)
                || U32(memory_kib) || U32(passes) || U32(lanes) || salt[16] || nonce[12]
unlock_key = Argon2id(password, salt, memory_kib, passes, lanes, output=32)
secret_file = secret_header || Seal(unlock_key, nonce, D("QUM secret key v1") || secret_header, seed)
```

QPK and QSK have their own version bytes, independent of envelope versioning. Each key ID designates one canonical QPK version and byte encoding for a given key. Fingerprinting uses the entire canonical QPK. The fingerprint is the full 64 bytes, displayed as 128 lowercase hexadecimal digits.

A key file holds one key and ends exactly at its algorithm-defined size. The QSK v1 total is `52 + registered seed width + 16` bytes. The largest QPK and QSK occupy 2664 and 196 bytes. Public key enrollment checks ML-KEM coefficients for canonical encoding. An X-Wing public key also requires a canonical little-endian X25519 coordinate below `2^255 − 19`. X-Wing keeps its draft-11 combiner and exact enrolled public bytes. The ML-KEM-1024 seed is `d || z`. The KEM and signing roles use independent keys. [X-Wing draft-11](https://www.ietf.org/archive/id/draft-connolly-cfrg-xwing-kem-11.html)

| Signing IDs | Raw public key | QSK plaintext seed |
| --- | --- | --- |
| `0x0101`, `0x0102` | FIPS 204 `pkEncode(ρ, t1)` | FIPS 204 `ξ[32]` |
| `0x0103` | `PK.seed[16] \|\| PK.root[16]` | `SK.seed[16] \|\| SK.prf[16] \|\| PK.seed[16]` |
| `0x0104` | `PK.seed[24] \|\| PK.root[24]` | `SK.seed[24] \|\| SK.prf[24] \|\| PK.seed[24]` |
| `0x0105` | `PK.seed[32] \|\| PK.root[32]` | `SK.seed[32] \|\| SK.prf[32] \|\| PK.seed[32]` |
| `0x0106` | `pk_MLDSA87[2592] \|\| pk_SLH256s[64]` | `ξ[32] \|\| SK.seed[32] \|\| SK.prf[32] \|\| PK.seed[32]` |

Generate the component seeds of a composite key independently and dedicate the component keys to the composite profile. Enrollment requires the exact encoded width. Every bit pattern in ML-DSA's `ρ` and packed ten-bit coefficients and in SLH-DSA's `PK.seed` and `PK.root` is canonical. Composite enrollment applies those rules at the fixed 2592-byte split to form one QPK and one fingerprint.

Argon2id uses version 0x13, empty associated data and an empty optional secret. Writers default to 65,536 KiB, 3 passes and 4 lanes. Readers validate the magic, algorithm, protection suite, version, exact file length and all parameters before starting the KDF. Memory must be 65,536 through 262,144 KiB and divisible by four times the lane count. Passes must be 3 through 6 and lanes 1 through 4. The passphrase is 1 through 1024 opaque bytes. Each write draws fresh independent salt and nonce. Authentication precedes seed expansion. [RFC 9106](https://www.rfc-editor.org/rfc/rfc9106.html)

## Header

An envelope is `header || records || signature`. The 174-byte preamble begins the header.

| Offset | Width | Preamble field |
| ---: | ---: | --- |
| 0 | 4 | `QUM\x03` |
| 4 | 2 | File suite |
| 6 | 4 | Exact header length, including its MAC |
| 10 | 2 | Recipient count N, from 1 through 32 |
| 12 | 2 | Signature ID, zero for unsigned |
| 14 | 32 | Fresh random file ID |
| 46 | 64 | Sender fingerprint, all zero for unsigned |
| 110 | 64 | File key commitment |

For each recipient in order, the writer encapsulates exactly once with fresh independent randomness. The KEM produces ciphertext `enc_i` and 32-byte secret `ss_i`. Stanza `i` contains `desc_i || wrapped_key_i`, where `desc_i = U16(kem_i) || U16(len(enc_i)) || enc_i`. Indices begin at zero. Each wrap is 48 bytes. After the last stanza, the sealed audience is `64N + 16` bytes, followed by a 64-byte MAC.

File suite `0x0001` caps the header at 65,536 bytes on read and write. The currently assigned KEM IDs yield headers of 1,490 through 54,142 bytes. A writer checks that every registered ciphertext width fits `U16` and the computed total fits the suite cap before allocating the header. The actual ciphertext widths must equal the registered widths. A reader checks the cap, every enabled ID and width, and the exact total length before decapsulation.

Let `F` be an independent, uniformly random 32-byte file key. The writer computes the following byte strings in order.

```text
key_commitment = H(D("QUM-v3 file key commitment") || U16(file_suite) || file_id || F)
C              = H(D("QUM-v3 header core") || preamble || desc_0 || ... || desc_(N-1))
context_i      = C || U16(i) || U16(kem_i) || fp_i
wrap_key_i     = first32(MAC(ss_i, D("QUM-v3 stanza key") || context_i))
wrapped_key_i  = Seal(wrap_key_i, Z12, D("QUM-v3 stanza aad") || context_i, F)
audience_key   = first32(MAC(F, D("QUM-v3 audience key") || C))
sealed_audience = Seal(audience_key, Z12, D("QUM-v3 audience aad") || C,
                       fp_0 || ... || fp_(N-1))
B              = preamble || stanza_0 || ... || stanza_(N-1) || sealed_audience
header_mac     = MAC(F, D("QUM-v3 header mac") || B)
header         = B || header_mac
header_hash    = H(D("QUM-v3 header hash") || header)
payload_key    = first32(MAC(F, D("QUM-v3 payload key") || header_hash))
```

Using one expanded local key, the reader decapsulates every compatible stanza, computes the entire wrap tag and decrypts all 32 candidate bytes. A KEM error still runs the wrap check and yields an invalid candidate. Private masks select a key and index and count valid wraps. The initial candidate is the all-zero key. The reader checks the MAC and commitment, decrypts the complete audience and scans for duplicate entries and the local fingerprint at the selected index. It accepts exactly one valid wrap with all checks successful. Only that aggregate authentication verdict is released. The audience is ordered, and every fingerprint must be distinct. Writers reject repeated recipients. The public header reveals the recipient count, KEM list and signed sender fingerprint. Every authorized recipient can read the full audience.

## Records, signature and publication

```text
length_i = U32(len(chunk_i))
nonce_i  = 00 00 00 || U64(i) || byte(last_i)
record_i = length_i || Seal(payload_key, nonce_i, header_hash || length_i, chunk_i)
T        = H(D("QUM-v3 payload transcript") || record_0 || ... || record_last)
M        = D("QUM-v3 signed envelope") || header_hash || T
```

A 65536-byte chunk has `last_i = 0`. A chunk of 0 through 65535 bytes is the mandatory final record and has `last_i = 1`. An exact multiple of 65536 ends in an empty record. Indices satisfy `0 ≤ i < 2^24`. A full chunk at the last permitted index fails. Maximum plaintext length is `2^40 − 1` bytes.

Unsigned input ends immediately after the final tag. A signed envelope appends exactly the registered trailer, followed by EOF. Both standalone ML-DSA and standalone SLH-DSA sign `M` with their pure interfaces and the 21-byte ASCII context `QUM-v3 file signature`. Fresh hedging randomness is 32 bytes for ML-DSA and `n` bytes for SLH-DSA. The transcript includes every length, ciphertext byte and tag as received. The signature ID is bound through `header_hash`.

With ID `0x0106` both components sign the same input using their pure interfaces and the ASCII context `QUM-v3 composite signature`. Each component draws independent fresh 32-byte hedging randomness.

```text
composite_message = D("QUM-v3 composite signature") || U16(0x0106) || M
signature         = sig_MLDSA87[4627] || sig_SLH256s[29792]
```

Verification requires a caller-approved signing QPK whose algorithm and full fingerprint match the header. ML-DSA applies FIPS 204 signature decoding and verification, including strictly increasing hint indices within each polynomial, zero unused hint slots and the response norm bound. SLH-DSA uses the exact FIPS 205 width and fixed-width byte-string fields. The composite verifier splits the public key at 2592 bytes and the trailer at 4627 bytes, then requires both component verifications under the single pinned pair before reporting a verified sender or publishing plaintext.

Each staged byte must come from a successfully opened record. A strict reader commits only after successful header authentication, all records, the expected trailer, EOF, sender verification when signed, and a successful staging flush. Any earlier failure discards the private staging. File output uses an exclusive private sibling and atomic no-clobber publication. Standard output also stages privately before copying verified plaintext. A failed stdout write can leave a verified prefix. Process termination can leave a private staging file in its trusted directory. An application may explicitly select per-record publication for unsigned input.

A nonempty sender pin set requires a valid signature under one of those pins, regardless of the explicit signature requirement flag. It rejects all unsigned envelopes, including v2. An explicit signature requirement with an empty pin set is a configuration error and rejects every input. With no pins and no explicit requirement, local version and algorithm policy can admit unsigned input. The default admits unsigned v3. An application that accepts unsigned files must leave the pin set empty for those reads. With an empty pin set, signed input is rejected and unsigned acceptance provides no sender authentication.

A reader dispatches exactly once on the four-byte magic. Local policy sets the minimum version, file suite and stanza KEM allowlists, signature requirement and acceptable signing keys. V2 requires an explicit compatibility policy that accepts unsigned input and permits X-Wing. Each compatibility or trust failure terminates the operation. Existing X-Wing seed and canonical public files can be imported explicitly. [v2 specification](FORMAT.md)

## Interoperability vectors

The binary fixtures and text manifests record test-only seeds, KEM coins, F, file ID, fingerprints, commitment, C, wrap AAD and wrap bytes, MAC, header hash, transcript and either the signature or its SHA3-512 digest. The independent producer uses development-only RustCrypto, Dalek and FIPS 204 implementations. Four signing key vectors record canonical QPK, fingerprints and Argon2id-protected QSK bytes for SLH-DSA and composite profiles. [Reference producer](../tests/format_v3_vectors.rs) · [Signing key vectors](../tests/data/v3/signing-keys.txt) · [Executable Lean checks](../proofs/lean/CheckFormatV3.lean)

| Fixture | Recipients | Signature | Plaintext bytes |
| --- | --- | --- | ---: |
| [x-empty](../tests/data/v3/x-empty.txt) | X-Wing | Unsigned | 0 |
| [k-one](../tests/data/v3/k-one.txt) | ML-KEM-1024 | ML-DSA-65 | 1 |
| [mixed-short](../tests/data/v3/mixed-short.txt) | X-Wing, ML-KEM-1024 | ML-DSA-87 | 65535 |
| [mixed-full](../tests/data/v3/mixed-full.txt) | ML-KEM-1024, X-Wing | Unsigned | 65536 |
| [x-over](../tests/data/v3/x-over.txt) | X-Wing | ML-DSA-65 | 65537 |
| [maximum-audience](../tests/data/v3/maximum-audience.txt) | 32 alternating KEMs | ML-DSA-87 | 131085 |
| [x-slh128s](../tests/data/v3/x-slh128s.txt) | X-Wing | SLH-DSA-SHAKE-128s | 13 |
| [k-composite](../tests/data/v3/k-composite.txt) | ML-KEM-1024 | ML-DSA-87 + SLH-DSA-SHAKE-256s | 33 |
| [duplicate-audience](../tests/data/v3/duplicate-audience.txt) | Three X-Wing stanzas, first two for the same key | Unsigned, rejected | 0 |

Rust and Lean also run the same 33 registry rejection fixtures. They edit the mixed-recipient envelope and valid QPK and QSK framing at the version, suite and algorithm fields. Three edits use unassigned `0x0107` after the assignment of `0x0103`. [Registry edits](../tests/data/v3/registry-rejections.txt)

For the unsigned empty X-Wing fixture, the header occupies 1490 bytes and the final record occupies 20 bytes. The expected SHA3-512 values are shown below. [Complete inputs and outputs](../tests/data/v3/x-empty.txt)

```text
header_hash = ebab462ab1158a516fc2fa37535edd50b893533a9839434e6cc97ea9f009a3c458aab2c88d8240fbed5ccb4c8f8d044ddc6ad6d272e46d1f011b927a74bc411b
T           = 30df4552ba09a70b53a6d957750a1871d2b12f0942a4f0498c9d1885b36bd91ce5247ca73646028a6b14e2a354d52777dd294205d7f336f5418f385788339871
```
