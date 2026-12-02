# QUM file format v3 design

## Summary

V3 suite 1 uses an independent 32-byte file key for up to 32 recipients. A separate encapsulation and wrap protect that key for each X-Wing draft-11 or ML-KEM-1024 recipient. The header MAC covers every stanza and the sealed audience. The public header exposes the count and algorithms. Recipient fingerprints stay inside the sealed audience. The reader scans every compatible stanza before deciding whether exactly one wrap matches.

The payload uses 64 KiB ChaCha20-Poly1305 STREAM chunks with explicit lengths. Optional ML-DSA, SLH-DSA or composite signatures bind the full header and all ciphertext records to a trusted sender key. The signed reader publishes plaintext after all records, the signature and EOF verify. An explicit unsigned compatibility policy can admit v2.

QSK uses Argon2id and ChaCha20-Poly1305 to protect the seed. Readers check parameter limits before unlocking. Canonical QPKs identify the key algorithm and support full SHA3-512 fingerprints. The suite awaits independent review before its wire format is frozen. [Normative format and vectors](FORMAT-v3.md) · [Composition rationale](FORMAT-v3-AGILITY.md#signatures)

## 1. Algorithm registry

QUM v2 uses `QUM\x02` and one 1,120-byte X-Wing ciphertext. EOF determines the short final STREAM chunk. The v2 stream driver can deliver AEAD-verified plaintext before it knows whether EOF and all tags are valid. The v3 header and explicit record lengths make room for multiple recipients and a signature trailer. [v2 file implementation](../src/format.rs) · [stream driver](../src/stream_core.rs) · [Lean STREAM spec](../proofs/lean/QumProofs/StreamSpec.lean) · [audit guide](../AUDIT.md)

Each ID is a QUM-local unsigned 16-bit value. The key algorithm registry is shared by the key containers, recipient stanzas and signature field. Each field accepts only the IDs designated for its purpose. `0x0000` is reserved except in the signature field, where it means unsigned.

| Key algorithm ID | Purpose and encoding | Public key bytes | Secret seed bytes | Ciphertext or signature bytes |
| --- | --- | ---: | ---: | ---: |
| `0x0001` | KEM, X-Wing draft-11. `pk_M \|\| pk_X` and `ct_M \|\| ct_X` | 1,216 | 32 | 1,120 |
| `0x0002` | KEM, FIPS 203 ML-KEM-1024. `k = 4`, `η₁ = η₂ = 2`, `dᵤ = 11`, `dᵥ = 5` | 1,568 | 64 | 1,568 |
| `0x0101` | Signature, FIPS 204 pure ML-DSA-65 | 1,952 | 32 | 3,309 |
| `0x0102` | Signature, FIPS 204 pure ML-DSA-87 | 2,592 | 32 | 4,627 |
| `0x0103` | Signature, FIPS 205 pure SLH-DSA-SHAKE-128s | 32 | 48 | 7,856 |
| `0x0104` | Signature, FIPS 205 pure SLH-DSA-SHAKE-192s | 48 | 72 | 16,224 |
| `0x0105` | Signature, FIPS 205 pure SLH-DSA-SHAKE-256s | 64 | 96 | 29,792 |
| `0x0106` | Signature, ML-DSA-87 AND SLH-DSA-SHAKE-256s | 2,656 | 128 | 34,419 |

Both KEMs return 32-byte shared secrets. X-Wing uses the draft-11 §5 combiner, key expansion, encodings and decapsulation behavior. Pure ML-KEM-1024 uses FIPS 203 input checks and implicit rejection. The encoder selects each KEM from the authenticated recipient public key it was given and uses independent encapsulation randomness for each stanza. Independent review before the freeze includes applicable FIPS 203 and 204 errata. [X-Wing draft-11](https://www.ietf.org/archive/id/draft-connolly-cfrg-xwing-kem-11.html#section-5) · [FIPS 203](https://csrc.nist.gov/pubs/fips/203/final) · [FIPS 204](https://csrc.nist.gov/pubs/fips/204/final)

The separate file suite ID `0x0001` selects the entire symmetric construction below, including hash, MAC, key derivation, wrap, record framing and AEAD. New KEM, signing, file suite and key protection suite IDs specify exact algorithms, versions, encodings, widths, contexts, failure behavior and limits. IDs are immutable. Assign a new ID if an algorithm revision changes wire or cryptographic semantics. Assign a new format version if the dispatch or framing grammar changes incompatibly. Readers reject unknown or disabled IDs, including IDs in other recipients' stanzas. Deploy readers before writers, keep read and write allowlists independent, and use authenticated inventory of versions and keys to plan rotation and retirement. This gives applications an upgrade path and control over allowed algorithms, consistent with Singapore's crypto-agility guidance. [CSA migration advisory, §6](https://www.csa.gov.sg/alerts-and-advisories/advisories/advisory-on-quantum-safe-migration-for-organisations/) · [MAS 2024 advisory, ¶3](https://www.mas.gov.sg/-/media/mas-media-library/regulation/circulars/trpd/mas-quantum-advisory/mas-quantum-advisory.pdf) · [MAS November 2026 consultation](https://www.mas.gov.sg/publications/consultations/2026/consultation-paper-on-quantum-safe-migration-guidance-and-timelines-for-the-financial-sector)

CNSA 2.0 lists ML-KEM-1024 and ML-DSA-87 for the corresponding asymmetric roles. A deployment that needs end-to-end CNSA 2.0 compliance would need a separate profile for the required AES-256 and SHA-384 or SHA-512 algorithms, along with applicable validation. Suite `0x0001` uses ChaCha20-Poly1305 and SHA-3. [NSA CNSA 2.0 FAQ](https://www.nsa.gov/Portals/75/documents/CNSA%20Suite%20documents%2009-2026/CSI_CNSA_2.0_FAQ_.pdf)

## 2. File header and recipient lookup

Multi-byte wire integers are unsigned and big-endian. `U16`, `U32` and `U64` encode the indicated bit width. `||` concatenates bytes, `Z12` is 12 zero bytes, and `D(text)` is the exact ASCII text followed by `00` hex. `H` is SHA3-512 with a 64-byte output. `MAC` is RFC 2104 HMAC with SHA3-512, a 72-byte block and a full 64-byte output. `first32` takes the first 32 bytes. `Seal(key, nonce, aad, plaintext)` is RFC 8439 ChaCha20-Poly1305 with a 32-byte key, 12-byte nonce and a 16-byte tag appended to the ciphertext. `Open` takes the same inputs with the sealed value in place of plaintext. Lengths below are in bytes. [FIPS 202](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf) · [RFC 2104, §2](https://www.rfc-editor.org/rfc/rfc2104.html#section-2) · [NIST HMAC-SHA3-512 example](https://csrc.nist.gov/csrc/media/projects/cryptographic-standards-and-guidelines/documents/examples/hmac_sha3-512.pdf) · [RFC 8439, §2.8](https://www.rfc-editor.org/rfc/rfc8439.html#section-2.8)

### 2.1 Wire layout

The file is `header || records || signature`, with a zero-length signature field for unsigned files. The header is `preamble || stanzas || sealed_audience || header_mac` in that order.

| Part | Ordered fields | Size and constraints |
| --- | --- | --- |
| Preamble | `QUM\x03`, `U16(file_suite)`, `U32(header_len)`, `U16(N)`, `U16(sig_alg)`, `file_id[32]`, `sender_fp[64]`, `key_commitment[64]` | 174 bytes. `header_len` includes the preamble and MAC. `1 ≤ N ≤ 32`. `sender_fp` is all zero when `sig_alg = 0`. |
| Stanza `i` | `U16(kem_i)`, `U16(len(enc_i))`, `enc_i`, `wrapped_key_i[48]` | 1,172 bytes for X-Wing and 1,620 for ML-KEM-1024. Index `i` is implicit and starts at zero. The first three fields are the stanza descriptor `desc_i`. |
| Sealed audience | AEAD of ordered recipient fingerprints | `64N + 16` bytes. Entry `i` identifies the key used for stanza `i` in the same order. Duplicate fingerprints are forbidden. |
| Header MAC | `header_mac[64]` | Covers every preceding header byte. |

The registered KEM IDs yield suite-`0x0001` headers from 1,490 to 54,142 bytes. Both reader and writer enforce the suite's 65,536-byte header limit and compute the exact length `174 + Σ(4 + len(enc_i) + 48) + 64N + 16 + 64`. Reject a short read ending at EOF, unknown ID, length mismatch or out-of-range count before decapsulation. Use bounded storage and checked offset arithmetic. A valid stanza length comes from its KEM ID and fits `U16`. Count and algorithm sequence are public. The ordered stanza list has one encoding and cryptography uses the received bytes directly.

### 2.2 Key schedule and authentication

Generate `F` (the file key) and `file_id` as two independent 32-byte CSPRNG values for every new envelope. Encapsulate once to each recipient's validated public key and let `ss_i` and `enc_i` be the resulting secret and ciphertext. `fp_i` is the full public key fingerprint from §5. Compute the total header length from the selected key types. The writer computes the header in the order below. Every `preamble` includes the resulting `key_commitment`.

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

The core digest commits to every KEM ciphertext, algorithm, position, the file identifier and the signature metadata before any file key is wrapped. Each wrap also binds the recipient's fingerprint, so the protocol supplies public-key and ciphertext binding inputs explicitly. The header MAC covers all stanzas and the encrypted audience. Stripping or transplanting a stanza changes authenticated input. Under the collision resistance assumption, the explicit key commitment ties a fixed header to one file key. The public commitment permits testing a guess at `F`, which is always 32 fresh random bytes. Each fixed-nonce AEAD key is used once, relying on fresh secrets, distinct labels and per-stanza context. The HMAC derivations start from high-entropy file or KEM keys and rely on HMAC behaving as a PRF. Wipe intermediate secrets on success and failure. RNG failure aborts the operation. [X-Wing draft-11, §6](https://www.ietf.org/archive/id/draft-connolly-cfrg-xwing-kem-11.html#section-6)

### 2.3 Constant-work lookup and metadata

Given one prevalidated, expanded recipient key, scan all stanzas of that key's algorithm. For each compatible stanza, always decapsulate, derive the wrap key, compute and compare the full AEAD tag, and decrypt all 32 candidate bytes into private scratch. Use masked selection to accumulate a candidate file key and index and count valid wraps. The ordinary `aead_open` authenticates before deciding whether to run ChaCha20. The v3 scan uses a fixed-size open that returns a private validity mask and performs the same work for both tag outcomes. For known KEMs with properly generated local keys, fixed-width ciphertexts go through decapsulation, including implicit rejection. Any decapsulation error contributes a zero validity mask and still runs the wrap check. [Current AEAD open](../src/chacha.rs) · [FIPS 203, §7.3](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf)

Using the selected candidate, or a dummy zero key when none was selected, compute the header MAC and key commitment and attempt the fixed-length audience open with a private validity mask. Scan the audience with masked equality to find the fingerprint at the matched index and detect duplicates without exiting early. Accept only if exactly one wrap verifies, the MAC and commitment match, and the audience opens with distinct entries and the local fingerprint at that index. Expose only the aggregate header authentication verdict. On success derive the payload key, then wipe all candidate key material on both paths. Branches on parse errors and allowed public KEM IDs can occur before the scan. For a fixed public header shape and local key algorithm, the schedule and addresses of the lookup are independent of the match position and verdict until that aggregate check. Its KEM cost is one decapsulation per compatible stanza, capped at 32. Success and failure of the complete decryption operation are observable.

Suite 1 omits public key hints. An unhashed, truncated or publicly salted fingerprint hint would speed selection at the cost of allowing an observer with candidate public keys to test for membership. A hint derived from the KEM secret would still require decapsulation. The wire reveals count, KEM mix, signature presence, sender fingerprint when signed, and file length. An authorized recipient can read the complete audience. Stronger recipient anonymity requires a key-privacy analysis of each KEM and the composition, plus a threat model for metadata and observation of the decryptor. The absence of public hints only removes direct fingerprint disclosure.

## 3. STREAM records, signatures and release

### 3.1 Record framing

Chunk size is 65,536 bytes. A full chunk has `len_i = 65536` and `last_i = 0`. A length `0..65535` gives the mandatory final chunk and `last_i = 1`. Exact multiples of the chunk size end with an empty final chunk, including a file with no plaintext. The reader rejects all other lengths, incomplete records, a full chunk at the final allowed index, and any bytes after the expected trailer. Indices start at zero. The suite limit is `i < 2^24` (up to `2^40 − 1` plaintext bytes). Aggregate AEAD usage and deployment bounds require independent review before the freeze.

```text
nonce_i  = 00 00 00 || U64(i) || byte(last_i)
length_i = U32(len_i)
record_i = length_i || Seal(payload_key, nonce_i, header_hash || length_i, chunk_i)
```

The length prefix delimits the signature trailer without seeking or using EOF to guess the final record length. It also enters the AEAD AAD. Position and finality enter the nonce. Each nonce is distinct within a file under the index bound. A new encryption, including migration or retry, uses fresh file and KEM randomness. The usage review must account for the 128-bit Poly1305 tag and total verification attempts across files. [STREAM construction and Theorem 2](https://www.iacr.org/archive/crypto2015/92160223/92160223.pdf) · [RFC 8439](https://www.rfc-editor.org/rfc/rfc8439.html#section-4)

### 3.2 Signature and identities

For signed files, `sig_alg` identifies the parameter set and `sender_fp` is the fingerprint of the sender's verification key. The clear trailer contains exactly the raw signature bytes of that algorithm. For unsigned files, `sig_alg` and `sender_fp` are zero and EOF follows the final record. Compute `T` incrementally over the exact byte stream as records are emitted or read.

```text
T = H(D("QUM-v3 payload transcript") || record_0 || ... || record_last)
M = D("QUM-v3 signed envelope") || header_hash || T
ctx = ASCII("QUM-v3 file signature")
signature = Sign(signing_key, M, ctx)
```

Standalone ML-DSA and SLH-DSA use their pure APIs with `M`, the 21-byte context above and fresh hedging bytes (32 for ML-DSA and `n` for SLH-DSA). The QUM transcript hash is part of the envelope protocol. The composite uses independent component keys and hedges and a shared message `D("QUM-v3 composite signature") || U16(0x0106) || M` with ASCII context `QUM-v3 composite signature`. The verifier splits the composite public key at 2,592 bytes and the signature at 4,627 bytes and requires both verifications under the single pin. Verification checks the declared length and the matching trusted key. The header fingerprint is an untrusted lookup value until verification succeeds. The caller's trust store binds a key to a sender identity and policy. A signature over only the Poly1305 tags would depend on their binding under a key known to every recipient. The full-record transcript covers ciphertext, tag, framing and finality in that threat model. [FIPS 204, §5](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf#page=27) · [V3 signature profile](FORMAT-v3.md#records-signature-and-publication)

The signature binds the sender key, the sealed audience and all stanzas through `header_hash`. A receiver confirms its own fingerprint at its authenticated stanza index. A recipient can disclose plaintext or forward the original envelope. Rewrapping for an unintended recipient or changing the content under the original sender's name requires a new valid signature or a hash binding failure. Keep KEM and signing keys independent. Compromise of a recipient key can expose recorded plaintext and the audience. Authenticating a changed envelope under the pinned sender key still requires the sender's signing key or a break of the signature or hash assumptions. The clear signature and sender fingerprint permit public verification of ciphertext by a holder of the sender public key. The signature authenticates the envelope to which it is attached, and an envelope nested in the payload is ordinary payload data. [Davis on surreptitious forwarding](https://www.usenix.org/legacy/publications/library/proceedings/usenix01/full_papers/davis/davis_html/index.html) · [RFC 9180, §9.1.1 on key-compromise impersonation](https://www.rfc-editor.org/rfc/rfc9180.html#section-9.1.1)

### 3.3 Verification and publication

The opener checks header policy and authentication first. Each record must pass AEAD before its plaintext can be staged. After the final record, read exactly the required signature length, check EOF, verify the declared signature against the pinned key when signed, and commit the output only after all checks succeed. Decryption reports signed success with the validated sender identity or unsigned success under a policy that permits it. A missing, untrusted, unsupported or invalid signature is fatal for a signed header.

Enrolling any sender pin requires successful verification under one of the enrolled keys and rejects unsigned v3 and v2. A policy with an explicit signature requirement and an empty pin set rejects every input as an invalid configuration. The default policy has no pins and accepts unsigned v3. Accepting an unsigned file requires an empty pin set and provides no sender authentication. The file authenticates bytes under a file key and can originate from anyone with the recipient public keys.

Use one-pass, bounded-RAM processing with a private staging sink for signed files, including when the destination is stdout. The Unix CLI stages in a private, exclusively created `0600` file and uses a no-clobber hard link for file destinations. The temporary file is inside the trusted plaintext boundary. Check staging writes and flush before publication and discard staging on authentication, format or I/O errors. Publication to an ordinary writer begins only after verification and can itself fail after delivering a verified prefix. A ciphertext spool and immutable replay can avoid plaintext on disk. The replay must consume the exact verified bytes and still check AEAD, audience and output errors. This requires an immutable snapshot or a second transcript check with publication still gated.

A footer signature costs one signature per file and allows streaming encryption and transcript hashing. The earliest authenticated publication is after EOF, with staging proportional to the file size for one-pass input. Per-chunk signatures would add the registered signature width to every chunk (3,309 or 4,627 bytes with ML-DSA) and require a different signed record protocol that binds sequence, audience and finality. Even then, a valid prefix would precede whole-file completion. Unsigned consumers that explicitly accept prefix semantics can use an online path with v2-style per-record release and a separate final success verdict. The signed path uses the strict release rule on every input source.

## 4. Compatibility, downgrade and threat model

Read the exact four-byte magic once and dispatch to the matching parser. Keep the v2 reader and its original key derivation, framing and X-Wing key handling available for compatibility when policy allows v2 and unsigned input. `QUM\x03` selects v3 regardless of errors in its contents. All other magic values fail. Writers using v3 produce v3 with the configured KEMs and optional signing policy. The v2 API provides a compatibility entry point. Policy specifies a minimum version, allowed file suites and **all** allowed stanza KEM IDs, and whether a signature and specific sender are required. This covers both byte-level tampering and substitution with a completely new, syntactically valid unsigned or legacy file. Upgrade old data by decrypting and verifying under the appropriate legacy policy, then encrypting with a fresh v3 file key and the intended recipient and sender keys. Changing recipient membership changes the signed envelope.

| Feature | Adversary and security goal | Assumptions and limits |
| --- | --- | --- |
| File confidentiality | An observer can know public keys, choose ciphertexts and record files for future cryptanalysis. Each honest recipient can recover the one file key. | Requires KEM confidentiality for every included path and secure key derivation and AEAD. Breaking any stanza or compromising any one recipient exposes that file. A mixed file gets the union of available decryption paths. X-Wing's component hedge applies within its stanza under the draft's assumptions. Pure ML-KEM depends on its own hardness assumptions. Recorded files remain recoverable after recipient-key compromise. |
| Header and payload integrity | An outsider can edit, drop, duplicate, reorder, splice, extend or truncate bytes. Bind the ordered header and all records through the MAC, digest, record AEAD and final-record check. | Requires nonce discipline and the security of HMAC, the digest and AEAD. A recipient with `F` can produce symmetric tags and any holder of public keys can make a new unsigned file. Signing adds origin authentication. |
| Reader privacy and availability | Observers can inspect metadata or measure a receiver. Hide direct recipient fingerprint disclosure and match-position-dependent work. Bound public header and KEM work. | Count, algorithm mix, size and signed sender identity remain visible. Successful release is observable, endpoint side channels require separate evaluation, and an adversary can deny delivery. |
| Sender authentication | An outsider or a compromised recipient can present a modified envelope, a false sender key or a file for another audience. Require acceptance under the pinned signer and local audience identity. | Requires trusted key distribution, signature unforgeability and collision resistance. Signing-key compromise defeats sender assurance. Applications needing replay prevention, signing time or revocation semantics need separate state or trusted metadata. |
| Secret key at rest | An adversary can copy or modify a locked key file and try passwords offline. Make each guess memory-hard and authenticate key type and wrapping parameters. | Password strength and endpoint security matter. An unlocked seed or a usable older copy defeats at-rest protection. Argon2id includes data-dependent memory access and needs its own side-channel scope. |

## 5. Public and passphrase-protected secret keys

Use separate magic and version bytes for public and secret key files, independent of envelope versioning. Both use the key algorithm registry above. Each key ID determines the canonical QPK version and encoding used for fingerprinting. File suffixes are a UI convention. The decoder requires the selected type, an allowed algorithm for the intended role, the exact size and EOF. Store one key per file.

```text
public_file = "QPK\x01" || U16(key_alg) || U16(len(pk)) || pk
fingerprint = H(D("QUM public key fingerprint v1") || public_file)
```

`pk` is the canonical raw encoding for `key_alg`. The public file version and algorithm are part of the fingerprint. Enforce the ML-KEM modulus check for the ML-KEM component, including X-Wing. An enrolled X-Wing public key uses the canonical 32-byte little-endian X25519 coordinate below `2^255 − 19` from the draft's key generation. The draft KEM receives the exact enrolled bytes and its normal ciphertexts. Use the full 64 bytes for binding and pinning, rendered as 128 lowercase hex digits when shown in text. A public key file and its fingerprint identify key material. Mapping that key to a person or service requires authenticated provisioning. [RFC 7748, §5](https://www.rfc-editor.org/rfc/rfc7748.html#section-5) · [X-Wing draft-11, §5.2](https://www.ietf.org/archive/id/draft-connolly-cfrg-xwing-kem-11.html#section-5.2)

```text
secret_header = "QSK\x01" || U16(key_alg) || U16(protection_suite)
                || U32(argon_version) || U32(memory_kib) || U32(passes) || U32(lanes)
                || salt[16] || nonce[12]
unlock_key    = Argon2id(passphrase_bytes, salt, memory_kib, passes, lanes,
                         version = 0x13, output_bytes = 32, secret = empty, ad = empty)
secret_file   = secret_header || Seal(unlock_key, nonce,
                                       D("QUM secret key v1") || secret_header, seed)
```

Protection suite `0x0001` is RFC 9106 Argon2id plus the RFC 8439 AEAD. The file uses big-endian fields. Argon2's internal integer encoding follows the RFC. Salt and nonce are independently random for every key-file write, including passphrase changes. The QSK v1 total is `52 + registered seed width + 16` bytes, giving 100 or 132 bytes for the KEM and standalone ML-DSA profiles, 116, 140 or 164 bytes for SLH-DSA, and 196 bytes for the composite. The v1 payload is the 32-byte X-Wing seed, the FIPS 203 `d || z` pair (two 32-byte seeds), the FIPS 204 32-byte `ξ` seed, the ordered FIPS 205 seeds `SK.seed || SK.prf || PK.seed` or the composite's ML-DSA-87 and SLH-DSA-SHAKE-256s seeds in that order. Re-expand by the algorithm named in the authenticated header. The public key and fingerprint can be recomputed after unlock, with an expected fingerprint pinned externally where file substitution matters. [RFC 9106](https://www.rfc-editor.org/rfc/rfc9106.html#section-3) · [NIST FAQ on storing FIPS 203 and 204 seeds](https://csrc.nist.gov/Projects/Post-Quantum-Cryptography/faqs)

| Argon2 field | Writer default | Wire limits for protection suite `0x0001` |
| --- | ---: | --- |
| Version | `0x13` | `0x13` only |
| Memory in KiB, total over all lanes | 65,536 | 65,536 to 262,144 inclusive, and a multiple of `4 × lanes` |
| Passes | 3 | 3 to 6 inclusive |
| Lanes | 4 | 1 to 4 inclusive |

The default is RFC 9106's memory-constrained profile. Parameter bounds limit one unlock to 256 MiB of Argon2 memory plus implementation overhead, and six passes. Lane count is part of the KDF input and can be executed on one thread. Validate version, suite, algorithm, file length and parameter bounds before allocating or running Argon2id. Deployments can set tighter ceilings and budget concurrent requests. Passphrases are 1 to 1,024 bytes, treated as opaque by the KDF. CLI text is UTF-8 with the prompt's line terminator removed, with no normalization. Authentication failure covers both wrong passphrase and tampering. Use best-effort clearing of passphrase buffers, KDF memory, unlock key, decrypted seeds and expanded secret keys when their owners finish. The stronger 2 GiB RFC profile would require a separately reviewed protection suite or limit revision. [RFC 9106, §§3.1 and 4](https://www.rfc-editor.org/rfc/rfc9106.html#section-4)

Use restricted permissions, atomic replacement for re-protection and a trusted legacy import path for existing raw X-Wing seeds and public keys. Never interpret a failed locked-key parse or unlock as a legacy seed. Import preserves the X-Wing key identity. Generate independent seeds for new algorithms and key roles. Re-protecting a key changes the passphrase wrapper. Rotation of a compromised seed requires a new key and migration of data, with older ciphertext and key backups accounted for by the owner.

## 6. Comparison

| Format | Design precedent and QUM choice |
| --- | --- |
| age v1 | Wraps one random file key in per-recipient stanzas, MACs the header and uses 64 KiB ChaCha20-Poly1305 streaming. Native X25519 and `mlkem768x25519` recipients illustrate the public stanza type with no direct key hint. The hybrid stanza wraps through HPKE with an X-Wing-based KEM. Tagged age recipients trade privacy for faster selection. QUM uses a binary header, a direct draft-11 KEM with a QUM-specific wrap, an encrypted audience and optional signatures. [age format](https://raw.githubusercontent.com/C2SP/C2SP/main/age.md) · [age v1.3.0 hybrid implementation](https://raw.githubusercontent.com/FiloSottile/age/v1.3.0/pq.go) |
| HPKE | RFC 9180 defines suites, labeled derivation, context binding and per-recipient encryption. A PQ HPKE draft adds ML-KEM and hybrid options. QUM takes the same KEM–KDF–AEAD separation and defines file-level audience binding, caps, streaming finality and signing. RFC 9180 Auth mode has recipient-compromise limits that motivate the independent sender signature over the full QUM ciphertext. [RFC 9180, §§5 and 9](https://www.rfc-editor.org/rfc/rfc9180.html#section-9) · [HPKE PQ draft-05](https://datatracker.ietf.org/doc/html/draft-ietf-hpke-pq-05) |
| OpenPGP PQC | The OpenPGP PQC drafts became RFC 9980, which extends RFC 9580 with composite ML-KEM+ECDH (768+X25519 and 1024+X448), composite ML-DSA+EdDSA and standalone SLH-DSA. OpenPGP allows per-recipient session key packets with omitted identifiers and defines an Intended Recipient Fingerprint signature subpacket. QUM uses its own registry, includes standalone ML-KEM-1024 and ML-DSA, and binds all recipient stanzas and the envelope ciphertext together. [OpenPGP PQC draft-17](https://www.ietf.org/archive/id/draft-ietf-openpgp-pqc-17.html) · [RFC 9980](https://www.rfc-editor.org/rfc/rfc9980.html) · [RFC 9580, recipient packets](https://www.rfc-editor.org/rfc/rfc9580.html#section-5.1) · [RFC 9580, Intended Recipient Fingerprint](https://www.rfc-editor.org/rfc/rfc9580.html#section-5.2.3.36) |

## 7. Lean refinement and trusted contracts

The v3 and key-container specifications are independent executable Lean models. V2 keeps its own format, I/O and authenticated-prefix theorems. Round-trip correctness requires policy acceptance, matching KEM secrets, one valid wrap for the addressed key and successful signing when requested, with the applicable sampler and signer liveness hypotheses. Functional refinement identifies the exact bytes committed to by each check. Security against adversaries requires separate composition analysis and explicit hardness, digest, MAC, AEAD and entropy assumptions. [Verification scope](../VERIFICATION.md) · [Trusted base](../AUDIT.md#trusted-base-checklist)

| Surface | Refinement and boundaries |
| --- | --- |
| KEMs | Both FIPS 203 instances share polynomial, sponge and sampling results. Refinement covers matrix dimensions, compression widths, key offsets, input checks and implicit rejection. V3 registry and lookup results cover the exact widths and private selection. Full Rust writer composition with recipient decapsulation and the audience check remains open. |
| Hashing and binding | HMAC-SHA3-512 uses the FIPS 202 refinement. Incremental hashing agrees with one-shot hashing of concatenated bytes. The extracted fingerprint, header digest, signed input and composite message have byte-level refinements. |
| Multi-recipient envelope | Lean proves reference canonical encoding, header digest coverage, recovery from an honest unique wrap and exact private selection. Rust bounds allocation and visits public indices in order under modeled primitive outcomes. Full parser/serializer refinement and match-independent traces beyond the qualified binary and dynamic checks remain open. |
| Records and release | The reference records round-trip under RFC 8439, with nonce and framing checks, exact trailer and EOF rules, and pinned sender release. The Rust refinements cover fragmented reads, successful record processing, finite drivers and staged publication calls. Complete generic signed reader and writer composition, including partial-write behavior, remains open. Concrete staging and operating-system behavior rely on the I/O boundary. |
| Signatures | FIPS 204 internal generation, packing, samplers, signing and verification have refinement evidence. Signing success depends on acceptance within budget. The six FIPS 205 SHAKE sets have internal-operation refinements. The reference signed reader proves the registered signature checks, including both components for the composite. Signing timing has separate limits. |
| Argon2id and BLAKE2b | RFC 7693 and RFC 9106 refinement covers 64-bit arithmetic, H′, indexing, lane and slice dependencies, and the data path from allocated buffers. Wrapper allocation and end-to-end seed expansion with the AEAD remain outside the Argon2id theorem. |
| Key containers | Lean proves reference serialization, fingerprint input binding, concrete protected seed round trips, Rust parameter admission in both directions, and the pre-KDF rejection boundary. Full Rust parser refinement, allocation failures and end-to-end unlock remain open. |

The extracted implementations use fixed-size primitive state, checked bounded buffers, explicit errors and Rust in Aeneas's supported subset. Reference dependencies are development-only oracles. The axiom gate checks the release's named theorems against the standard whitelist. [Proof index](../AUDIT.md#lean-theorem-index) · [Header](../VERIFICATION.md#v3-envelope-header) · [Records](../VERIFICATION.md#v3-records-signature-and-publication) · [Key containers](../VERIFICATION.md#qpk-and-qsk-key-containers)

## 8. Interoperability and regression coverage

- **Primitives.** Rust and executable Lean use pinned NIST ACVP vectors with recorded IDs, the X-Wing draft-11 Appendix C vectors, FIPS 202 and RFC 8439 known answers, NIST HMAC-SHA3-512 samples and RFC 7693 and RFC 9106 fixtures. The Argon2id primitive accepts the RFC example below the key-container memory floor. `verify.sh` runs the primitive, KEM and signature checkers. [NIST ACVP vectors](https://github.com/usnistgov/ACVP-Server/tree/master/gen-val/json-files) · [RFC 7693, Appendix A](https://www.rfc-editor.org/rfc/rfc7693.html#appendix-A) · [RFC 9106, §5.3](https://www.rfc-editor.org/rfc/rfc9106.html#section-5.3)
- **Envelope fixtures.** Independent byte-exact files record test seeds and coins, `F`, file ID, fingerprints, core digest, wrap AAD and bytes, MAC, header digest, transcript and signature evidence. Rust and Lean check both KEMs, a mixed audience, signed and unsigned files, and a 32-recipient case. Boundary checks exercise empty and full chunks and adjacent lengths, including 0, 1, 65,535, 65,536 and 65,537 bytes. The Rust record test sets the index to the upper bound directly to check the limit without processing a maximum-length file. V2 has separate compatibility vectors and key import tests. [Vectors and sizes](FORMAT-v3.md#interoperability-vectors) · [Record limit test](../src/v3.rs#L853) · [Rejection tests](../tests/v3_negative.rs)
- **Rejections and I/O.** The test suites cover wrong or duplicate recipients, malformed counts and lengths, unsupported and disabled IDs, edits and truncation, appended bytes, untrusted signers and signature downgrade. Rust tests short reads, output failures and staged rejection, including rejection of changed content with valid AEAD tags. Fuzzing compares the bounded parsers and fragmented and in-memory read paths. [V3 tests](../tests/v3.rs) · [Fuzzing](../FUZZING.md)
- **Key files and work bounds.** Independent vectors check public and locked key bytes, fingerprints and seed expansion for the registered roles. Tests cover reprotection, exact header AAD, multibyte passwords, wrong passwords, algorithm changes and tag corruption. The parser rejects malformed or excessive protection costs before the KDF. The release evidence includes unlock latency and memory measurements and a marked recipient scan with first, middle, last, absent and duplicate matches. [Key files](../tests/key_files.rs) · [Release qualification and timings](../VERIFICATION.md#v3-vector-and-release-qualification)

## 9. Design rationale and freeze criteria

1. **Audience and metadata.** Recipient hints would expose a membership test to anyone with candidate keys. Suite 1 omits hints and limits the public count to 32. Every authorized recipient can read the audience. The sender fingerprint and signature remain public and permit ciphertext verification. Sender privacy would require a separate suite.
2. **Strict publication.** A single whole-envelope signature covers the ordered header and records. The caller supplies trusted key pins. The CLI stages privately, including for stdout. Ciphertext spooling or immutable replay would require a separate staging implementation with the same release and I/O conditions.
3. **Suite limits.** Suite `0x0001` fixes the key commitment, SHA3-512/HMAC schedule and `2^24` record cap. A full CNSA 2.0 deployment requires a separate symmetric profile with AES-256 and SHA-384 or SHA-512, plus applicable validation.
4. **Passphrase costs.** The RFC 9106 memory-constrained default is 64 MiB, three passes and four lanes. Reader limits are 64–256 MiB, three to six passes and one to four lanes, with the divisibility rule in §5. The RFC 2 GiB profile and external key storage are outside the release. A separate protection suite or reviewed resource policy is needed for those options. Constrained and Wasm hosts need their own resource qualification where applicable.
5. **Migration and review.** Local policy supplies sender pins and recipient keys and explicitly permits any v2 unsigned input. The v3 format awaits independent review of KEM key privacy, multi-recipient composition, aggregate usage bounds, trusted staging and the in-tree primitives before freezing. [Algorithm and migration rationale](FORMAT-v3-AGILITY.md) · [Independent audit scope](../AUDIT.md)
