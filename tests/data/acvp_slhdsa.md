# FIPS 205 SHAKE vectors

The records in [acvp_slhdsa.txt](acvp_slhdsa.txt) use the NIST ACVP Server
[v1.1.0.43 revision](https://github.com/usnistgov/ACVP-Server/tree/975de31eb83d87039ec88934fdc47d8c312b892d/gen-val/json-files).
Each case comes from `internalProjection.json` in the indicated directory.

| Directory | Selected tcIds |
| --- | --- |
| SLH-DSA-keyGen-FIPS205 | 11, 31, 51, 71, 91, 111 |
| SLH-DSA-sigGen-FIPS205 | 148, 216, 309, 414, 448, 545 |
| SLH-DSA-sigVer-FIPS205 | 87, 338, 344, 349, 464, 475 |

Every line begins with the operation, SHAKE parameter suffix and decimal
tcId. Fields are hex strings, with `-` for an empty byte string or omitted
signing randomness. Verification verdicts use `0` and `1`.

| Operation | Remaining fields |
| --- | --- |
| keygen | SK.seed \|\| SK.prf \|\| PK.seed (one field), pk, sk |
| sign-internal | additional randomness, sk, pk, message, signature |
| sign-pure | additional randomness, sk, pk, context, message, signature |
| verify-internal | verdict, pk, message, signature |
| verify-pure | verdict, pk, context, message, signature |

Key generation and exact signature generation each cover all six sets.
The signing records cover deterministic and supplied randomness, both
interfaces, and contexts of length 0 and 255. Verification covers both
interfaces, modifications of R, SIG_FORS and SIG_HT, and an oversized
signature. Rust and Lean consume the same complete byte fields.
