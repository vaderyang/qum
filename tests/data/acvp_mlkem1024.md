# ML-KEM-1024 ACVP fixture

`acvp_mlkem1024.txt` contains the complete ML-KEM-1024 subset of two
`internalProjection.json` files at NIST ACVP-Server revision
`ad33b3d9504491767f1aa76382464f3b3fa2359e`.

| Source | Source SHA-256 |
|---|---|
| [ML-KEM-keyGen-FIPS203](https://github.com/usnistgov/ACVP-Server/blob/ad33b3d9504491767f1aa76382464f3b3fa2359e/gen-val/json-files/ML-KEM-keyGen-FIPS203/internalProjection.json) | `d7a62a2c3476957f56dd8d24f9004ea6776ccfe995ffe71a65bb9506dc9c7b1b` |
| [ML-KEM-encapDecap-FIPS203](https://github.com/usnistgov/ACVP-Server/blob/ad33b3d9504491767f1aa76382464f3b3fa2359e/gen-val/json-files/ML-KEM-encapDecap-FIPS203/internalProjection.json) | `a556952ce869bb89c3a3196a701dad89647c193a34c86eafb61a9d710d5b810f` |

Select groups with `parameterSet == "ML-KEM-1024"`, keeping the source order
within each file and concatenating keyGen before encapDecap. Write the record
name followed by the fields below, separated by one space. Use lowercase hex
and encode `testPassed` as `1` or `0`.

| Source | tgId | tcId | Record name | Fields |
|---|---:|---|---|---|
| keyGen | 3 | 51–75 | `keygen` | `d z ek dk` |
| encapDecap | 3 | 51–75 | `encap` | `ek dk m c k` |
| encapDecap | 6 | 96–105 | `decap` | `dk c k` |
| encapDecap | 11 | 146–155 | `dkcheck` | `dk testPassed` |
| encapDecap | 12 | 156–165 | `ekcheck` | `ek testPassed` |

Five decapsulation records use a modified ciphertext and carry the expected
implicit-rejection secret. The two key-check groups each have five accepted
and five rejected keys.
