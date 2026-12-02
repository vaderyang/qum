#!/usr/bin/env python3
"""Generate a deterministic CycloneDX 1.6 CBOM for the shipped cryptography."""

import argparse
import json
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parent.parent
ROOT_REF = "qum:release"
QUM_LICENSE = "MIT"
NIST_OIDS = "https://csrc.nist.gov/projects/computer-security-objects-register/algorithm-registration"
FIPS_202 = "https://doi.org/10.6028/NIST.FIPS.202"
FIPS_203 = "https://doi.org/10.6028/NIST.FIPS.203"
FIPS_204 = "https://doi.org/10.6028/NIST.FIPS.204"
FIPS_205 = "https://doi.org/10.6028/NIST.FIPS.205"
STREAM = "https://eprint.iacr.org/2015/189"
V2_STREAM = "QUM v2 STREAM"
V3_STREAM = "QUM v3 STREAM"
COMPOSITE = "ML-DSA-87 + SLH-DSA-SHAKE-256s"
V3_NAMES = {
    "XWing": "X-Wing",
    "MlKem1024": "ML-KEM-1024",
    "MlDsa65": "ML-DSA-65",
    "MlDsa87": "ML-DSA-87",
    "SlhDsaShake128s": "SLH-DSA-SHAKE-128s",
    "SlhDsaShake192s": "SLH-DSA-SHAKE-192s",
    "SlhDsaShake256s": "SLH-DSA-SHAKE-256s",
    "MlDsa87SlhDsaShake256s": COMPOSITE,
}


def properties(values):
    return [{"name": f"qum:{name}", "value": str(value)} for name, value in sorted(values.items())]


def bom(tag, commit, components, dependencies):
    return {
        "$schema": "http://cyclonedx.org/schema/bom-1.6.schema.json",
        "bomFormat": "CycloneDX",
        "specVersion": "1.6",
        "version": 1,
        "metadata": {
            "component": {
                "type": "application",
                "bom-ref": ROOT_REF,
                "name": "QUM",
                "version": tag,
                "licenses": [{"license": {"id": QUM_LICENSE}}],
                "properties": properties({"git-commit": commit}),
            }
        },
        "components": [components[ref] for ref in sorted(components)],
        "dependencies": [
            {"ref": ref, "dependsOn": sorted(deps)} for ref, deps in sorted(dependencies.items())
        ],
    }


def unit_variants(path, name):
    source = re.sub(r"//[^\n]*", "", path.read_text(encoding="utf-8"))
    declaration = re.search(rf"\bpub\s+enum\s+{name}\s*\{{([^}}]*)\}}", source)
    if declaration is None:
        raise ValueError(f"{path}: cannot find enum {name}")
    variants = {part.strip() for part in declaration[1].split(",") if part.strip()}
    if not variants or any(re.fullmatch(r"\w+", variant) is None for variant in variants):
        raise ValueError(f"{path}: enum {name} must contain unit variants")
    return variants


def v3_registry(path):
    variants = unit_variants(path, "Algorithm")
    if variants != V3_NAMES.keys():
        missing = sorted(variants - V3_NAMES.keys())
        stale = sorted(V3_NAMES.keys() - variants)
        raise ValueError(f"{path}: CBOM v3 registry mismatch (missing {missing}, stale {stale})")

    # Copy the numeric identifiers from Algorithm::id for the asset properties.
    source = re.sub(r"//[^\n]*", "", path.read_text(encoding="utf-8"))
    match = re.search(r"\bfn\s+id\(self\)\s*->\s*u16\s*\{\s*match\s+self\s*\{([^}]*)\}", source)
    if match is None:
        raise ValueError(f"{path}: cannot find Algorithm::id")
    ids = {}
    for part in match[1].split(","):
        if not part.strip():
            continue
        arm = re.fullmatch(r"\s*Self::(\w+)\s*=>\s*(0x[\da-fA-F]+|\d+)\s*", part)
        if arm is None:
            raise ValueError(f"{path}: cannot read Algorithm::id arm {part.strip()}")
        ids[arm[1]] = int(arm[2], 0)
    if ids.keys() != variants or len(set(ids.values())) != len(ids):
        raise ValueError(f"{path}: Algorithm::id does not assign one ID per CBOM registry entry")
    return {V3_NAMES[variant]: f"0x{wire_id:04x}" for variant, wire_id in ids.items()}


def algorithm(name, oid, primitive, parameters, functions, references, sizes, uses=(), **details):
    return {
        "type": "cryptographic-asset",
        "name": name,
        "cryptoProperties": {
            "assetType": "algorithm",
            **({"oid": oid} if oid is not None else {}),
            "algorithmProperties": {
                "primitive": primitive,
                "parameterSetIdentifier": parameters,
                "cryptoFunctions": functions,
                **details,
            },
        },
        "properties": properties(sizes),
        "externalReferences": [{"type": "documentation", "url": url} for url in references],
    }, uses


def algorithm_catalog():
    kem = ["keygen", "encapsulate", "decapsulate"]
    signature = ["keygen", "sign", "verify"]
    ae = ["encrypt", "decrypt", "tag", "verify"]
    kem_hashes = ("SHA3-256", "SHA3-512", "SHAKE128", "SHAKE256")
    algorithms = [
        algorithm(
            "ML-KEM-768", "2.16.840.1.101.3.4.4.2", "kem", "768", kem,
            [FIPS_203, NIST_OIDS],
            {"public-key-bytes": 1184, "decapsulation-key-bytes": 2400, "ciphertext-bytes": 1088,
             "shared-secret-bytes": 32, "module-rank": 3},
            uses=kem_hashes, nistQuantumSecurityLevel=3,
        ),
        algorithm(
            "ML-KEM-1024", "2.16.840.1.101.3.4.4.3", "kem", "1024", kem,
            [FIPS_203, NIST_OIDS],
            {"public-key-bytes": 1568, "decapsulation-key-bytes": 3168, "ciphertext-bytes": 1568,
             "shared-secret-bytes": 32, "module-rank": 4},
            uses=kem_hashes, nistQuantumSecurityLevel=5,
        ),
        algorithm(
            "FrodoKEM-1344-SHAKE", None, "kem", "1344-SHAKE", kem,
            ["https://www.ietf.org/archive/id/draft-longa-cfrg-frodokem-03.html"],
            {"public-key-bytes": 21520, "decapsulation-key-bytes": 43088,
             "ciphertext-bytes": 21696, "shared-secret-bytes": 32, "salt-bytes": 64},
            uses=("SHAKE128", "SHAKE256"), nistQuantumSecurityLevel=5,
        ),
        algorithm(
            "X25519", "1.3.101.110", "key-agree", "Curve25519", ["keygen", "keyderive"],
            ["https://www.rfc-editor.org/rfc/rfc7748.html", "https://www.rfc-editor.org/rfc/rfc8410.html#section-3"],
            {"scalar-bytes": 32, "u-coordinate-bytes": 32}, curve="Curve25519", nistQuantumSecurityLevel=0,
        ),
        algorithm(
            "X-Wing", None, "kem", "ML-KEM-768+X25519", kem,
            ["https://www.ietf.org/archive/id/draft-connolly-cfrg-xwing-kem-11.html"],
            {"public-key-bytes": 1216, "seed-bytes": 32, "encapsulation-seed-bytes": 64,
             "ciphertext-bytes": 1120, "shared-secret-bytes": 32, "version": "draft-11"},
            uses=("ML-KEM-768", "X25519", "SHA3-256", "SHAKE256"),
        ),
        algorithm(
            "SHA3-256", "2.16.840.1.101.3.4.2.8", "hash", "256", ["digest", "keyderive"],
            [FIPS_202, NIST_OIDS], {"digest-bits": 256},
        ),
        algorithm(
            "SHA3-512", "2.16.840.1.101.3.4.2.10", "hash", "512", ["digest", "keyderive"],
            [FIPS_202, NIST_OIDS], {"digest-bits": 512},
        ),
        algorithm(
            "SHAKE128", "2.16.840.1.101.3.4.2.11", "xof", "128", ["generate"],
            [FIPS_202, NIST_OIDS], {"rate-bytes": 168},
        ),
        algorithm(
            "SHAKE256", "2.16.840.1.101.3.4.2.12", "xof", "256", ["digest", "generate", "keyderive"],
            [FIPS_202, NIST_OIDS], {"rate-bytes": 136},
        ),
        algorithm(
            "HMAC-SHA3-512", "2.16.840.1.101.3.4.2.16", "mac", "SHA3-512",
            ["tag", "verify", "keyderive"],
            ["https://www.rfc-editor.org/rfc/rfc2104.html", NIST_OIDS, "https://www.rfc-editor.org/rfc/rfc9688.html#section-4"],
            {"tag-bits": 512}, uses=("SHA3-512",),
        ),
        algorithm(
            "ChaCha20-Poly1305", "1.2.840.113549.1.9.16.3.18", "ae", "IETF", ae,
            ["https://www.rfc-editor.org/rfc/rfc8439.html#section-2.8",
             "https://www.rfc-editor.org/rfc/rfc8103.html#section-3"],
            {"key-bits": 256, "nonce-bits": 96, "tag-bits": 128},
        ),
        algorithm(
            V2_STREAM, None, "ae", "ChaCha20-Poly1305, 64 KiB chunks", ae,
            [STREAM], {"full-chunk-plaintext-bytes": 65536, "format-version": 2},
            uses=("ChaCha20-Poly1305",),
        ),
        algorithm(
            V3_STREAM, None, "ae", "ChaCha20-Poly1305, 64 KiB length-prefixed records", ae,
            [STREAM], {"full-chunk-plaintext-bytes": 65536, "format-version": 3},
            uses=("ChaCha20-Poly1305",),
        ),
        algorithm(
            "BLAKE2b", None, "hash", "unkeyed, variable output", ["digest"],
            ["https://www.rfc-editor.org/rfc/rfc7693.html#appendix-E"], {},
        ),
        algorithm(
            "Argon2id", None, "kdf", "v1.3 (0x13)", ["keyderive"],
            ["https://www.rfc-editor.org/rfc/rfc9106.html"], {}, uses=("BLAKE2b",),
        ),
        algorithm(
            COMPOSITE, None, "signature", "ML-DSA-87+SLH-DSA-SHAKE-256s", signature,
            [FIPS_204, FIPS_205],
            {"public-key-bytes": 2592 + 64, "seed-bytes": 32 + 96, "signature-bytes": 4627 + 29792},
            uses=("ML-DSA-87", "SLH-DSA-SHAKE-256s"),
        ),
    ]
    signatures = [(44, 17, 2, 1312, 2560, 2420), (65, 18, 3, 1952, 4032, 3309),
                  (87, 19, 5, 2592, 4896, 4627)]
    for param, oid, level, pk, sk, sig in signatures:
        algorithms.append(algorithm(
            f"ML-DSA-{param}", f"2.16.840.1.101.3.4.3.{oid}", "signature", str(param),
            signature, [FIPS_204, NIST_OIDS],
            {"public-key-bytes": pk, "secret-key-bytes": sk, "signature-bytes": sig},
            uses=("SHAKE128", "SHAKE256"), nistQuantumSecurityLevel=level,
        ))
    shake_signatures = [("128s", 26, 1, 16, 7856), ("128f", 27, 1, 16, 17088),
                        ("192s", 28, 3, 24, 16224), ("192f", 29, 3, 24, 35664),
                        ("256s", 30, 5, 32, 29792), ("256f", 31, 5, 32, 49856)]
    for param, oid, level, n, sig in shake_signatures:
        algorithms.append(algorithm(
            f"SLH-DSA-SHAKE-{param}", f"2.16.840.1.101.3.4.3.{oid}", "signature", f"SHAKE-{param}",
            signature, [FIPS_205, NIST_OIDS],
            {"public-key-bytes": 2 * n, "secret-key-bytes": 4 * n, "signature-bytes": sig},
            uses=("SHAKE256",), nistQuantumSecurityLevel=level,
        ))
    return {item["name"]: (item, uses) for item, uses in algorithms}


def scope_roots(core, registry):
    mldsa = unit_variants(core / "src/mldsa.rs", "ParameterSet")
    slhdsa = unit_variants(core / "src/slhdsa.rs", "ParameterSet")
    return {
        # src/envelope.rs uses HMAC for the key schedule and header MAC.
        "v3": set(registry) | {"HMAC-SHA3-512", V3_STREAM},
        # src/format.rs and src/stream.rs implement the legacy file format.
        "v2": {"X-Wing", "SHA3-256", V2_STREAM},
        # src/keys.rs and src/keys/wire.rs protect QSK seeds.
        "qsk": {"Argon2id", "ChaCha20-Poly1305"},
        # src/lib.rs exports the primitive APIs on the Rust library surface.
        "standalone": {"X-Wing", "ML-KEM-768", "ML-KEM-1024", "FrodoKEM-1344-SHAKE", "Argon2id"}
        | {f"ML-DSA-{variant.removeprefix('MlDsa')}" for variant in mldsa}
        | {f"SLH-DSA-SHAKE-{variant.removeprefix('Shake')}" for variant in slhdsa},
    }


def closure(roots, catalog):
    names = set()
    pending = list(roots)
    while pending:
        name = pending.pop()
        if name in names:
            continue
        if name not in catalog:
            raise ValueError(f"CBOM algorithm description missing for {name}")
        names.add(name)
        pending.extend(catalog[name][1])
    return names


def artifact_inventory(
    components, dependencies, registry, catalog, scopes, artifact, archive, member, platform,
    target=None, v2_read_only=False,
):
    names = set().union(*scopes.values())
    refs = {name: f"qum:crypto:{artifact}:{name}" for name in names}
    for name, ref in refs.items():
        template, uses = catalog[name]
        crypto = template["cryptoProperties"]
        details = {
            **crypto["algorithmProperties"],
            "executionEnvironment": "software-plain-ram",
            "implementationPlatform": platform,
        }
        if name == V2_STREAM and v2_read_only:
            details["cryptoFunctions"] = ["decrypt", "verify"]
        scope_properties = {"reachability": ", ".join(sorted(s for s in scopes if name in scopes[s]))}
        if name == "BLAKE2b":
            scope_properties["digest-bytes"] = "4–64" if "standalone" in scopes else "32, 64"
        if "v3" in scopes and name in registry:
            scope_properties["v3-wire-id"] = registry[name]
        components[ref] = {
            **template,
            "bom-ref": ref,
            "cryptoProperties": {**crypto, "algorithmProperties": details},
            "properties": template["properties"] + properties(scope_properties),
        }
        dependencies[ref] = {refs[dep] for dep in uses}

    ref = f"qum:artifact:{artifact}"
    components[ref] = {
        "type": "file",
        "bom-ref": ref,
        "name": member or archive,
        "licenses": [{"license": {"id": QUM_LICENSE}}],
        "properties": properties({"release-archive": archive, **({"target": target} if target else {})}),
    }
    dependencies[ref] = set(refs.values())
    return ref


def crypto_bom(tag, commit, core=ROOT):
    registry = v3_registry(core / "src/keys/wire.rs")
    catalog = algorithm_catalog()
    scopes = {name: closure(roots, catalog) for name, roots in scope_roots(core, registry).items()}
    host = "x86_64-unknown-linux-gnu"
    # src/main.rs writes v3, reads v2 with --allow-v2, and opens/protects QSK files.
    # The source archive also ships the Rust library's standalone primitive APIs.
    components, dependencies = {}, {}
    cli = artifact_inventory(
        components, dependencies, registry, catalog, {key: scopes[key] for key in ("v3", "v2", "qsk")},
        "cli", f"qum-{tag}-{host}.tar.gz", "qum", "x86_64", host, v2_read_only=True,
    )
    source = artifact_inventory(
        components, dependencies, registry, catalog, scopes,
        "source", f"qum-{tag}-src.tar.gz", None, "generic",
    )
    dependencies[ROOT_REF] = {cli, source}
    return bom(tag, commit, components, dependencies)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tag")
    parser.add_argument("commit")
    args = parser.parse_args()
    try:
        inventory = crypto_bom(args.tag, args.commit)
    except (OSError, ValueError) as error:
        parser.exit(1, f"release-cbom: {error}\n")
    print(json.dumps(inventory, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
