#!/usr/bin/env python3
"""Compare a run with the reviewed baseline. Report identity and reject coverage drift."""
import argparse
import json
from pathlib import Path
import sys

from regions import CASES


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("new", type=Path)
    parser.add_argument("--baseline", type=Path, default=Path(__file__).with_name("baseline.json"))
    args = parser.parse_args()
    old, new = [json.loads(p.read_text()) for p in (args.baseline, args.new)]
    print(f"ELF {old.get('elf_sha256')} -> {new.get('elf_sha256')}")
    print(f"ML-KEM-1024 ELF {old.get('mlkem1024_elf_sha256')} -> {new.get('mlkem1024_elf_sha256')}")
    print(f"ML-DSA ELF {old.get('mldsa_elf_sha256')} -> {new.get('mldsa_elf_sha256')}")
    print(f"FrodoKEM ELF {old.get('frodokem_elf_sha256')} -> {new.get('frodokem_elf_sha256')}")
    for key in ("tools", "commit"):
        if old.get(key) != new.get(key):
            print(f"{key} changed (see archived identities)")
    ok = new.get("accepted") is True
    for key in ("schema", "rustc", "target", "target_features", "checker_options", "mldsa_checker_options",
                "build", "codegen", "mlkem1024_build", "mlkem1024_codegen", "mldsa_build", "mldsa_codegen",
                "frodokem_checker_options", "frodokem_build", "frodokem_codegen",
                "rustflags", "scripts", "lock_sha256"):
        if old.get(key) != new.get(key):
            print(f"{key} changed")
            ok = False
    if set(old["leaves"]) != set(CASES) or set(new["leaves"]) != set(CASES):
        print("leaf inventory changed")
        ok = False
    for case in sorted(old["leaves"].keys() & new["leaves"].keys()):
        a, b = old["leaves"][case], new["leaves"][case]
        for key in ("status", "accepted", "exhaustive", "explored", "paths", "pending",
                    "discontinued", "failed_assertions", "control", "memory", "static", "unrolled"):
            if a[key] != b.get(key):
                print(f"{case} {key}: {a[key]} -> {b.get(key)}")
                ok = False
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
