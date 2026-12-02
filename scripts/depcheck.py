#!/usr/bin/env python3
"""Check every registry package in Cargo.lock against the public sparse index."""

import argparse
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import subprocess
import sys

try:
    import tomllib
except ModuleNotFoundError:  # Python < 3.11
    tomllib = None


ROOT = Path(__file__).resolve().parent.parent
REGISTRY = "registry+https://github.com/rust-lang/crates.io-index"
INDEX = "https://index.crates.io"


def tracked_lockfiles():
    paths = subprocess.check_output(
        ["git", "-C", str(ROOT), "ls-files", "-z", "--", "Cargo.lock", ":(glob)**/Cargo.lock"]
    )
    return [ROOT / path for path in paths.decode().split("\0") if path]


def parse_lock(text):
    """Parse Cargo.lock. Without tomllib, read the flat `key = "value"` fields of each [[package]]."""
    if tomllib is not None:
        return tomllib.loads(text)
    packages = []
    for block in text.split("[[package]]")[1:]:
        packages.append(dict(re.findall(r'^(\w+) = "([^"]*)"$', block, re.M)))
    return {"package": packages}


def locked_versions(paths):
    crates = defaultdict(lambda: defaultdict(list))
    problems = []
    for path in paths:
        lock = parse_lock(path.read_text(encoding="utf-8"))
        for package in lock["package"]:
            name, version = package["name"], package["version"]
            source, checksum = package.get("source"), package.get("checksum")
            label = f"{path.relative_to(ROOT) if path.is_relative_to(ROOT) else path}: {name} {version}"
            if source is None and checksum is None:
                continue  # First-party path or workspace package.
            if source != REGISTRY:
                problems.append(f"{label}: unsupported checksum source {source!r}")
            elif not re.fullmatch(r"[A-Za-z0-9_-]+", name):
                problems.append(f"{label}: invalid crate name")
            elif not isinstance(checksum, str) or not re.fullmatch(r"[0-9a-f]{64}", checksum):
                problems.append(f"{label}: missing or invalid SHA-256 checksum")
            else:
                crates[name][version].append((label, checksum))
    return crates, problems


def sparse_path(name):
    name = name.lower()
    if len(name) == 1:
        return f"1/{name}"
    if len(name) == 2:
        return f"2/{name}"
    if len(name) == 3:
        return f"3/{name[0]}/{name}"
    return f"{name[:2]}/{name[2:4]}/{name}"


def check_crate(name, versions):
    url = f"{INDEX}/{sparse_path(name)}"
    try:
        response = subprocess.run(
            ["curl", "--silent", "--show-error", "--fail", "--retry", "2",
             "--connect-timeout", "10", "--max-time", "25",
             "--user-agent", "qum-depcheck", "--header", "Cache-Control: no-cache", url],
            capture_output=True, text=True, check=True,
        )
        records = {}
        for line in response.stdout.splitlines():
            entry = json.loads(line)
            version = entry["vers"]
            if version in versions:
                if entry["name"] != name or version in records:
                    raise ValueError(f"inconsistent index record for {name} {version}")
                records[version] = entry
    except subprocess.CalledProcessError as error:
        return [f"{name}: failed to read {url}: {error.stderr.strip()}"]
    except (OSError, ValueError, KeyError) as error:
        return [f"{name}: failed to read {url}: {error}"]

    problems = []
    for version, entries in sorted(versions.items()):
        record = records.get(version)
        for label, checksum in entries:
            if record is None:
                problems.append(f"{label}: version is missing from the index")
                continue
            if record.get("cksum") != checksum:
                problems.append(f"{label}: checksum mismatch (index has {record.get('cksum')!r})")
            if record.get("yanked") is not False:
                problems.append(f"{label}: indexed version is yanked or lacks a yank status")
    return problems


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lockfiles", nargs="*", type=Path, help="default: all tracked Cargo.lock files")
    args = parser.parse_args()
    try:
        paths = args.lockfiles or tracked_lockfiles()
        if not paths:
            raise ValueError("no Cargo.lock files found")
        crates, problems = locked_versions([path.resolve() for path in paths])
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"depcheck: {error}\n")

    names = sorted(crates)
    with ThreadPoolExecutor(max_workers=8) as pool:
        for result in pool.map(check_crate, names, (crates[name] for name in names)):
            problems.extend(result)
    if problems:
        print("\n".join(problems), file=sys.stderr)
        return 1

    versions = sum(len(by_version) for by_version in crates.values())
    entries = sum(len(records) for by_version in crates.values() for records in by_version.values())
    print(f"Checked {entries} checksums ({versions} crate versions) in {len(paths)} Cargo.lock files.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
