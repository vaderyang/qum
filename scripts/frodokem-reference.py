#!/usr/bin/env python3
"""Build out-of-tree C fixtures or replay all 100 pinned salted SHAKE KATs."""
import argparse
import hashlib
import os
from pathlib import Path
import shlex
import subprocess
import tempfile
import urllib.request

ROOT = Path(__file__).resolve().parents[1]
DRIVERS = ROOT / "scripts/frodokem"
COMMIT = "e1edeb3af1fae0d5727683bd2f5465280ec2437a"
ARCHIVE = f"https://codeload.github.com/microsoft/PQCrypto-LWEKE/tar.gz/{COMMIT}"
RSP_SHA256 = "05cdb3dad681f448da3b86eaa8404e6555593199b4311b6738fcfabf79f288dd"
FLAGS = ["-std=c11", "-O3", "-fwrapv", "-DNIX", "-D_AMD64_", "-D_REFERENCE_",
         "-D_SHAKE128_FOR_A_"]


def run(*args, **kwargs):
    print(shlex.join(map(str, args)), flush=True)
    return subprocess.run(args, check=True, **kwargs)


def checksum(data):
    return hashlib.sha256(data).hexdigest()


def fixtures(source, work, output):
    kem = source / "FrodoKEM/src"
    sha3 = source / "common/sha3"
    exe = work / "fixtures"
    driver = DRIVERS / "fixtures.c"
    run("gcc", *FLAGS, "-I", kem, driver, kem / "frodo1344.c",
        kem / "util.c", sha3 / "fips202.c", "-o", exe)
    seed = hashlib.shake_256(b"QUM FrodoKEM-1344-SHAKE fixture seed 0").digest(112)
    coins = hashlib.shake_256(b"QUM FrodoKEM-1344-SHAKE fixture coins 0").digest(96)
    data = run(exe, input=seed + coins, stdout=subprocess.PIPE).stdout
    if len(data) != 112 + 96 + 21520 + 43088 + 21696 + 4 * 32:
        raise ValueError("unexpected fixture length")
    print(f"seed SHA-256   {checksum(seed)}")
    print(f"coins SHA-256  {checksum(coins)}")
    print(f"output SHA-256 {checksum(data)}")
    if output is None:
        if data != (ROOT / "tests/data/frodokem/case0.bin").read_bytes():
            raise ValueError("fixture differs from the committed bytes")
    else:
        output.write_bytes(data)


def qualify(source, work):
    rsp = source / "FrodoKEM/KAT/PQCkemKAT_43088_shake.rsp"
    response = rsp.read_bytes()
    if checksum(response) != RSP_SHA256:
        raise ValueError("unexpected KAT SHA-256")
    records = []
    for block in response.decode("ascii").strip().split("\n\n"):
        if block.startswith("#"):
            continue
        count, *fields = [line.split(" = ", 1) for line in block.strip().splitlines()]
        if count != ["count", str(len(records))]:
            raise ValueError(f"unexpected KAT number: {count}")
        fields = [(field, bytes.fromhex(value)) for field, value in fields]
        if [(field, len(value)) for field, value in fields] != [
            ("seed", 48), ("pk", 21520), ("sk", 43088), ("ct", 21696), ("ss", 32)
        ]:
            raise ValueError(f"unexpected KAT field widths: {count}")
        records.append([value for _, value in fields])
    if len(records) != 100:
        raise ValueError(f"expected 100 KAT records, got {len(records)}")

    kat = source / "FrodoKEM/tests"
    exe = work / "kat_coins"
    run("gcc", *FLAGS, "-D_USE_OPENSSL_", "-I", kat, DRIVERS / "kat_coins.c",
        kat / "rng.c", source / "common/aes/aes_openssl.c", "-lcrypto", "-o", exe)
    draws = run(exe, input=b"".join(row[0] for row in records), stdout=subprocess.PIPE).stdout
    draw_len = 112 + 96
    if len(draws) != draw_len * len(records):
        raise ValueError("unexpected DRBG output length")
    replay = work / "replay.bin"
    with replay.open("wb") as out:
        for i, row in enumerate(records):
            out.write(draws[i * draw_len:(i + 1) * draw_len])
            out.write(b"".join(row[1:]))
    run("cargo", "test", "--locked", "--release", "--test", "frodokem", "upstream_kats",
        "--", "--ignored", "--exact", cwd=ROOT,
        env={**os.environ, "QUM_FRODOKEM_KATS": str(replay)})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("fixtures", "qualify"))
    parser.add_argument("--source", type=Path, help="already unpacked pinned archive")
    parser.add_argument("--output", type=Path, help="write generated fixtures to this path")
    args = parser.parse_args()
    if args.mode != "fixtures" and args.output is not None:
        parser.error("--output applies to fixtures only")
    target = ROOT / "target"
    target.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="frodo-reference-", dir=target) as directory:
        work = Path(directory)
        source = args.source
        if source is None:
            source = work / "upstream"
            source.mkdir()
            archive = work / "upstream.tar.gz"
            print(f"Fetching {ARCHIVE}", flush=True)
            with urllib.request.urlopen(ARCHIVE, timeout=60) as response, archive.open("wb") as out:
                while chunk := response.read(1 << 20):
                    out.write(chunk)
            run("tar", "-xf", archive, "--strip-components=1", "-C", source)
        if args.mode == "fixtures":
            fixtures(source.resolve(), work, args.output)
        else:
            qualify(source.resolve(), work)


if __name__ == "__main__":
    main()
