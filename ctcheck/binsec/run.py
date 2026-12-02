#!/usr/bin/env python3
"""Qualify and archive the x86-64 release CLI and standalone cryptographic probes."""
import argparse
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from time import monotonic

from layout import Image, output, unique
from regions import CASES, FRODOKEM_CASES, MLDSA_CASES, MLKEM1024_CASES, configure

HERE = Path(__file__).resolve().parent
WORK = HERE / ".work"
ROOT = HERE.parents[1]
TARGET = "x86_64-unknown-linux-gnu"
COMPILER = "ac68faa20c58cbccd01ee7208bf3b6e93a7d7f96"


def checker_options(depth):
    return ["-sse", "-checkct", "-smt-solver", "z3:smtlib",
            "-sse-depth", str(depth), "-sse-timeout", "120"]


OPTIONS = checker_options(40_000)
# The longest ML-DSA path covers all 60 iterations of SampleInBall's scan.
MLDSA_OPTIONS = checker_options(800_000)
FRODOKEM_OPTIONS = checker_options(200_000)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def dump(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")


def parse(log, rc, region):
    def match(pattern):
        return unique(re.findall(pattern, log, re.M), pattern)

    def count(label):
        return int(match(r"^\s*" + re.escape(label) + r"\s+(\d+)$"))

    def checks(label):
        return list(map(int, match(r"^\[checkct:info\] (\d+) / (\d+) " + label + " checks pass$")))

    status, seconds = match(r"^\[checkct:result\] Program status is : (\w+) \(([\d.]+)\)$")
    reached = [int(pc, 16) for pc in re.findall(r"Path \d+ reached address (0x[\da-fA-F]+)", log)]
    leaks = [int(pc, 16) for pc in re.findall(r"Instruction (0x[\da-fA-F]+) has [^\n]+? leak", log)]
    row = dict(checker_status=status, checker_seconds=float(seconds), reached=reached,
               leaks=leaks, paths=count("total paths"), explored=count("completed/cut paths"),
               pending=count("pending paths"), discontinued=count("discontinued paths"),
               failed_assertions=count("failed assertions"), static=count("visited instructions (static)"),
               unrolled=count("visited instructions (unrolled)"),
               control=checks("control flow"), memory=checks("memory access"))
    # Require every path to reach a reviewed stop. A cut, decoder failure,
    # truncated transcript, solver unknown or unvisited goal cannot qualify.
    exhaustive = (rc == 0 and sorted(reached) == sorted(region.ends)
                  and len(reached) == row["paths"] == row["explored"]
                  and row["pending"] == row["discontinued"] == row["failed_assertions"] == 0
                  and "Exploration is incomplete" not in log)
    row["exhaustive"] = exhaustive
    row["status"] = "unknown"
    if leaks:
        row["status"] = "finding"
    elif (exhaustive and status == "secure" and
          all(passed == total for passed, total in (row["control"], row["memory"]))):
        row["status"] = "completed"
    return row


def analyze(case, image, folder):
    start = monotonic()
    row = {"status": "unknown", "accepted": False}
    try:
        region = configure(image, case)
        row.update(entry=region.entry, expected_ends=region.ends, expected_leak=region.leak)
        cfg = folder / f"{case}.cfg"
        cfg.write_text(region.script(load_rodata=case != "leaky-control"))
        log = folder / f"{case}.log"
        with log.open("w") as f:
            options = (MLDSA_OPTIONS if case in MLDSA_CASES else
                       FRODOKEM_OPTIONS if case in FRODOKEM_CASES else OPTIONS)
            result = subprocess.run(["binsec", *options, "-sse-script", cfg, image.elf],
                                    stdout=f, stderr=subprocess.STDOUT, timeout=150)
        transcript = log.read_text()
        row["exit"] = result.returncode
        row.update(parse(transcript, result.returncode, region))
        if region.leak is not None:
            row["accepted"] = (row["status"] == "finding" and row["exhaustive"]
                               and row["checker_status"] == "insecure" and row["leaks"] == [region.leak]
                               and row["control"][1] - row["control"][0] == 1
                               and row["memory"][0] == row["memory"][1])
        elif case == "ntt-avx512":
            # The leaf zeroes xmm0 before its first EVEX store through rdi.
            cut = re.fullmatch(r'\[sse:error\] Cut path 0 \(uninterpreted "KO"\) @ (0x[\da-f]+)',
                               next((line for line in transcript.splitlines() if "Cut path" in line), ""))
            row["reason"] = "unsupported EVEX vmovups storing zmm0" if cut else "unexpected checker stop"
            row["accepted"] = (row["status"] == "unknown" and not row["reached"]
                               and row["discontinued"] == 1 and row["explored"] == row["pending"] == 0
                               and row["failed_assertions"] == 0 and row["exit"] == 0
                               and row["checker_status"] == "unknown" and row["static"] == 2
                               and cut is not None and int(cut[1], 16) == region.entry + 4)
        else:
            row["accepted"] = row["status"] == "completed"
    except (ValueError, KeyError, OSError, subprocess.SubprocessError) as error:
        row["reason"] = str(error)
    row["wall_seconds"] = round(monotonic() - start, 3)
    print(f"{case:23} {row['status']:10} {'ok' if row['accepted'] else 'FAIL'}"
          f"  {row.get('reason', '')}", flush=True)
    return row


def environment():
    switch = WORK / "opam/ct"
    lib = switch / "lib"
    # Dune embeds the original install path, which can be stale after relocation.
    os.environ.update(LC_ALL="C", OPAMROOT=str(WORK / "opam"), OPAMSWITCH="ct",
                      DUNE_DIR_LOCATIONS=f"binsec:lib:{lib / 'binsec'}", OCAMLPATH=str(lib))
    os.environ["PATH"] = os.pathsep.join(map(str, [switch/"bin", WORK/"solver", os.environ["PATH"]]))
    versions = {pkg: output("opam", "list", "--installed", "--short", "--columns=version", pkg)
                for pkg in ("binsec", "unisim_archisec")}
    if versions != {"binsec": "0.11.3", "unisim_archisec": "0.0.14"}:
        raise ValueError(f"unexpected tool versions {versions}")
    for name, binary in (("binsec", switch/"bin/binsec"), ("z3", WORK/"solver/z3")):
        if shutil.which(name) != str(binary):
            raise ValueError(f"missing worktree-local {name}; run install.sh")
        versions[name + "_sha256"] = digest(binary)
    versions.update(z3=output("z3", "--version"), binsec_version=output("binsec", "-version"),
                    objdump=output("objdump", "--version").splitlines()[0])
    if versions["z3"] != "Z3 version 4.15.4 - 64 bit" or versions["binsec_version"] not in (
            "Binsec version %VERSION%", "Binsec version 0.11.3"):
        raise ValueError(f"unexpected executables {versions}")
    return versions


def build_image(folder, target, name, command, crate, cargo_output):
    # Use a fresh target for each ELF so the CLI's build has its ordinary
    # feature resolution and both compiler invocations appear in the log.
    log_path = folder / ("build.log" if name == "qum" else f"{name}-build.log")
    with log_path.open("w") as log:
        subprocess.run([*command, "--target-dir", target], stdout=log, stderr=subprocess.STDOUT, check=True)
    shutil.copy2(Path(target) / cargo_output, folder / name)
    codegen = {}
    for line in log_path.read_text().splitlines():
        if (" --crate-name qum " in line or f" --crate-name {crate} " in line) and "Running `" in line:
            kind = unique(re.findall(r" --crate-type (lib|bin) ", line), "crate type")
            flags = re.findall(r" -C ([^ ]+)", line)
            codegen[kind] = [flag for flag in flags if not flag.startswith(("metadata=", "extra-filename="))]
    if set(codegen) != {"lib", "bin"}:
        raise ValueError(f"missing compiler invocations for {name} in verbose build log")
    return codegen


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, help="new archive directory (default: unique local run)")
    args = parser.parse_args()
    os.chdir(ROOT)
    WORK.mkdir(exist_ok=True)
    folder = args.out.resolve() if args.out else Path(tempfile.mkdtemp(prefix="run-", dir=WORK))
    if args.out:
        folder.mkdir(parents=True)  # never overwrite evidence
    print(folder, flush=True)
    report = {"schema": 3, "date_utc": datetime.now(timezone.utc).isoformat(), "leaves": {}}
    result_file = folder / "results.json"
    try:
        report["tools"] = environment()
        rustc = output("rustc", "-vV")
        report.update(rustc=rustc, commit=output("git", "rev-parse", "HEAD"),
                      target=TARGET, cargo=output("cargo", "-V"), checker_options=OPTIONS,
                      mldsa_checker_options=MLDSA_OPTIONS, frodokem_checker_options=FRODOKEM_OPTIONS)
        if f"commit-hash: {COMPILER}\n" not in rustc or f"host: {TARGET}\n" not in rustc:
            raise ValueError("compiler/host changed; re-audit release ABI")
        # No user rustflags, custom compiler/target or feature overrides.
        for key in os.environ:
            if ((key in ("RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "RUSTC", "RUSTC_WRAPPER",
                         "RUSTC_WORKSPACE_WRAPPER", "CARGO_BUILD_TARGET", "CARGO_BUILD_RUSTFLAGS")
                 or key.startswith(("CARGO_PROFILE_RELEASE_", "CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_")))
                    and os.environ[key]):
                raise ValueError(f"unexpected build override {key}")
        os.environ["CARGO_ENCODED_RUSTFLAGS"] = ""
        build = ["cargo", "build", "--locked", "--release", "--bin", "qum", "-vv"]
        mlkem1024_build = ["cargo", "build", "--locked", "--release", "--example", "binsec_mlkem1024", "-vv"]
        mldsa_build = ["cargo", "build", "--locked", "--release", "--example", "binsec_mldsa", "-vv"]
        frodokem_build = ["cargo", "build", "--locked", "--release", "--example", "binsec_frodokem", "-vv"]
        report.update(build=build, mlkem1024_build=mlkem1024_build, mldsa_build=mldsa_build,
                      frodokem_build=frodokem_build, rustflags=[],
                      target_features=[line.split('"')[1]
                      for line in output("rustc", "--print", "cfg", "--target", TARGET).splitlines()
                      if line.startswith('target_feature="')], lock_sha256=digest(ROOT/"Cargo.lock"))
        with tempfile.TemporaryDirectory(dir=folder) as target:
            report["codegen"] = build_image(folder, Path(target)/"cli", "qum",
                                         build, "qum", "release/qum")
            report["mlkem1024_codegen"] = build_image(folder, Path(target)/"standalone", "binsec_mlkem1024",
                                         mlkem1024_build, "binsec_mlkem1024", "release/examples/binsec_mlkem1024")
            report["mldsa_codegen"] = build_image(folder, Path(target)/"mldsa", "binsec_mldsa",
                                         mldsa_build, "binsec_mldsa", "release/examples/binsec_mldsa")
            report["frodokem_codegen"] = build_image(folder, Path(target)/"frodokem", "binsec_frodokem",
                                         frodokem_build, "binsec_frodokem", "release/examples/binsec_frodokem")
        subprocess.run(["as", "--64", "-o", folder/"control.o", HERE/"control.S"], check=True)
        subprocess.run(["ld", "-e", "leaky", "-o", folder/"control", folder/"control.o"], check=True)
        report.update(elf_sha256=digest(folder/"qum"),
                      mlkem1024_elf_sha256=digest(folder/"binsec_mlkem1024"),
                      mldsa_elf_sha256=digest(folder/"binsec_mldsa"),
                      frodokem_elf_sha256=digest(folder/"binsec_frodokem"),
                      control_sha256=digest(folder/"control"))
        scripts = folder/"scripts"
        scripts.mkdir()
        report["scripts"] = {}
        for path in sorted(HERE.iterdir()):
            if path.suffix in (".py", ".S", ".sh", ".rs") or path.name == "layouts.json":
                shutil.copy2(path, scripts)
                report["scripts"][path.name] = digest(path)
        image, control = Image(folder/"qum"), Image(folder/"control")
        mlkem1024 = Image(folder/"binsec_mlkem1024", scope="mlkem1024/")
        mldsa = Image(folder/"binsec_mldsa", scope="mldsa/")
        frodokem = Image(folder/"binsec_frodokem", scope="frodokem/")
        targets = dict.fromkeys(MLKEM1024_CASES, mlkem1024)
        targets.update(dict.fromkeys(MLDSA_CASES, mldsa))
        targets.update(dict.fromkeys(FRODOKEM_CASES, frodokem))
        targets["leaky-control"] = control
        for case in CASES:
            report["leaves"][case] = analyze(case, targets.get(case, image), folder)
            dump(result_file, report)
        report["accepted"] = all(row["accepted"] for row in report["leaves"].values())
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        report.update(accepted=False, error=str(error))
        print(error, file=sys.stderr)
    dump(result_file, report)
    return 0 if report["accepted"] else 1


if __name__ == "__main__":
    sys.exit(main())
