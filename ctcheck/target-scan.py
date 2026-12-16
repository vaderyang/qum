#!/usr/bin/env python3
"""Check reviewed control flow and reject integer division in secret-handling code."""

import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass, field
from hashlib import sha256
import json
from pathlib import Path
import re
import sys


FORMATS = {
    "x86_64": "elf64-x86-64",
    "thumbv7em-none-eabihf": "elf32-littlearm",
    "riscv32imac-unknown-none-elf": "elf32-littleriscv",
    "wasm32-unknown-unknown": "wasm",
}
KEY_UNLOCK = "qum::keys::_$LT$impl$u20$qum..keys..wire..SecretKey$GT$::unlock"
REQUIRED = {
    "qum::chacha::aead_open": 1,
    "qum::chacha::open_masked": 1,
    "qum::envelope::scan": 1,
    "qum::envelope::scan_stanza": 1,
    "qum::envelope::select_key": 1,
    "qum::frodokem::keygen_internal": 1,
    "qum::frodokem::encaps_internal": 1,
    "qum::frodokem::decaps_internal": 1,
    "qum::frodokem::sample_word": 1,
    "qum::frodokem::sample_matrix": 2,
    "qum::frodokem::generate_row": 1,
    "qum::frodokem::dot_row": 1,
    "qum::frodokem::add_scaled_row": 2,
    "qum::frodokem::product_as": 1,
    "qum::frodokem::product_sa": 1,
    "qum::frodokem::product_sb": 1,
    "qum::frodokem::recover_product": 1,
    "qum::frodokem::pack": 3,
    "qum::frodokem::unpack_row": 3,
    "qum::frodokem::add_encoding": 1,
    "qum::frodokem::decode": 1,
    "qum::frodokem::select_key": 1,
    "qum::implicit_rejection::ct_select": 2,
    "qum::keys::wire::SecretKey::from_seed": 1,
    "qum::kpke::compress_poly": 5,
    "qum::mldsa::sampling::sample_in_ball": 1,
    "qum::mldsa::matrix_product_row": 1,
    "qum::mldsa::arith::ntt": 1,
    "qum::mldsa::arith::ntt_inv": 1,
    "qum::slhdsa::hash_message": 1,
    "qum::slhdsa::sign_inner": 1,
    "qum::slhdsa::slh_keygen_internal": 1,
    "qum::slhdsa::tree::chain": 1,
    "qum::slhdsa::tree::hash_address": 1,
    "qum::slhdsa::tree::wots_digits": 1,
    "qum::ntt::ntt": 1,
    "qum::ntt::ntt_inv": 1,
    "qum::ntt::multiply_ntts_dispatched": 1,
    "qum::x25519::x25519": 1,
    "qum::x25519::extend": 1,
    "qum::v3::encrypt_using": 1,
    "qum::v3::sign_trailer": 1,
}
PATTERNS = (
    r"qum::chacha::(?:aead_open|open_masked|valid_tag|tag)",
    r"qum::envelope::(?:scan|scan_stanza|select_key)",
    re.escape(KEY_UNLOCK),
    r"qum::implicit_rejection::(?:ct_select|ciphertext_diff)",
    r"qum::keys::wire::(?:SecretKey::(?:from_seed|generate)|SigningProfile::expand|expand_ml_dsa)",
    r"qum::frodokem::\w+",
    r"qum::primitives::wipe_matrix",
    r"qum::kpke::compress_poly",
    r"qum::ntt::\w+",
    r"qum::x25519::\w+",
    r"qum::poly1305::\w+",
    r"qum::mldsa::sampling::(?:at_least|ball_index|ball_insert|select|sample_in_ball)",
    r"qum::mldsa::matrix_product_row",
    r"qum::mldsa::arith::(?:ntt\w*|reduce\w*|mul_q|fold_q|add_q|sub_q|product|add_product)",
    r"qum::slhdsa::(?:hash_message|sign_inner|sign_with_randomness|slh_keygen_internal)",
    r"qum::slhdsa::tree::(?:chain|hash_address|wots_digits)",
    r"qum::simd::x86::avx(?:2|512)",
    r"qum::wide::\w+",
    r"qum::v3::(?:encrypt_using|encrypt_bytes|encrypt_bytes_derand_with_composite_hedging"
    r"|sign_trailer|sign_composite|sign_ml_dsa)",
    r"qum::v3_bytes::generate_seed",
)
SELECTED = re.compile("|".join(PATTERNS))
# Signing has a released retry decision and target-specific data predication.
# Check it and its ML-DSA helpers for division independently of the branch ledger.
DIVISION_ONLY = re.compile(
    r"qum::mldsa::(?:sign(?:_\w+)?|keygen(?:_internal)?|commitment_hash|message_hash|ntt_vector"
    r"|(?:arith|codec|sampling)::\w+)"
)
DIVISION_REQUIRED = ("qum::mldsa::sign_core", "qum::mldsa::sign_internal", "qum::mldsa::keygen_internal")
SYMBOL_SUFFIX = re.compile(r"::h[0-9a-f]{16}(?=$|\s|\+|\.)")
LLVM_SUFFIX = re.compile(r"(?: \(\.llvm\.\d+\)|\.llvm\.\d+)")
SYMBOL = re.compile(r"^([0-9a-f]+) <(.+)>:$")
INSTRUCTION = re.compile(r"^\s*([0-9a-f]+):\s+([0-9a-f ]+)\t(\S+)(.*)$")
RELOCATION = re.compile(r"^\s*([0-9a-f]+):\s+(R_\S+)\s+(.+)$")
CONDITIONAL = {
    "elf64-x86-64": re.compile(r"j(?!mp)[a-z]+|loop\w*|cmov\w+"),
    "elf32-littlearm": re.compile(
        r"b(?:eq|ne|hs|lo|mi|pl|vs|vc|hi|ls|ge|lt|gt|le|cs|cc)(?:\.[nw])?|"
        r"cbnz|cbz|it[te]{0,3}|tbb|tbh"
    ),
    "elf32-littleriscv": re.compile(
        r"(?:c\.)?b(?:eqz?|nez?|ltu?|geu?|gtu?|leu?|ltz|gez|gtz|lez)|czero\.(?:eqz|nez)"
    ),
    # The pinned llvm-objdump prints the untyped select opcode as f32.select.
    "wasm": re.compile(r"if|br_if|br_table|br_on_\w+|select(?:_t)?|f32\.select"),
}
DIVISION = {
    "elf64-x86-64": re.compile(r"i?div[bwlq]?"),
    "elf32-littlearm": re.compile(
        r"[su]div(?:eq|ne|cs|hs|cc|lo|mi|pl|vs|vc|hi|ls|ge|lt|gt|le|al)?(?:\.[nw])?"
    ),
    "elf32-littleriscv": re.compile(r"(?:div|rem)u?w?"),
    "wasm": re.compile(r"i(?:32|64)\.(?:div|rem)_[su]"),
}
DIVISION_HELPER = re.compile(
    r"\b(?:__aeabi_(?:u?idiv(?:mod)?|u?ldivmod)|__u?(?:div(?:mod)?|mod)(?:si|di|ti)[34])\b"
)
PUBLIC_DIVISIONS = {
    ("wasm32-unknown-unknown", "qum::frodokem::product_as"): {
        "0x87:i32.div_u": "Public row counter in the row-major error offset",
        "0x91:i32.div_u": "Public column-loop offset in the row-major error index",
    },
    ("wasm32-unknown-unknown", "qum::x25519::x25519"): {
        "0xa8:i32.div_u": "Public bit counter divided by the limb width during decoding",
        "0x55ac:i32.div_u": "Public bit counter divided by the limb width during encoding",
    },
}


@dataclass
class Function:
    name: str
    start: int
    format: str
    cursor: int | None = None
    code: list[str] = field(default_factory=list)
    decisions: list[str] = field(default_factory=list)
    divisions: list[str] = field(default_factory=list)

    def read(self, line):
        if line.lstrip().startswith("#"):
            return  # LLVM may print the resolved relocation on a separate line.
        if line.lstrip().startswith(".local ") and self.format == "wasm" and not self.code:
            self.code.append(line.strip())
            return
        if reloc := RELOCATION.fullmatch(line):
            addr, kind, target = reloc.groups()
            offset = int(addr, 16) - self.start
            # LLVM's suffix identifies the codegen unit, not the callee or
            # its monomorphization. Keep the Rust symbol's hash and addend.
            self.code.append(f"{offset:x} {kind} {LLVM_SUFFIX.sub('', target)}")
            if helper := DIVISION_HELPER.search(target):
                self.divisions.append(f"{offset:#x}:{helper[0]}")
            return
        insn = INSTRUCTION.fullmatch(line)
        if insn is None or "<unknown>" in line:
            raise ValueError(f"{self.name}: undecoded instruction {line.strip()}")
        addr, raw, op, operands = insn.groups()
        pc = int(addr, 16)
        if self.cursor is None:
            if pc < self.start or (self.format != "wasm" and pc != self.start):
                raise ValueError(f"{self.name}: text starts outside its symbol")
        elif self.cursor != pc:
            raise ValueError(f"{self.name}: instruction gap at {self.cursor:#x}")
        raw = bytes.fromhex(raw.replace(" ", ""))
        self.cursor = pc + len(raw)
        self.code.append(f"{pc - self.start:x} {raw.hex()}")
        if CONDITIONAL[self.format].fullmatch(op):
            self.decisions.append(f"{pc - self.start:#x}:{op}")
        if DIVISION[self.format].fullmatch(op):
            self.divisions.append(f"{pc - self.start:#x}:{op}")
        if helper := DIVISION_HELPER.search(operands):
            self.divisions.append(f"{pc - self.start:#x}:{helper[0]}")

    def record(self):
        if self.cursor is None:
            raise ValueError(f"empty symbol {self.name}")
        return {"sha256": sha256("\n".join(self.code).encode()).hexdigest(),
                "decisions": self.decisions, "divisions": self.divisions}


def inventory(path, expected_format):
    found = defaultdict(list)
    function = None
    seen_format = None
    for line in path.read_text().splitlines():
        if ":\tfile format " in line:
            seen_format = line.split()[-1]
            if seen_format != expected_format:
                raise ValueError(f"{path.name}: unexpected file format {seen_format}")
        if symbol := SYMBOL.fullmatch(line):
            function = None
            addr, name = symbol.groups()
            name = SYMBOL_SUFFIX.sub("", LLVM_SUFFIX.sub("", name))
            if SELECTED.fullmatch(name) or DIVISION_ONLY.fullmatch(name):
                function = Function(name, int(addr, 16), expected_format)
                found[name].append(function)
        elif not line and function is not None and expected_format == "wasm" and function.cursor is None:
            continue  # The Wasm disassembler can insert a blank before the first instruction.
        elif not line or line.startswith("Disassembly of section "):
            function = None
        elif function is not None:
            function.read(line)
    if seen_format is None or not found:
        raise ValueError(f"{path.name}: no disassembled release symbols")
    return {name: [f.record() for f in functions] for name, functions in sorted(found.items())}


def check_required(artifact, functions):
    required = REQUIRED.copy()
    required[KEY_UNLOCK] = 1
    required["qum::v3::encrypt_bytes_derand_with_composite_hedging"] = 1
    if artifact == "x86_64":
        # ChaCha20 and NTT multiplication have separate specializations.
        # Poly1305 runs in the shared scalar tag body.
        required.update({"qum::chacha::tag": 1, "qum::simd::x86::avx2": 2, "qum::simd::x86::avx512": 2})
        required["qum::v3::encrypt_bytes"] = 1
    else:
        required["qum::poly1305::authenticate"] = 1
    for name, count in required.items():
        actual = len(functions.get(name, []))
        if actual < count:
            raise ValueError(f"{artifact}: {name} has {actual} bodies, expected at least {count}")


def check(artifact, actual, reviewed):
    check_required(artifact, actual)
    if actual.keys() != reviewed.keys():
        raise ValueError(f"{artifact}: symbol inventory changed: {sorted(actual.keys() ^ reviewed.keys())}")
    for name, bodies in actual.items():
        expected = Counter()
        for body in reviewed[name]:
            offsets = [token for reason, group in body["public"].items() if reason.strip() for token in group.split()]
            if len(offsets) != len(set(offsets)):
                raise ValueError(f"{artifact}: duplicate decisions for {name}")
            expected[body["sha256"], tuple(sorted(offsets))] += 1
        observed = Counter((b["sha256"], tuple(sorted(b["decisions"]))) for b in bodies)
        if expected != observed:
            details = ", ".join(f"{digest[:12]} ({' '.join(offsets)})" for digest, offsets in observed)
            raise ValueError(f"{artifact}: unreviewed code or decisions in {name}: {details}")
    print(f"{artifact}: {sum(map(len, actual.values()))} function bodies checked")


def check_divisions(artifact, functions):
    for name in DIVISION_REQUIRED:
        if name not in functions:
            raise ValueError(f"{artifact}: missing division scan symbol {name}")
    for name, bodies in functions.items():
        allowed = PUBLIC_DIVISIONS.get((artifact, name), {})
        for body in bodies:
            unexpected = [division for division in body["divisions"] if division not in allowed]
            if unexpected:
                raise ValueError(f"{artifact}: integer division in {name}: {' '.join(unexpected)}")
    print(f"{artifact}: {sum(map(len, functions.values()))} function bodies passed the division check")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("disassembly", type=Path)
    parser.add_argument("--inspect", action="store_true", help="print decisions and divisions for manual review")
    args = parser.parse_args()
    try:
        observed = {name: inventory(args.disassembly / f"{name}.asm", fmt) for name, fmt in FORMATS.items()}
        if args.inspect:
            print(json.dumps(observed, indent=2))
            return 0
        reviewed = json.loads(Path(__file__).with_name("target-branches.json").read_text())
        if reviewed.keys() != observed.keys():
            raise ValueError("target inventory changed")
        for name, functions in observed.items():
            check_divisions(name, functions)
        for name, functions in observed.items():
            check(name, {symbol: bodies for symbol, bodies in functions.items() if SELECTED.fullmatch(symbol)},
                  reviewed[name])
    except (OSError, TypeError, KeyError, ValueError) as error:
        print(f"target scan: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
