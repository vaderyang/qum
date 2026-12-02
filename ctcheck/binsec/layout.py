"""Locate the reviewed instructions in a linked x86-64 ELF (GNU binutils)."""
from dataclasses import dataclass
from functools import cached_property
import hashlib
import json
from pathlib import Path
import re
import subprocess


def output(*args):
    return subprocess.check_output(args, text=True).strip()


def unique(items, what):
    if len(items) != 1:
        raise ValueError(f"expected one {what}, found {len(items)}")
    return items[0]


def rust_name(name):
    prefix = "_ZN" + "".join(str(len(s)) + s for s in name.split("::"))
    return prefix + r"17h[\da-f]{16}E(?:\.llvm\.\d+)?"


@dataclass
class Function:
    elf: Path
    address: int
    size: int
    name: str

    @cached_property
    def code(self):
        asm = output("objdump", "-dw", "-Mintel", f"--start-address={self.address}",
                     f"--stop-address={self.address+self.size}", self.elf)
        rows = re.findall(r"^\s*([a-f0-9]+):\t([\da-f ]+)\t([^\n]+)", asm, re.M)
        code = {}
        cursor = self.address
        for pc, raw, ins in rows:
            if int(pc, 16) != cursor:
                raise ValueError(f"disassembly gap at {cursor:#x}")
            encoded = bytes.fromhex(raw)
            code[cursor] = (encoded, ins.strip())
            cursor += len(encoded)
        if cursor != self.address + self.size:
            raise ValueError(f"incomplete disassembly of {self.name}")
        return code

    def pc(self, offset):
        pc = self.address + offset
        if pc not in self.code:
            raise ValueError(f"{self.name}+{offset:#x} is not an instruction boundary")
        return pc

    def digest(self):
        # Hash machine encodings at instruction boundaries. Remove only the
        # rel32 displacement in RIP operands and cross-function calls/jumps.
        # Keep external direct target names. BINSEC loads actual rodata.
        rows = []
        for pc, (encoded, ins) in self.code.items():
            target = None
            kind = ""
            if "[rip" in ins:
                target = int(unique(re.findall(r"#\s*([\da-f]+)\b", ins), "RIP target"), 16)
                kind = "rip"
            else:
                direct = re.fullmatch(r"(?:call|j\w+)\s+([\da-f]+) <(.+)>", ins)
                if direct and not self.address <= int(direct[1], 16) < self.address + self.size:
                    target = int(direct[1], 16)
                    kind = re.sub(r"17h[0-9a-f]{16}E(?:\.llvm\.\d+)?", "E", direct[2])
            if target is not None:
                disp = (target - pc - len(encoded)).to_bytes(4, "little", signed=True)
                if encoded.count(disp) != 1:
                    raise ValueError(f"ambiguous or unexpected relocation at {pc:#x}")
                encoded = encoded.replace(disp, bytes(4))
            rows.append(f"{encoded.hex()} {kind}")
        return hashlib.sha256("\n".join(rows).encode()).hexdigest()


class Image:
    def __init__(self, elf, scope=""):
        self.elf = elf
        self.scope = scope
        self.lock = json.loads(Path(__file__).with_name("layouts.json").read_text())
        self.symbols = [Function(elf, int(pc, 16), int(size, 16), name)
                        for pc, size, name in re.findall(r"^(\w+) (\w+) [tT] (.+)$",
                            output("nm", "-nS", elf), re.M)]

    def checked(self, fn, key):
        key = self.scope + key
        if fn.digest() != self.lock[key]:
            raise ValueError(f"{key}: instruction layout changed; re-audit the ABI and region")
        return fn

    def function(self, name):
        matches = [f for f in self.symbols if f.name == name or re.fullmatch(rust_name(name), f.name)]
        if len(matches) > 1:
            # The multi-KEM CLI links both const-generic monomorphizations.
            # A qualified fingerprint identifies the exact instruction sequence for this scope.
            matches = [f for f in matches if f.digest() == self.lock[self.scope + name]]
        return self.checked(unique(matches, name), name)

    def callee(self, caller, offset, name, key):
        _, insn = caller.code[caller.pc(offset)]
        match = re.fullmatch(r"call\s+([\da-f]+) <" + rust_name(name) + ">", insn)
        if match is None:
            raise ValueError(f"{caller.name}+{offset:#x}: missing direct call to {name}")
        matches = [f for f in self.symbols if f.address == int(match[1], 16)
                   and re.fullmatch(rust_name(name), f.name)]
        return self.checked(unique(matches, name), key)

    def specialization(self, caller, backend):
        fn = self.function(caller)
        label = rust_name(f"qum::simd::x86::{backend}")
        target = unique([int(m[1], 16) for _, ins in fn.code.values()
                         if (m := re.fullmatch(r"call\s+([\da-f]+) <" + label + ">", ins))],
                        f"{caller} call to {backend}")
        return self.checked(unique([f for f in self.symbols if f.address == target
                                    and re.fullmatch(label, f.name)], backend), f"{caller}/{backend}")
