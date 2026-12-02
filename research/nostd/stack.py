"""Estimate the longest direct-call path in the linked ELF, including tail branches."""
from functools import cache
from pathlib import Path
import re
import sys

directory = Path(sys.argv[1])
riscv = sys.argv[2].startswith("riscv")
frames = {}
entries = (directory / "combined.frames").read_text()
for names, size in re.findall(r"Functions: \[([^\]]+)\]\s+Size: (0x[0-9A-Fa-f]+)", entries):
    for name in names.split(", "):
        frames[name] = int(size, 16)

sizes = {}
for line in (directory / "combined.symbols").read_text().splitlines():
    fields = line.split()
    if len(fields) == 4 and fields[2] in ("t", "T", "w", "W"):
        sizes[fields[3]] = int(fields[1], 16)

edges = {}
indirect = set()
for line in (directory / "combined.dis").read_text().splitlines():
    label = re.fullmatch(r"([0-9a-f]+) <(.+)>:", line)
    if label:
        start, name = int(label[1], 16), label[2]
        edges[name] = set()
        continue
    insn = re.match(r"\s*([0-9a-f]+):\s+(\S+)\s+(.*)", line)
    if not insn or int(insn[1], 16) >= start + sizes[name]:
        continue  # skip inter-function alignment
    op, arg = insn[2].split(".")[0], insn[3]
    if riscv:
        # Linker relaxation resolves the auipc/jalr calls to jal or j.
        if op in ("jalr", "jr") and arg.strip() not in ("ra", "zero, 0(ra)"):
            indirect.add(name)
        branch = op.startswith("b") or op in ("j", "jal")
    else:
        if (op in ("blx", "bx") and arg.strip() != "lr") or op in ("tbb", "tbh"):
            indirect.add(name)
        if op in ("mov", "ldr", "add") and arg.startswith("pc,"):
            indirect.add(name)
        branch = op.startswith("b") or op in ("cbz", "cbnz")
    if branch:
        target = re.search(r"0x([0-9a-f]+) <([^>]+)>", arg)
        if target and not start <= int(target[1], 16) < start + sizes[name]:
            edges[name].add(target[2])

@cache
def deepest(name):
    if name in indirect:
        raise ValueError(f"inspect indirect control flow in {name}")
    # Counting a tail branch as an ordinary call can overestimate the live frames.
    tail, path = max((deepest(child) for child in edges[name]), default=(0, []))
    return frames[name] + tail, [name] + path

for root in sys.argv[3:]:
    usage, path = deepest(root)
    print(f"{root} {usage} bytes", " -> ".join(f"{n}({frames[n]})" for n in path))
