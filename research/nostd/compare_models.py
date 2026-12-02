"""Compare declarations in the pinned generator's split Lean output by name."""
from pathlib import Path
import re

root = Path(__file__).resolve().parents[2]


def declarations(path):
    # Drop documentation, keep annotations with their declaration, and ignore order.
    text = re.sub(r"/-.*?-/", "", path.read_text(), flags=re.S)
    text = re.sub(r"--[^\n]*", "", text)
    text = text.split("namespace qum\n", 1)[1].rsplit("end qum", 1)[0]
    starts = list(re.finditer(r"^(?:@\[[^\n]+\]\s*)*(?:def|inductive|structure) (\S+)", text, re.M))
    result = {}
    for index, match in enumerate(starts):
        end = starts[index + 1].start() if index + 1 < len(starts) else len(text)
        name = match[1]
        assert name not in result, name
        result[name] = " ".join(text[match.start():end].split())
    return result


for profile in ("core", "alloc"):
    for module in ("Funs", "Types"):
        default = declarations(root / f"proofs/lean/Qum/{module}.lean")
        subset = declarations(root / f"target/nostd-extract/{profile}/Qum/{module}.lean")
        differences = {
            name for name, decl in subset.items()
            if default[name].replace("simd.x86.dispatch", "simd.dispatch") != decl
        }
        print(profile, module, len(subset), "retained declarations, differences:", sorted(differences))
        assert differences == ({"Error"} if module == "Types" else set())
