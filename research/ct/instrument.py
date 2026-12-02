"""Instrument just the extracted valid_tag_loop. Reject unclassified syntax."""
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
FUNS = HERE.parents[1] / "proofs/lean/Qum/Funs.lean"
HEADER = """def chacha.valid_tag_loop
  (t : Array Std.U8 16#usize) (input : Slice Std.U8) (diff : Std.U8)
  (i : Std.Usize) :
  Result Std.U8
  := do
  if i < 16#usize
  then"""


def instrument(source):
    body = source.split("\ndef chacha.valid_tag_loop\n", 1)[1].split("\n/--", 1)[0]
    body = "def chacha.valid_tag_loop\n" + body.rstrip()
    if not body.startswith(HEADER + "\n") or not body.endswith("\npartial_fixpoint"):
        raise ValueError("unexpected loop signature or control flow")
    header = HEADER.replace("chacha.valid_tag_loop", "traceLoop")
    header = header.replace("(i : Std.Usize) :", "(i : Std.Usize) (seen : List Event) :")
    header = header.replace("Result Std.U8", "Result (Std.U8 × List Event)")
    lines = [header, "    let seen := Event.guard true :: seen"]
    accesses = {("Array", "t"): "tagRead", ("Slice", "input"): "inputRead"}
    for line in body[len(HEADER) + 1:].splitlines():
        if m := re.fullmatch(r"    let \w+ ← (Array|Slice)\.index_usize (\w+) (\w+)", line):
            event = accesses[m[1], m[2]]
            lines.extend([f"    let seen := Event.{event} {m[3]}.val :: seen", line])
        elif re.fullmatch(r"    let \w+ ← lift \(\w+ (?:\^\^\^|\|\|\|) \w+\)", line):
            lines.append(line)
        elif re.fullmatch(r"    let \w+ ← \w+ \+ 1#usize", line):
            lines.append(line)
        elif re.fullmatch(r"    chacha\.valid_tag_loop \w+ \w+ \w+ \w+", line):
            lines.append(line.replace("chacha.valid_tag_loop", "traceLoop") + " seen")
        elif line == "  else ok diff":
            lines.append("  else ok (diff, (Event.guard false :: seen).reverse)")
        elif line == "partial_fixpoint":
            lines.append(line)
        else:
            raise ValueError(f"unclassified operation: {line}")
    return "\n".join(lines)


if __name__ == "__main__":
    template = (HERE / "TagTrace.lean.in").read_text()
    print(template.replace("-- INSERT TRACED DEFINITION", instrument(FUNS.read_text())))
