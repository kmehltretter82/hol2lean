"""Split CakeML's parmove script into definitions and traced proofs."""

import hashlib
from pathlib import Path
import re
import sys

source, out = map(Path, sys.argv[1:])
text = source.read_text()
if hashlib.sha256(text.encode()).hexdigest() != (
        "dacf4f94f5892c3165ce2171e610c07f47954ed7f23fb5a9e4371a1cb03e5e4b"):
    raise ValueError("Unexpected parmoveScript.sml")
target = "parmove_correct"
proof = re.compile(r"^Theorem (\w+)(?:\[(.*?)\])?:\n.*?^QED\n", re.M | re.S)
end, = (m.end() for m in proof.finditer(text) if m[1] == target)
text = text[:end]
header = text[text.index("Theory parmove"):text.index("(* Non-deterministic")]
body = text[text.index("(* Non-deterministic"):]
# Induction principles come from the definitions theory in the second file.
fetched = re.compile(r'^val \w+ = theorem"\w+";\n', re.M)
# These two are used only by proofs.
tools = re.compile(r"^val (?:not_or|tac) =.*?(?=^(?:Theorem|Definition|val) )", re.M | re.S)
overload = re.search(r"^Overload NoRead\[local\].*\n", body, re.M).group()

def local(m):
    """Keep statement and proof verbatim. Export only the target."""
    if m[1] == target:
        return m.group()
    attributes = ",".join(dict.fromkeys(["local", *(m[2] or "").split(",")])).strip(",")
    return f"Theorem {m[1]}[{attributes}]:\n" + m.group().split(":\n", 1)[1]

defs = tools.sub("", fetched.sub("", proof.sub("", body)))
proofs = "\n".join(local(m) if m.re is proof else m.group()
                   for m in sorted([*proof.finditer(body), *tools.finditer(body)],
                                   key=lambda m: m.start()))
out.mkdir(parents=True, exist_ok=True)
(out / "parmoveDefsScript.sml").write_text(header.replace("parmove", "parmoveDefs") + defs)
signature = Path(__file__).parents[1] / "candle/signature.sml"
(out / "parmoveReplayScript.sml").write_text(
    header.replace("parmove", "parmoveReplay").replace("  misc\n", "  misc parmoveDefs\n")
    + 'val () = if Thm.kernelid = "otknl" andalso !TraceMode.mode = TraceMode.TraceAndExport '
      'then () else raise Fail "expected otknl"\n'
    # The original file's own definitions shadow library names such as wf_def.
    + "open parmoveDefsTheory\n" + overload + proofs
    + f"val () = if preamble.check_tag (Thm.tag {target}) andalso null (Thm.hyp {target}) "
      'then () else raise Fail "oracle or hypothesis"\n' + signature.read_text())
(out / "Holmakefile").write_text("all: parmoveReplay.art\n")
