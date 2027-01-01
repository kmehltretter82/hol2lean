"""Re-run the upstream Candle proof in a fresh theory with a checked prefix."""

import argparse
import hashlib
from pathlib import Path
import re
import shutil
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("work", type=Path)
work = parser.parse_args().work
hol, cake, stage = (work / name for name in ("HOL", "cakeml", "slice"))
revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=hol, text=True).strip()
# The pin in holbuild.toml predates HOLFlags and int_shift, used in this
# CakeML checkout. Pin a compatible HOL4 without editing CakeML's manifest.
if revision != "b92a6db59ff2b41870fb3481adec0323bdb8803f":
    raise ValueError("Unexpected HOL4 revision")

# Omit the expensive optional article exports of the HOL4 base libraries.
# Their theories still build with the same logging kernel.
for entry in (hol / "tools/sequences/base-hol").read_text().splitlines():
    path = entry.removeprefix("[poly]")
    recipe = hol / path / "Holmakefile"
    if path.startswith("src/") and recipe.is_file():
        source = recipe.read_text()
        updated = "".join(
            line for line in source.splitlines(keepends=True)
            if not (line.startswith("all:") and (".art" in line or "$(ARTFILES)" in line))
        )
        if source != updated:
            recipe.write_text(updated)

# A separate HOL project keeps the compiler bootstrap and processor models
# (including their network pre-build hooks) out of the dependency scan.
stage.mkdir()
paths = ["misc", "basis/pure", "translator", "semantics", "candle/syntax-lib",
         "candle/standard/syntax", "candle/standard/monadic", "developers/readme.mk"]
files = subprocess.check_output(["git", "ls-files", "-z", "--", *paths], cwd=cake)
for name in files.decode().split("\0"):
    if not name or (name.startswith("translator/") and "-examples/" in name):
        continue
    (stage / name).parent.mkdir(exist_ok=True, parents=True)
    shutil.copyfile(cake / name, stage / name)

# Use HOL4's NoTrace mode in the CakeML ancestor heap. It checks all
# inferences while discarding intermediate proof trees. Candle's monadic
# scripts use the separate default HOL heap with proof export enabled.
heap = stage / "misc/Holmakefile"
recipe = heap.read_text()
old = "cakeml-heap: preamble.uo\n\t$(HOLDIR)/bin/hol buildheap -o $@ $<"
new = ("cakeml-heap: preamble.uo ancestorTrace.uo\n"
       "\t$(HOLDIR)/bin/hol buildheap -o $@ preamble.uo ancestorTrace.uo")
if recipe.count(old) != 1:
    raise ValueError("Unexpected CakeML heap recipe")
heap.write_text(recipe.replace(old, new))
(stage / "misc/ancestorTrace.sml").write_text(
    "structure ancestorTrace =\nstruct\n"
    "  val () = TraceMode.mode := TraceMode.NoTrace\nend\n"
)

includes = [
    "examples/formal-languages/regular", "src/search", "examples/formal-languages",
    "src/sort", "src/string", "src/integer", "src/n-bit", "src/real", "src/res_quan/src",
    "src/pred_set/src/more_theories", "src/floating-point", "src/finite_maps",
    "src/coalgebras", "src/bag", "src/monad/more_monads", "src/update",
    "examples/machine-code/hoare-triple", "examples/machine-code/multiword",
    "examples/algorithms", "examples/pl-semantics/lprefix_lub",
    "examples/formal-languages/context-free", "examples/data-structures/balanced_bst",
]
(stage / "holproject.toml").write_text(
    'name = "candle_refl"\nholpath = "CAKEMLDIR"\n'
    'exclude = ["translator/monadic/examples"]\nexternal_includes = [\n'
    + "".join(f'  "$(HOLDIR)/{name}",\n' for name in includes) + "]\n"
)

directory = stage / "candle/standard/monadic"
path = directory / "holKernelProofScript.sml"
if hashlib.sha256(path.read_bytes()).hexdigest() != (
        "508bf66f3453e4703004eccab4ae0d65c478488f261d11885e129676f74ab3bb"):
    raise ValueError("Unexpected holKernelProofScript.sml")
source = path.read_text()
target, = re.finditer(r"^Theorem REFL_thm:.*?^QED$", source, re.M | re.S)
# Keep all earlier theorems under their original names. The target itself
# cannot be loaded from holKernelProofTheory.
path.write_text(source[:target.start()])
header = source[:source.index("Type M = ")]
header = header.replace("Theory holKernelProof", "Theory candleRefl")
header = header.replace("  holSyntaxExtra\n", "  holSyntaxExtra holKernelProof\n")
(directory / "candleReflScript.sml").write_text(
    header + 'val () = if Thm.kernelid = "otknl" andalso !TraceMode.mode = TraceMode.TraceAndExport '
    'then () else raise Fail "expected otknl"\n\n'
    + target.group() + "\n"
    + 'val () =\n  if preamble.check_tag (Thm.tag REFL_thm) andalso null (Thm.hyp REFL_thm)\n'
    '  then () else raise Fail "unexpected oracle or hypothesis in REFL_thm"\n'
    + Path(__file__).with_name("signature.sml").read_text()
)
with (directory / "Holmakefile").open("a") as out:
    out.write("\nall: candleRefl.art\n")

# The prefix exports its public facts. Rerun the local lemmas TRANS needs.
def theorem(name):
    match, = re.finditer(r"^Theorem " + re.escape(name) + r":.*?^QED$", source, re.M | re.S)
    return match.group() + "\n\n"


local = ["CONTEXT_std_sig", "TERM_Eq_x", "TERM_Comb", "Equal_type", "Equal_type_IMP"]
script = header.replace("Theory candleRefl", "Theory candleTrans")
script += "".join(theorem(name + "[local]") for name in local)
script += theorem("TRANS_thm")
script += """val () =
  if preamble.check_tag (Thm.tag TRANS_thm) andalso null (Thm.hyp TRANS_thm)
  then () else raise Fail "unexpected oracle or hypothesis in TRANS_thm"
"""
(directory / "candleTransScript.sml").write_text(script)
