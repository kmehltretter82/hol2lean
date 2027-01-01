"""Build the full pinned theory in a private copy of a prepared Candle slice."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

here = Path(__file__).resolve().parent
manifest = json.loads((here / "kernel.json").read_text())
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("work", type=Path, help="directory containing HOL, cakeml and the built slice")
parser.add_argument("output", type=Path, help="fresh directory outside the slice")
args = parser.parse_args()
work = args.work.resolve()
out = args.output.resolve()
hol = (work / "HOL").resolve()
for name, repo in [("hol4", hol), ("cakeML", work / "cakeml")]:
    rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repo, text=True).strip()
    if rev != manifest[name]:
        raise SystemExit(f"unexpected {name} revision {rev}")

theory = manifest["theory"]
path = Path("candle/standard/monadic") / (theory + "Script.sml")
script = (work / "cakeml" / path).read_bytes()
if hashlib.sha256(script).hexdigest() != manifest["scriptSHA256"]:
    raise SystemExit("unexpected kernel proof script")
if out.is_relative_to((work / "slice").resolve()):
    raise SystemExit("choose an output directory outside the original slice")
out.mkdir(parents=True)
stage = out / "slice"
shutil.copytree(work / "slice", stage, symlinks=True)
(stage / path).write_bytes(script)
dest = stage / "statements"
dest.mkdir(exist_ok=True)
# Use exactly the same logging conventions as the prefix. All local lemmas
# are proved in their original positions in the complete upstream script.
common = (here / "statementsScript.sml").read_text()
logger = common[common.index("val dir ="):common.index("(* What HOL4 states")]
body = f"Theory kernelStatements\nAncestors\n  {theory}\nLibs\n  preamble\n\n" + logger
body += f'val _ = export "holKernelComplete" (DB.thms "{theory}")\n'
for label, names in manifest["articles"].items():
    literals = ",".join(json.dumps(n) for n in names)
    body += f'val _ = export "{label}" (map (fn n => (n, DB.fetch "{theory}" n)) [{literals}])\n'
body += """val _ = export "holKernelExtraLibrary" [
  ("list_LIST_REL_def", DB.fetch "list" "LIST_REL_def"),
  ("pred_set_DISJOINT_ALT", DB.fetch "pred_set" "DISJOINT_ALT")]
"""
body += (here.parent / "candle/signature.sml").read_text()
(dest / "kernelStatementsScript.sml").write_text(body)
env = dict(os.environ, HOLDIR=str(hol), CAKEMLDIR=str(stage), STATEMENTS=str(out),
           HOL_TRACE_MODE="export", PATH=str(hol / "bin") + os.pathsep + os.environ["PATH"])
with (out / "build.log").open("w") as log:
    subprocess.run([hol / "bin/Holmake", "--no_preexecs", "--qof", "-j1", "kernelStatementsTheory.uo"],
                   cwd=dest, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
shutil.copyfile(dest / "theory-signatures.tsv", out / "theory-signatures.tsv")
exports = {}
for line in (out / "build.log").read_text().splitlines():
    if line.startswith("EXPORT\t"):
        print(line)
        _, label, count, bad, _ = line.split("\t")
        if int(bad):
            raise SystemExit(f"unexpected oracle in {label}")
        exports[label] = int(count)
for label in ["holKernelComplete", "holKernelExtraLibrary", *manifest["articles"]]:
    names = (out / f"{label}.names").read_text().splitlines()
    if exports.get(label) != len(names) or len(set(names)) != len(names):
        raise SystemExit(f"inconsistent export {label}")
    subprocess.run([sys.executable, "-B", here.parent / "candle/signature.py", label],
                   cwd=out, check=True)
