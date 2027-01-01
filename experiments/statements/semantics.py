"""Build Candle's HOL semantics in a private copy of a prepared slice and export its statements."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

here = Path(__file__).resolve().parent
manifest = json.loads((here / "semantics.json").read_text())
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("work", type=Path, help="directory containing HOL, cakeml and the built slice")
parser.add_argument("output", type=Path, help="fresh directory outside the slice")
parser.add_argument("--only", nargs="+", choices=manifest["articles"], help="build and export fewer articles")
args = parser.parse_args()
work = args.work.resolve()
out = args.output.resolve()
hol = (work / "HOL").resolve()
for name, repo in [("hol4", hol), ("cakeML", work / "cakeml")]:
    rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repo, text=True).strip()
    if rev != manifest[name]:
        raise SystemExit(f"unexpected {name} revision {rev}")
scripts = {}
for path, digest in manifest["scripts"].items():
    scripts[path] = (work / "cakeml" / path).read_bytes()
    if hashlib.sha256(scripts[path]).hexdigest() != digest:
        raise SystemExit(f"unexpected source {path}")
if out.is_relative_to((work / "slice").resolve()):
    raise SystemExit("choose an output directory outside the original slice")

# A later run may add articles to the same private copy.
stage = out / "slice"
if not stage.exists():
    out.mkdir(parents=True)
    shutil.copytree(work / "slice", stage, symlinks=True)
for path, text in scripts.items():
    target = stage / path
    target.parent.mkdir(parents=True, exist_ok=True)
    if not target.exists() or target.read_bytes() != text:
        target.write_bytes(text)
articles = {n: a for n, a in manifest["articles"].items() if not args.only or n in args.only}
common = (here / "statementsScript.sml").read_text()
logger = common[common.index("val dir ="):common.index("(* What HOL4 states")]
body = "Theory semanticsStatements\nAncestors\n  " + " ".join(a["theory"] for a in articles.values())
body += "\nLibs\n  preamble\n\n" + logger
for label, a in articles.items():
    if "facts" in a:
        facts = ",".join(json.dumps(n) for n in a["facts"])
        body += f'val _ = export "{label}" (map (fn n => (n, DB.fetch "{a["theory"]}" n)) [{facts}])\n'
    else:
        body += f'val _ = export "{label}" (DB.thms "{a["theory"]}")\n'
library = ",\n  ".join(f'("{thy}_{n}", DB.fetch "{thy}" "{n}")'
                       for thy, names in manifest["library"].items() for n in names)
body += f'val _ = export "holSemanticsLibrary" [\n  {library}]\n'
body += (here.parent / "candle/signature.sml").read_text()
dest = stage / "statements"
dest.mkdir(exist_ok=True)
(dest / "semanticsStatementsScript.sml").write_text(body)
env = dict(os.environ, HOLDIR=str(hol), CAKEMLDIR=str(stage), STATEMENTS=str(out),
           HOL_TRACE_MODE="export", PATH=str(hol / "bin") + os.pathsep + os.environ["PATH"])
with (out / "build.log").open("w") as log:
    subprocess.run([hol / "bin/Holmake", "--no_preexecs", "--qof", "-j1", "semanticsStatementsTheory.uo"],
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
for label in [*articles, "holSemanticsLibrary"]:
    names = (out / f"{label}.names").read_text().splitlines()
    if exports.get(label) != len(names) or len(set(names)) != len(names):
        raise SystemExit(f"inconsistent export {label}")
    subprocess.run([sys.executable, "-B", here.parent / "candle/signature.py", label], cwd=out, check=True)
