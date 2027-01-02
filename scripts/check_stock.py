#!/usr/bin/env python3
"""Check the project a second time with standard Lean.

The tracked files are copied to a temporary directory and built from scratch
with the release in lean-toolchain. Nothing is shared with the Leap build. The
coverage report, which lists the axioms of every certified statement, must
agree with the one written by Leap. Needs elan with that release installed.
"""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / ".replay"
TARGETS = ["Hol2Lean", "Tests.Signatures", "Tests.Consumer", "Tests.Reader", "Tests.WithoutReverse",
           "Tests.Audit", "Tests.Bytes", "Tests.Statements", "Tests.CandleDefinitions", "Tests.CandleMonadic",
           "Tests.CandleProof", "Tests.CandleRules", "Tests.CandleUpdates", "Tests.CandleSession",
           "Tests.CandleSemantics", "Tests.CakeMLStore", "Tests.CakeML", "Tests.CakeMLReferences",
           "Tests.CakeMLDeclarations"]


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--threads", type=int, default=2, help="Lean threads (each job can need over 1 GiB)")
    args = parser.parse_args()
    if args.threads < 1:
        parser.error("--threads must be positive")
    toolchain = (ROOT / "lean-toolchain").read_text().strip()
    env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN", "LAKE", "ELAN_TOOLCHAIN"))}
    env["LEAN_NUM_THREADS"] = str(args.threads)
    stock = ["elan", "run", toolchain]
    version = subprocess.check_output([*stock, "lean", "--version"], text=True, env=env).strip()
    print(version, flush=True)
    files = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT, text=True).split("\0")
    OUT.mkdir(exist_ok=True)
    start = time.monotonic()
    with tempfile.TemporaryDirectory(dir=OUT, prefix="stock-") as tmp:
        work = Path(tmp)
        for name in filter(None, files):
            if (ROOT / name).is_file():
                (work / name).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(ROOT / name, work / name)
        subprocess.run([*stock, "lake", "build", "--wfail", *("+" + t for t in TARGETS)],
                       cwd=work, env=env, check=True)
        subprocess.run([*stock, "lake", "env", "lean", "Tests/StatementCoverage.lean"],
                       cwd=work, env=env, check=True)
        # Preserve the reporter's formatting so differences are easy to inspect.
        raw = (work / ".replay/statements.json").read_bytes()
        report = json.loads(raw)
    (OUT / "statements-stock.json").write_bytes(raw)
    leap = OUT / "statements.json"
    if not leap.exists():
        sys.exit("Standard Lean passed. Run Tests/StatementCoverage.lean with Leap to compare the reports.")
    if json.loads(leap.read_text()) != report:
        sys.exit("The reports differ. Compare .replay/statements.json with .replay/statements-stock.json")
    print(f"Standard Lean passed in {time.monotonic() - start:.0f}s and its report agrees with Leap's.")


if __name__ == "__main__":
    main()
