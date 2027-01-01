#!/usr/bin/env python3
"""Replay explicit-v6 articles in dependency order, writing checked Lean source and JSON."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEAP = Path.home() / ".local/bin/leap"

# Only our temporary directory and numeric indices are inserted into Lean source.
# Each article is treated as data, including its names and comments.
DRIVER = r'''import Hol2Lean.Audit
import Hol2Lean.Certify

namespace Hol2Lean.Replay
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
run_cmd do
  let mut lib := Library.standard
  let mut reports := #[]
  let mut source := "import Hol2Lean.Imports\nimport Hol2Lean.Semantics\n\nnamespace Hol2Lean.Replay\n"
  for i in [:COUNT] do
    let path := s!"DIRECTORY/{i}.art"
    let bytes ← IO.FS.readBinFile path
    let some text := String.fromUTF8? bytes | throwError "invalid UTF-8 in {path}"
    let (next,p) ← Lean.ofExcept (lib.compile (toString i) text)
    p.elaborate
    let report ← Lean.Elab.Command.liftCoreM (Audit.package p)
    reports := reports.push report
    for b in p.outputs do
      if b.fact.seq.vars.isEmpty && b.fact.seq.hyps.isEmpty then
        Lean.Elab.Command.liftCoreM (Bridge.certify (.str `Hol2Lean.Replay b.name) b.fact.seq)
    source := source ++ "\n" ++ String.intercalate "\n" p.declarations.toList
    lib := next
  IO.FS.writeFile "DIRECTORY/Replay.lean" (source ++ "\nend Hol2Lean.Replay\n")
  IO.FS.writeFile "DIRECTORY/report.json" (Lean.Json.arr reports).compress
end Hol2Lean.Replay
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("articles", type=Path, nargs="+")
    parser.add_argument("--no-choice", action="store_true", help="reject choice in any inference or export")
    parser.add_argument("--out", type=Path, default=ROOT / ".replay/import")
    args = parser.parse_args()
    version = subprocess.check_output([LEAP, "--version"], text=True, cwd=ROOT).strip()
    subprocess.run([LEAP, "build", "--wfail", "+Hol2Lean.Audit", "+Hol2Lean.Certify"],
                   cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory(prefix="Article", dir=ROOT / "Tests") as tmp:
        base = Path(tmp)
        digests = []
        for i, path in enumerate(args.articles):
            raw = path.read_bytes()
            (base / f"{i}.art").write_bytes(raw)
            digests.append(hashlib.sha256(raw).hexdigest())
        driver = DRIVER.replace("DIRECTORY", str(base.relative_to(ROOT))).replace("COUNT", str(len(digests)))
        (base / "Driver.lean").write_text(driver)
        for file in ("Driver.lean", "Replay.lean"):
            result = subprocess.run([LEAP, "lean", "--no-olean", "--offline",
                                     (base / file).relative_to(ROOT)], cwd=ROOT)
            if result.returncode:
                raise SystemExit(result.returncode)
        packages = json.loads((base / "report.json").read_text())
        for i, package in enumerate(packages):
            package.update(file=args.articles[i].name, sha256=digests[i])
            if args.no_choice:
                for proof in package["nodes"] + package["exports"]:
                    if proof["choice"]:
                        raise SystemExit(f"Classical.choice rejected in {proof['declaration']}")
            print(f"{package['file']}  {len(package['nodes'])} steps  {len(package['exports'])} exports")
        args.out.mkdir(parents=True, exist_ok=True)
        (args.out / "Replay.lean").write_bytes((base / "Replay.lean").read_bytes())
        report = dict(leap=version, packages=packages)
        (args.out / "report.json").write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n")
        print(args.out)


if __name__ == "__main__":
    main()
