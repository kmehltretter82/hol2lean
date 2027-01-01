#!/usr/bin/env python3
"""Check the HOL4 fixture offline, optionally rebuilding the two upstream tools."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / ".replay"
FIX = ROOT / "experiments/list-export"
ARTICLE = FIX / "hol4/listPilot.art"
CHECK = FIX / "check"
OT = OUT / "opentheory"
PIN = "4e7d25943446ff209fb627167b93567bd8c38118"
LEAP = Path.home() / ".local/bin/leap"
TARGETS = {
    "APPEND_NIL": (6826, 7061, 355, 355, 174390),
    "APPEND_ASSOC": (5568, 7067, 402, 133, 488466),
    "REVERSE_APPEND": (7049, 7055, 651, 163, 158117522),
}
measurements = []


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def run(label, *cmd, cwd=ROOT, rejection=None, quiet=False):
    """Report each stage independently. wait4 includes the child's peak RSS."""
    print(f"Checking {label}", flush=True)
    start = time.monotonic()
    with tempfile.TemporaryFile() as stdout, tempfile.TemporaryFile() as stderr:
        proc = subprocess.Popen(cmd, cwd=cwd, stdout=stdout, stderr=stderr)
        _, status, usage = os.wait4(proc.pid, 0)
        proc.returncode = os.waitstatus_to_exitcode(status)
        stdout.seek(0)
        stderr.seek(0)
        out = stdout.read().decode(errors="replace")
        err = stderr.read().decode(errors="replace")
    seconds = round(time.monotonic() - start, 2)
    mib = round(usage.ru_maxrss / (1024**2 if sys.platform == "darwin" else 1024), 1)
    measurements.append(dict(stage=label, seconds=seconds, peakMiB=mib))
    print(f"  {seconds}s, {mib} MiB")
    log = out + err
    if rejection:
        require(proc.returncode > 0 and re.search(rejection, log),
                f"{label} did not fail as expected ({rejection})\n{log[-3000:]}")
    elif proc.returncode:
        raise SystemExit(f"{label} failed\n{log[-4000:]}")
    elif not quiet:
        print(log.strip())
    return out, log


def file_check(name, path, **kwargs):
    return run(name, LEAP, "lean", "--no-olean", "--offline", path, **kwargs)


def require_hash(path, digest):
    require(hashlib.sha256(path.read_bytes()).hexdigest() == digest, f"Hash mismatch for {path}")


def proof_audit(log, name):
    match = re.search(rf"{re.escape(name)} uses (\d+) steps and axioms \[([^\]]*)\]", log)
    require(match, f"Missing proof audit for {name}")
    return dict(distinct=int(match[1]), axioms=match[2].split(", ") if match[2] else [])


def verify_inventory(audit):
    data = json.loads((OUT / "inventory.json").read_text())
    for key, n in dict(tokens=7067, maxDepth=44, dictionary=1085, stack=0).items():
        require(data[key] == n, f"Wrong {key}")
    require(sorted(x["id"] for x in data["imports"]) == list(range(1, 11)), "Wrong imports")
    require([e["name"] for e in data["exports"]] == list(TARGETS), "Wrong export order")
    edges = {}
    for line, rule, parents in data["edges"]:
        require(line not in edges and set(parents) <= edges.keys(), f"Broken DAG at {line}")
        edges[line] = set(parents)
    require(len(edges) == 651, "Wrong graph size")
    for e in data["exports"]:
        name = e["name"]
        actual = tuple(e[k] for k in ("proof", "thm", "distinct", "new", "tree"))
        require(actual == TARGETS[name], f"Wrong proof statistics for {name}")
        expected = [i for i in range(1, 11) if i != 9 or name == "REVERSE_APPEND"]
        require(e["imports"] == expected, f"Wrong imports for {name}")
        proof = proof_audit(audit, f"Hol2Lean.{name}")
        require(proof["distinct"] == e["distinct"], f"Wrong proof step count for {name}")
        e["axioms"] = proof["axioms"]
    require(data == json.loads((CHECK / "inventory.json").read_text()), "Inventory drift")
    return data["exports"]


def negatives():
    public = (ROOT / "Hol2Lean.lean").read_text().splitlines()
    consumer = (ROOT / "Tests/Consumer.lean").read_text()
    with tempfile.TemporaryDirectory(dir=ROOT / "Tests", prefix="Withheld") as tmp:
        base = Path(tmp)
        for i, name in enumerate(TARGETS):
            module = f"Tests.{base.name}.Public{i}"
            lines = [s for s in public if not s.endswith("." + name)]
            require(len(lines) == len(public) - 1, f"Expected one publisher for {name}")
            (base / f"Public{i}.lean").write_text("\n".join(lines) + "\n")
            run(f"API without {name}", LEAP, "build", "--wfail", "+" + module, quiet=True)
            test = base / f"Fail{i}.lean"
            test.write_text(consumer.replace("import Hol2Lean", "import " + module))
            file_check(f"consumer without {name}", test.relative_to(ROOT),
                       rejection=rf"Fail{i}\.lean:\d+:\d+: error[^\n]*[Uu]nknown identifier .{name}.")


def reference_tool():
    if not OT.exists():
        run("fetch OpenTheory", "git", "clone", "--depth", "1", "--branch", "v1.4.20230321",
            "https://github.com/gilith/opentheory.git", OT, quiet=True)
    actual, _ = run("OpenTheory revision", "git", "rev-parse", "HEAD", cwd=OT)
    require(actual.strip() == PIN, "Wrong reference tool pin")
    run("reference build", "env", "LC_ALL=C", "make", "bin/polyml/opentheory", cwd=OT, quiet=True)
    return OT / "bin/polyml/opentheory"


def reference(tool, work):
    fresh = work / "export/fixture/listPilot.art"
    run("HOL4 export", FIX / "hol4/export.sh", work / "export", quiet=True)
    require(fresh.read_bytes() == ARTICLE.read_bytes(), "HOL4 export drift")
    checker = [sys.executable, CHECK / "check_article.py", tool]
    report, _ = run("reference replay", *checker, fresh, quiet=True)
    require(report == (CHECK / "listPilot.txt").read_text(), "OpenTheory report drift")
    damaged = work / "damaged.art"
    damaged.write_bytes(fresh.read_bytes().replace(b"\neqMp\n", b"\nthm\n", 1))
    run("reference broken stack", *checker, damaged, rejection=r"ObjectStack.pop3: doubleton")
    repo = [tool, "--root-dir", work / "reference"]
    run("empty reference repository", *repo, "init", quiet=True)
    shortcut = work / "shortcut.art"
    run("extract exports as assumptions", *repo, "info", "--manual-install", "--theorems",
        "-o", shortcut, "article:" + str(fresh), quiet=True)
    require(shortcut.read_bytes() == (ROOT / "Tests/shortcut.art").read_bytes(), "Shortcut drift")
    run("reference shortcut", *checker, shortcut, rejection="3 exported sequents also occur")


def coverage(tool, work):
    repo = [tool, "--root-dir", work / "packages"]
    run("empty package repository", *repo, "init", quiet=True)
    for name, count, digest in [
        ("bool-def", 10, "c91af3859eeb7c9d4443c1a0c0995830ef608fd504880716efa25d5cd93ebcc3"),
        ("axiom-extensionality", 1, "bce31a4a394df31716e9e6060fe2399557c597e5d935f7ff5f31dd66534ecd95"),
    ]:
        src = OT / "data/theories" / name / (name + ".art")
        require_hash(src, digest)
        dst = work / (name + ".art")
        run("reference " + name, *repo, "info", "--manual-install", "--theorems",
            "-o", dst, "article:" + str(src), quiet=True)
        for path in (src, dst):
            require(path.read_bytes().splitlines().count(b"thm") == count, "Wrong package size")
        print(f"  {name} has {count} source and reference exports")
    file_check("package coverage", "Tests/Coverage.lean")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="regenerate HOL4 and check OpenTheory")
    parser.add_argument("--coverage", action="store_true", help="test the pinned standard package")
    parser.add_argument("--scale", action="store_true", help="also check a 10,001-node proof")
    args = parser.parse_args()
    OUT.mkdir(exist_ok=True)
    version, _ = run("Leap version", LEAP, "--version")
    require_hash(ARTICLE, (CHECK / "listPilot.txt").read_text().splitlines()[1].split()[1])
    if args.full or args.coverage:
        tool = reference_tool()
        with tempfile.TemporaryDirectory(dir=OUT) as work:
            if args.full:
                reference(tool, Path(work))
            coverage(tool, Path(work))
    run("proofs, signatures, consumer and negative controls", LEAP, "build", "--wfail",
        "+Hol2Lean", "+Tests.Signatures", "+Tests.Consumer", "+Tests.Reader",
        "+Tests.WithoutReverse", "+Tests.Audit")
    # This file writes reports. Give it a fresh module name so a cache hit
    # cannot suppress its IO when .replay was removed between runs.
    with tempfile.TemporaryDirectory(dir=ROOT / "Tests", prefix="Inventory") as tmp:
        driver = Path(tmp) / "Generate.lean"
        driver.write_bytes((ROOT / "Tests/Generate.lean").read_bytes())
        file_check("article inventory", driver.relative_to(ROOT))
    _, audit = file_check("transitive dependency audit", "Tests/Audit.lean")
    exports = verify_inventory(audit)
    negatives()
    if args.scale:
        file_check("synthetic proof", "Tests/Scale.lean")
    result = dict(leap=version.strip(), exports=exports, consumer=proof_audit(audit, "consumer"),
                  stages=measurements)
    (OUT / "results.json").write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n")
    print("All checks passed. See .replay/results.json")


if __name__ == "__main__":
    main()
