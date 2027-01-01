#!/usr/bin/env python3
"""Check the HOL4 fixture offline, optionally rebuilding the two upstream tools."""

import argparse
import csv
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
CANDLE = ROOT / "experiments/candle"
PACKAGES = ROOT / "experiments/opentheory"
ARTICLES = json.loads((PACKAGES / "articles.json").read_text())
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
        mismatch = base / "Mismatch.lean"
        mismatch.write_text("""import Hol2Lean
open Hol2Lean
run_cmd do
  let some (_,nilLaw) := Reference.targets.head? | throwError "missing target"
  Lean.Elab.Command.liftCoreM (Bridge.certify ``APPEND_ASSOC nilLaw)
""")
        file_check("mismatched correspondence certificate", mismatch.relative_to(ROOT),
                   rejection=r"declaration type mismatch[^\n]*APPEND_ASSOC")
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


def candle_reference(tool, work, regenerate):
    article = CANDLE / "candleRefl.art"
    if regenerate:
        run("Candle HOL4 export", CANDLE / "export.sh", work / "candle", quiet=True)
        directory = work / "candle/slice/candle/standard/monadic"
        for ext in (".art", ".tsv"):
            path = article.with_suffix(ext)
            require((directory / path.name).read_bytes() == path.read_bytes(),
                    f"Candle export drift in {path.name}")
    checker = [sys.executable, CHECK / "check_article.py", tool]
    report, _ = run("Candle reference replay", *checker, article, quiet=True)
    require(report == (CANDLE / "reference.txt").read_text(), "Candle reference report drift")
    repo = [tool, "--root-dir", work / "candle-reference"]
    run("empty Candle reference repository", *repo, "init", quiet=True)
    needed, exported = work / "required.art", work / "candleShortcut.art"
    run("Candle reference sequent sets", *repo, "--show-types", "info", "--manual-install",
        "--show-assumptions", "--assumptions", "-o", needed, "--theorems", "-o", exported,
        "article:" + str(article), quiet=True)
    require(needed.read_bytes() == (CANDLE / needed.name).read_bytes(), "Candle inputs changed")
    require(exported.read_bytes() == (ROOT / "Tests" / exported.name).read_bytes(),
            "Candle export changed")
    run("Candle reference shortcut", *checker, exported, rejection="1 exported sequents also occur")
    damaged = work / "candle-damaged.art"
    damaged.write_bytes(article.read_bytes().replace(b"\neqMp\n", b"\nthm\n", 1))
    run("Candle broken stack", *checker, damaged, rejection=r"ObjectData.destThm")


def candle():
    require_hash(CANDLE / "candleRefl.art",
                 "6a560ae95845129ee151a4ea6d8b011904200029a1628804c5e2700f2e77a879")
    require_hash(CANDLE / "candleRefl.tsv",
                 "d7c3d013692017ffe32fceccb961cffe6bc1090d677f8a103e56de3293ff00bd")
    run("Candle replay, independent signature, consumer and negative controls",
        LEAP, "build", "--wfail", "+Tests.Candle")
    with tempfile.TemporaryDirectory(dir=ROOT / "Tests", prefix="CandleReport") as tmp:
        driver = Path(tmp) / "Audit.lean"
        driver.write_bytes((ROOT / "Tests/CandleAudit.lean").read_bytes())
        file_check("Candle inference graph and axiom audit", driver.relative_to(ROOT))
    data = json.loads((OUT / "candle.json").read_text())
    nodes, imports = data.pop("nodes"), data.pop("imports")
    require(data["tokens"] == data["export"] == 89179, "Candle command drift")
    require(data["steps"] == len(nodes) == 8661 and len(imports) == 52, "Candle proof drift")
    require(sorted(n["reference"] for n in imports) == list(range(1, 53)),
            "Candle sequent inventory mismatch")
    with (CANDLE / "dependencies.csv").open(newline="", encoding="utf-8") as f:
        rows = list(csv.DictReader(f))
    require(len(rows) == len(imports), "Candle dependency inventory size changed")
    for row, item in zip(rows, sorted(imports, key=lambda x: x["reference"])):
        require((int(row["reference"]), int(row["articleLine"]), row["leanProof"],
                 int(row["preservesTheory"]), int(row["choice"]), row["leanAxioms"].split())
                == (item["reference"], item["line"], item["proof"], item["preservesTheory"],
                    item["choice"], sorted(item["axioms"])),
                f"Candle dependency drift at reference {item['reference']}")
    require(sum(n["choice"] for n in imports) == 6, "Candle classical input drift")
    require(sum(n["preservesTheory"] for n in imports) == 3, "Candle premise drift")
    require(data["choiceSteps"] == sum(n["choice"] for n in nodes) == 2069,
            "Candle inference footprint drift")
    expected = {"propext", "Quot.sound", "Classical.choice"}
    require(set(data["axioms"]) == set(data["consumer"]) == expected, "Candle axiom drift")
    require(set(data["direct"]) == set(data["extension"]) == {"propext", "Quot.sound"},
            "Candle choice-free proof or extension law changed")
    require(data["execution"] == ["propext"], "Candle execution proof changed")
    data["imports"] = len(imports)
    print(f"  {data}")
    return data


def coverage(tool, work, library):
    repo = [tool, "--root-dir", work / "packages"]
    run("empty package repository", *repo, "init", quiet=True)
    for article in ARTICLES:
        if not library and article["scope"] != "standard":
            continue
        name, count = article["name"], article["exports"]
        src = OT / "data/theories" / name / (name + ".art")
        require_hash(src, article["sha256"])
        dst = work / (name + ".art")
        run("reference " + name, *repo, "info", "--manual-install", "--theorems",
            "-o", dst, "article:" + str(src), quiet=True)
        for path in (src, dst):
            require(path.read_bytes().splitlines().count(b"thm") == count, "Wrong package size")
        print(f"  {name} has {count} source and reference exports")


def export_table(packages, path):
    with path.open("w", newline="", encoding="utf-8") as f:
        table = csv.writer(f, lineterminator="\n")
        table.writerow(["article", "exportLine", "declaration", "localSteps", "sharedSteps",
                        "axiomFree", "choice", "axioms", "sourceObligations"])
        for package in packages:
            for e in package["exports"]:
                table.writerow([package["package"], e["line"], e["declaration"], e["distinct"],
                                e["distinct"] - e["new"], e["axiomFree"], e["choice"],
                                " ".join(e["axioms"]), " ".join(e["needs"])])


def profiles(library):
    # Re-run the report writers under fresh module names even with cached proofs.
    drivers = ["Profiles"]
    if library:
        for stage in ("Boolean", "Functions", "Numbers", "Lists", "Addition"):
            run(stage + " proofs", LEAP, "build", "--wfail", "+Tests." + stage)
        drivers.append("LibraryProfiles")
    with tempfile.TemporaryDirectory(dir=ROOT / "Tests", prefix="Audit") as tmp:
        for name in drivers:
            path = Path(tmp) / (name + ".lean")
            path.write_bytes((ROOT / "Tests" / path.name).read_bytes())
            file_check("axiom profiles " + name, path.relative_to(ROOT))
    rows = json.loads((OUT / "list-axioms.json").read_text())
    lines = [edge[0] for edge in json.loads((OUT / "inventory.json").read_text())["edges"]]
    require([row["line"] for row in rows] == lines and not any(r["choice"] for r in rows),
            "Wrong list inference audit")
    packages = json.loads((OUT / "packages.json").read_text())
    if library:
        packages.extend(json.loads((OUT / "library.json").read_text()))
    expected = {a["name"]: a["exports"] for a in ARTICLES
                if a["scope"] == "standard" or (library and a["scope"] == "library")}
    require([p["package"] for p in packages] == list(expected), "Wrong package order")
    summary = {}
    for p in packages:
        name, nodes, exports = p["package"], p["nodes"], p["exports"]
        src = (PACKAGES if name in ("bool-def", "axiom-extensionality")
               else OT / "data/theories" / name) / (name + ".art")
        inference = {"defineConst", "defineConstList", "proveHyp", "axiom", "assume", "refl",
                     "betaConv", "absThm", "appThm", "trans", "sym", "eqMp", "subst",
                     "deductAntisym"}
        commands = enumerate(src.read_text().splitlines(), 1)
        require([(row["line"], row["rule"]) for row in nodes] ==
                [(i, cmd) for i, cmd in commands if cmd in inference], f"Wrong inferences for {name}")
        require(len(exports) == expected[name], f"Wrong export count for {name}")
        require(sum(e["new"] for e in exports) == p["used"], f"Wrong DAG size for {name}")
        for e in nodes + exports:
            require(e["choice"] == ("Classical.choice" in e["axioms"]) and
                    e["axiomFree"] == (not e["axioms"]), "Inconsistent axiom profile")
        if name == "bool-def":
            require(all(not e["needs"] for e in exports) and
                    [e["line"] for e in exports if e["choice"]] == [789] and
                    sum(e["axiomFree"] for e in exports) == 9, "Boolean definition drift")
        if name == "axiom-extensionality":
            require(exports[0]["needs"] == ["extensionality"], "Wrong extensionality obligations")
        if name in ("bool-int", "bool-ext", "axiom-extensionality", "function-def"):
            require(not any(e["choice"] for e in nodes + exports), f"Choice leakage in {name}")
        summary[name] = dict(exports=len(exports), steps=len(nodes), used=p["used"],
            reused=sum(e["distinct"] - e["new"] for e in exports),
            links=sum(n["import"] is not None for n in nodes),
            holChoice=sum("choice" in e["needs"] for e in exports),
            choice=sum(e["choice"] for e in exports),
            choiceSteps=sum(n["choice"] for n in nodes),
            axiomFree=sum(e["axiomFree"] for e in exports))
        print(f"  {name} {summary[name]}")
    table = OUT / "exports.csv"
    export_table(packages, table)
    if library:
        require(table.read_bytes() == (PACKAGES / "exports.csv").read_bytes(),
                "Per-export dependency or axiom drift")
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="regenerate HOL4 and check OpenTheory")
    parser.add_argument("--coverage", action="store_true", help="test the pinned standard package")
    parser.add_argument("--library", action="store_true", help="replay 11 standard articles and survey the next five")
    parser.add_argument("--scale", action="store_true", help="also check a 10,001-node proof")
    parser.add_argument("--candle", action="store_true", help="also replay Candle REFL_thm")
    args = parser.parse_args()
    OUT.mkdir(exist_ok=True)
    version, _ = run("Leap version", LEAP, "--version")
    require_hash(ARTICLE, (CHECK / "listPilot.txt").read_text().splitlines()[1].split()[1])
    for article in ARTICLES:
        if article["scope"] == "standard":
            require_hash(PACKAGES / (article["name"] + ".art"), article["sha256"])
    if args.full or args.coverage or args.library:
        tool = reference_tool()
        with tempfile.TemporaryDirectory(dir=OUT) as work:
            if args.full:
                reference(tool, Path(work))
            if args.candle:
                candle_reference(tool, Path(work), args.full)
            coverage(tool, Path(work), args.library)
    run("proofs, signatures, consumer and negative controls", LEAP, "build", "--wfail",
        "+Hol2Lean", "+Tests.Signatures", "+Tests.Consumer", "+Tests.Reader",
        "+Tests.WithoutReverse", "+Tests.Audit", "+Tests.Bytes")
    # This file writes reports. Give it a fresh module name so a cache hit
    # cannot suppress its IO when .replay was removed between runs.
    with tempfile.TemporaryDirectory(dir=ROOT / "Tests", prefix="Inventory") as tmp:
        driver = Path(tmp) / "Generate.lean"
        driver.write_bytes((ROOT / "Tests/Generate.lean").read_bytes())
        file_check("article inventory", driver.relative_to(ROOT))
    _, audit = file_check("transitive dependency audit", "Tests/Audit.lean")
    exports = verify_inventory(audit)
    packages = profiles(args.library)
    survey = {}
    if args.library:
        _, log = file_check("remaining package survey", "Tests/Survey.lean")
        for article in ARTICLES:
            if article["scope"] != "survey":
                continue
            name = article["name"]
            m = re.search(rf"{re.escape(name)} (\d+)ms ([^\n]+)", log)
            require(m, f"Missing survey for {name}")
            survey[name] = dict(source=article["exports"], checked=0, ms=int(m[1]), blocker=m[2])
    negatives()
    if args.scale:
        file_check("synthetic proof", "Tests/Scale.lean")
    result = dict(leap=version.strip(), openTheory=PIN, packages=packages, exports=exports,
                  consumer=proof_audit(audit, "consumer"), survey=survey, stages=measurements)
    if args.candle:
        result["candle"] = candle()
    (OUT / "results.json").write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n")
    print("All checks passed. See .replay/results.json")


if __name__ == "__main__":
    main()
