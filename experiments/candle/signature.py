"""Restrict HOL4's symbol inventory to the constant names used by this export."""

from pathlib import Path

lines = Path("candleRefl.art").read_text().splitlines()
symbols = set()
for i, command in enumerate(lines):
    if command != "const":
        continue
    name = lines[i - 1]
    if not name.startswith('"') or not name.endswith('"'):
        raise ValueError(f"Expected a direct name before const at line {i+1}")
    symbols.add(name[1:-1])

schemes = {}
for row in Path("theory-signatures.tsv").read_text().splitlines():
    name, _, scheme = row.partition("\t")
    if name in symbols:
        if name in schemes and schemes[name] != scheme:
            raise ValueError(f"Ambiguous HOL4 scheme for {name}")
        schemes[name] = scheme
if not symbols or symbols != schemes.keys():
    raise ValueError(f"Missing schemes for {symbols - schemes.keys()}")
Path("candleRefl.tsv").write_text("".join(f"{n}\t{schemes[n]}\n" for n in sorted(symbols)))
