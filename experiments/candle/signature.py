"""Restrict HOL4's symbol inventory to the constant names used by this export."""

from pathlib import Path
import sys

name = sys.argv[1] if len(sys.argv) > 1 else "candleRefl"

lines = Path(f"{name}.art").read_text().splitlines()
symbols = set()
for i, command in enumerate(lines):
    if command != "const":
        continue
    symbol = lines[i - 1]
    if not symbol.startswith('"') or not symbol.endswith('"'):
        raise ValueError(f"Expected a direct name before const at line {i+1}")
    symbols.add(symbol[1:-1])

schemes = {}
for row in Path("theory-signatures.tsv").read_text().splitlines():
    symbol, _, scheme = row.partition("\t")
    if symbol in symbols:
        if symbol in schemes and schemes[symbol] != scheme:
            raise ValueError(f"Ambiguous HOL4 scheme for {symbol}")
        schemes[symbol] = scheme
if not symbols or symbols != schemes.keys():
    raise ValueError(f"Missing schemes for {symbols - schemes.keys()}")
Path(f"{name}.tsv").write_text("".join(f"{n}\t{schemes[n]}\n" for n in sorted(symbols)))
