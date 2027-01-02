#!/bin/sh
# Export proof-free statements from built HOL4 theories.
# Usage: export.sh HOL_DIRECTORY CAKEML_SLICE OUTPUT_DIRECTORY [ARTICLE ...]
# The listed articles, their names and their constant signatures are copied here.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
hol=$(cd "$1" && pwd -P); slice=$(cd "$2" && pwd -P)
mkdir -p "$3" "$slice/statements"; out=$(cd "$3" && pwd -P)
shift 3
# The termination experiment only needs the patched holSyntax slice.
theory=statements
if [ "$#" -eq 1 ] && [ "$1" = holSyntaxTermination ]; then
  theory=termination
else
  cp -p "$here/functionTypingScript.sml" "$here/referenceFragmentScript.sml" "$here/callFragmentScript.sml" \
    "$here/dataFragmentScript.sml" "$here/matchFragmentScript.sml" "$here/openFragmentScript.sml" \
    "$here/opsFragmentScript.sml" "$here/primFragmentScript.sml" \
    "$slice/statements/"
fi
cat "$here/${theory}Script.sml" "$here/../candle/signature.sml" > "$slice/statements/${theory}Script.sml"
cd "$slice/statements"
HOLDIR=$hol CAKEMLDIR=$slice HOL_TRACE_MODE=export STATEMENTS=$out PATH=$hol/bin:$PATH \
  "$hol/bin/Holmake" --no_preexecs --qof -j1 "${theory}Theory.uo" > build.log 2>&1 || { tail -20 build.log; exit 1; }
grep EXPORT build.log
mv theory-signatures.tsv "$out/"
cd "$out"
for name in "$@"; do
  python3 -B "$here/../candle/signature.py" "$name"
  cp "$name.art" "$name.names" "$name.tsv" "$here/"
done
