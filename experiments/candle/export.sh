#!/bin/sh
# Build the HOL4 logger and Candle in a new, private directory.
set -eu
if [ "$#" -ne 1 ]; then
    echo "usage: $0 NEW-WORK-DIRECTORY" >&2
    exit 2
fi
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
mkdir "$1"
work=$(CDPATH='' cd -- "$1" && pwd)
cd "$work"

fetch_source() {
    git init -q "$1"
    git -C "$1" fetch --depth 1 "$2" "$3"
    git -C "$1" checkout --detach FETCH_HEAD
    test "$(git -C "$1" rev-parse HEAD)" = "$3"
}

fetch_source cakeml https://github.com/CakeML/cakeml.git b149d738c9e784fde5ade985097bc26ec3ee19e6
fetch_source HOL https://github.com/HOL-Theorem-Prover/HOL.git b92a6db59ff2b41870fb3481adec0323bdb8803f
python3 "$here/prepare.py" "$work"
export HOLDIR="$work/HOL" CAKEMLDIR="$work/slice" HOL_TRACE_MODE=export
export PATH="$HOLDIR/bin:$PATH"
cd "$HOLDIR"
poly --script tools/smart-configure.sml
bin/build --otknl --no-helpdocs --seq=tools/sequences/upto-hol -j1
cd "$CAKEMLDIR/candle/standard/monadic"
"$HOLDIR/bin/Holmake" --no_preexecs --qof -j1 candleRefl.art
test -s candleRefl.art
python3 "$here/signature.py"
echo "$PWD/candleRefl.art"
