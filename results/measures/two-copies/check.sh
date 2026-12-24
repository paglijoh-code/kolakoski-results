#!/usr/bin/env bash
# Reruns the computations and compares them with expected/. Python 3 (standard library) and a C++ compiler, one core.
#   ./check.sh          exact checks and the tables for words of up to 512 letters: about 2 minutes, 700 MB of memory
#   ./check.sh --long   also the long row and the letters 1, 8: about 7 minutes more
# No proof in the note depends on these numbers.
set -euo pipefail
cd "$(dirname "$0")"
tmp="$(mktemp -d)"
trap 'rm -r "$tmp"' EXIT
"${CXX:-c++}" -O2 -o "$tmp/sample" code/sample.cpp
run() { local name="$1"; shift; nice -n 10 "$@" | diff "expected/$name.expected" -; echo "$name: ok"; }
run exact python3 -I -B code/exact.py
run count python3 -I -B code/count.py
run letters-12 "$tmp/sample" rows 1 2 0 36 4 20000 7 512
run periodic "$tmp/sample" rows 1 2 1 34 2 20000 7 512
run letters-13 "$tmp/sample" rows 1 3 0 20 2 20000 7 512
run forks "$tmp/sample" stop 36 4 5000 7 1 2 4 8 12 16
run kolakoski "$tmp/sample" K 20000000 2000000 256 16 64
if [ "${1:-}" = "--long" ]; then
  run letters-18 "$tmp/sample" rows 1 8 0 10 8 10000 7 2048
  run long-row "$tmp/sample" long 46 1000 7 512 1024 2048
fi
echo "two-copies: all checks passed"
