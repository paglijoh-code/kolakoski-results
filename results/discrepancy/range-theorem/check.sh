#!/usr/bin/env bash
# Rebuild and rerun the numerical checks for the range theorem, then diff against expected/.
# Fast subset (about a minute). Full runs: see README.md.
set -euo pipefail
cd "$(dirname "$0")"
B=$(mktemp -d); trap 'rm -rf "$B"' EXIT
gcc -O2 -o "$B/code" code/code.c
gcc -O2 -o "$B/avg" code/avg.c -lm
python3 -I code/consts.py > "$B/consts.out"
nice -n 10 "$B/code" K 20000000 4 10 > "$B/code_K.out"
nice -n 10 "$B/avg" 20000000 4 6 1048576 > "$B/avg_K.out"
fail=0
for f in consts code_K avg_K; do
  if diff -u "expected/$f.out" "$B/$f.out"; then echo "ok  $f"; else echo "FAIL $f"; fail=1; fi
done
exit $fail
