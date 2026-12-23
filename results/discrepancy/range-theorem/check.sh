#!/usr/bin/env bash
# Rebuild and rerun the numerical checks for the range theorem, then diff against expected/.
# Fast subset (about 15 seconds). ./check.sh --full also runs the large values of Section 9 (about 10 minutes, under 1 GB). Other full runs: see README.md.
set -euo pipefail
cd "$(dirname "$0")"
B=$(mktemp -d); trap 'rm -rf "$B"' EXIT
gcc -O2 -o "$B/code" code/code.c
gcc -O2 -o "$B/avg" code/avg.c -lm
gcc -O2 -o "$B/band_graph" code/band_graph.c
gcc -O2 -o "$B/columns" code/columns.c
python3 -I code/consts.py > "$B/consts.out"
nice -n 10 "$B/code" K 20000000 4 10 > "$B/code_K.out"
nice -n 10 "$B/avg" 20000000 4 6 1048576 > "$B/avg_K.out"
for r in $(seq 1 20); do nice -n 10 "$B/band_graph" $r 24; done > "$B/band_graph.out"
for r in $(seq 1 20); do nice -n 10 "$B/columns" $r 24; done > "$B/columns.out"
list="consts code_K avg_K band_graph columns"
if [ "${1:-}" = "--full" ]; then
  for r in $(seq 21 29) 33 34 40 41; do nice -n 10 "$B/band_graph" $r 24; nice -n 10 "$B/columns" $r 24; done > "$B/range_full.out"
  list="$list range_full"
fi
fail=0
for f in $list; do
  if diff -u "expected/$f.out" "$B/$f.out"; then echo "ok  $f"; else echo "FAIL $f"; fail=1; fi
done
exit $fail
