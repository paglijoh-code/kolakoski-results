#!/usr/bin/env bash
# Reproduce Appendix C at cut 4. Pass --both for the additional AVX-512 VBMI test.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for prog in force_ones forward_sweep pc4; do
  g++ -O3 -std=c++17 -march=native "code/$prog.cpp" -o "$tmp/$prog"
done
{
  "$tmp/force_ones" 13 12 30 31 1389 1390
  "$tmp/forward_sweep" 12 30 13 1389
} | diff -u expected/cut4.expected -
"$tmp/pc4" 14 28 12 16383 3 | diff -u expected/ones14.expected -
"$tmp/pc4" 16 29 14 11118 5 | diff -u expected/pc4.expected -
echo "Cut 4 fixed-depth and three-move checks passed"
if [[ ${1:-} == --both ]]; then
  g++ -O3 -std=c++17 -march=native code/extend.cpp -o "$tmp/extend"
  "$tmp/extend" 28 11118 16 14 4 | sed -E 's/ time [0-9.]+$//' | diff -u expected/extend.expected -
  echo "Cut 4 two-move density check passed"
fi
