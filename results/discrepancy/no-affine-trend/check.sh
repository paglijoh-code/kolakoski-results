#!/usr/bin/env bash
# Reruns the finite checks and diffs against expected/ (about 1.5 minutes on one core; about 2 minutes with --inputs). Needs python3 with sympy and numpy.
# ./check.sh --inputs also recomputes the two literature inputs (Appendix B; needs a C and a C++ compiler, about 15 s more).
set -euo pipefail
cd "$(dirname "$0")"
B=$(mktemp -d); trap 'rm -rf "$B"' EXIT
fail=0
for f in pisot_check window_check excursions_check logarithm_check patterns_check explicit_check runs_check pairs_check rows_check reversal_check; do
  if python3 -I code/$f.py > "$B/$f.out" && diff -u "expected/$f.out" "$B/$f.out"; then echo "ok  $f"; else echo "FAIL $f"; fail=1; fi
done
if [ "${1:-}" = "--inputs" ]; then
  cc -O2 -o "$B/m" code/inputs/chvatal_machine.c && c++ -O2 -o "$B/p" code/inputs/pisot_schur.cpp
  { "$B/m" 21 616904 1231743
    "$B/p" 1.499 1.501
    for k in $(seq 0 59); do lo=$(awk -v k=$k 'BEGIN{printf "%.3f", 1.300+0.005*k}'); hi=$(awk -v k=$k 'BEGIN{printf "%.3f", 1.305+0.005*k}'); "$B/p" $lo $hi | tail -1; done
  } > "$B/inputs.out"
  if diff -u expected/inputs.out "$B/inputs.out"; then echo "ok  inputs"; else echo "FAIL inputs"; fail=1; fi
fi
exit $fail
