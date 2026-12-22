#!/usr/bin/env bash
# Reruns the finite checks and diffs against expected/ (about a minute). Needs python3 with sympy and numpy.
set -euo pipefail
cd "$(dirname "$0")"
B=$(mktemp -d); trap 'rm -rf "$B"' EXIT
fail=0
for f in pisot_check window_check excursions_check logarithm_check patterns_check; do
  if python3 -I code/$f.py > "$B/$f.out" && diff -u "expected/$f.out" "$B/$f.out"; then echo "ok  $f"; else echo "FAIL $f"; fail=1; fi
done
exit $fail
