#!/usr/bin/env bash
# Reruns the finite checks and diffs against expected/. Needs python3 with sympy and numpy.
set -euo pipefail
cd "$(dirname "$0")"
B=$(mktemp -d); trap 'rm -rf "$B"' EXIT
fail=0
for f in identities_check pisot_check window_check; do
  python3 -I code/$f.py > "$B/$f.out"
  if diff -u "expected/$f.out" "$B/$f.out"; then echo "ok  $f"; else echo "FAIL $f"; fail=1; fi
done
exit $fail
