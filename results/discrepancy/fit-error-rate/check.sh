#!/usr/bin/env bash
# Reruns the finite checks and diffs against expected/. Needs python3 (standard library) and numpy. About 50 s.
set -euo pipefail
cd "$(dirname "$0")"
B=$(mktemp -d); trap 'rm -rf "$B"' EXIT
fail=0
for f in audit finite_lemma_check pisot_enclosure power_errors; do
  nice -n 10 python3 -I -B code/$f.py > "$B/$f.out"
  if diff -u "expected/$f.out" "$B/$f.out"; then echo "ok  $f"; else echo "FAIL $f"; fail=1; fi
done
exit $fail
