#!/bin/bash
# Reruns the two programs on the first 10^6 letters of K and compares with expected/. Under 30 seconds, one core, Python 3 with numpy.
set -euo pipefail
cd "$(dirname "$0")"
for p in gaps follow; do
  python3 -B "code/$p.py" 1000000 | diff -u "expected/${p}_1e6.txt" - && echo "PASS $p"
done
echo "ALL CHECKS PASSED"
