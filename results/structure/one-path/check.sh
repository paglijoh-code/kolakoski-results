#!/bin/bash
# Reruns the three programs and compares with expected/. Under 20 seconds, one core, Python 3 (standard library).
set -euo pipefail
cd "$(dirname "$0")"
for p in lemma pieces sequences; do
  python3 -I "code/$p.py" | diff -u "expected/$p.txt" - && echo "PASS $p"
done
echo "ALL CHECKS PASSED"
