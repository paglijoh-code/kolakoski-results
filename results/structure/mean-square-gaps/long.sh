#!/bin/bash
# The same two programs on the first 10^7 letters (about a minute, under 1 GB).
set -euo pipefail
cd "$(dirname "$0")"
for p in gaps follow; do
  python3 -B "code/$p.py" 10000000 | diff -u "expected/${p}_1e7.txt" - && echo "PASS $p (10^7)"
done
