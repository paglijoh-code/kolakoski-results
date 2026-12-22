#!/usr/bin/env bash
# Needs Python 3 with NumPy.  About fifteen seconds.
set -euo pipefail
cd "$(dirname "$0")"
for f in flips leaves product path marks splits dilute; do
  python3 -I "code/$f.py" | diff "expected/$f.expected" -
done
echo "decoding-group-random-elements: all checks passed"
