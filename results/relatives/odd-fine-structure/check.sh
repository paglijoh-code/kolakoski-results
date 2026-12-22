#!/usr/bin/env bash
# Finite checks and numerical values for NOTE.md. Under a minute, one core.
# Standard-library Python 3; the last check also needs a C compiler and is skipped without one.
set -euo pipefail
cd "$(dirname "$0")"
for f in pasts constant components; do
  python3 -I "code/$f.py" | diff "expected/$f.expected" -
done
if command -v cc >/dev/null; then
  tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
  cc -O2 -o "$tmp/count" code/count.c -lm
  "$tmp/count" | diff expected/count.expected -
  echo "odd-fine-structure: all checks passed"
else
  echo "odd-fine-structure: checks passed; code/count.c skipped (no C compiler)"
fi
