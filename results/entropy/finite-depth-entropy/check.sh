#!/usr/bin/env bash
# Needs Python 3 with NumPy.  Under a minute.
set -euo pipefail
cd "$(dirname "$0")"
for f in entropies walks diameter; do
  python3 -I code/$f.py | diff expected/$f.expected -
  echo "ok   $f"
done
echo "finite-depth-entropy: all checks passed"
