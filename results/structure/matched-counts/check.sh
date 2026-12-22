#!/usr/bin/env bash
# Needs Python 3 with NumPy.  Under a minute.
set -euo pipefail
cd "$(dirname "$0")"
python3 -I code/check.py | diff expected/check.expected -
echo "matched-counts: all checks passed"
