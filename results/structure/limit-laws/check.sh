#!/usr/bin/env bash
# Tests of formulas and constants. Standard-library Python 3, a few seconds. No proof uses them.
set -euo pipefail
cd "$(dirname "$0")"
python3 -I -B code/laws.py | diff expected/laws.expected -
echo "limit-laws: all checks passed"
