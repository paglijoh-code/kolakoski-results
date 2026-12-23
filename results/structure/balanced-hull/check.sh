#!/usr/bin/env bash
# Tests on small models, exact fractions. Standard-library Python 3, a few seconds. No proof uses them.
set -euo pipefail
cd "$(dirname "$0")"
python3 -I -B code/masses.py | diff expected/masses.expected -
echo "balanced-hull: all checks passed"
