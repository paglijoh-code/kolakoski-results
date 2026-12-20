#!/usr/bin/env bash
# Needs GAP (on PATH as `gap`) and Python 3 with NumPy and SciPy. A few minutes.
set -euo pipefail
cd "$(dirname "$0")/code"
gap -q levels.g < /dev/null | diff ../expected/levels.expected -
gap -q branch.g < /dev/null | diff ../expected/branch.expected -
python3 -I sections.py | diff ../expected/sections.expected -
python3 -I isotypic.py | diff ../expected/isotypic.expected -
python3 -I signclass.py | diff ../expected/signclass.expected -
echo "group-structure: all checks passed"
