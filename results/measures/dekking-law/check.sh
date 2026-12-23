#!/usr/bin/env bash
# Runs the finite checks of NOTE.md (about ten seconds, Python 3, standard library only) and compares with expected/.
set -euo pipefail
cd "$(dirname "$0")"
python3 -I code/check.py | diff expected/check.expected -
python3 -I code/component_13.py | diff expected/component_13.expected -
python3 -I code/returns.py | diff expected/returns.expected -
echo "dekking-law: all checks passed"
