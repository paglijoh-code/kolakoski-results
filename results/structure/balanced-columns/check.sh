#!/usr/bin/env bash
# Tests of the formulas (a few seconds).  The proofs do not depend on them.
set -euo pipefail
cd "$(dirname "$0")"
python3 -I code/check.py | diff expected/check.expected -
echo "balanced-columns: checks passed"
