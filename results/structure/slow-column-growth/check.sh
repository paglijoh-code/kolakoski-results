#!/usr/bin/env bash
# r(k) for k <= 31, and finite tests of two mechanisms (a few seconds).
# The proofs do not depend on them.
set -euo pipefail
cd "$(dirname "$0")"
python3 -I code/check.py | diff expected/check.expected -
echo "slow-column-growth: checks passed"
