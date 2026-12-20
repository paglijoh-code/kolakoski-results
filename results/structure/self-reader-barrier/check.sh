#!/usr/bin/env bash
# Finite sanity checks for NOTE.md (crossing identities of Section 2, random self-readers over {1, 2, Q},
# the square list and inequality (5.2) on K). None is a step of a proof.
# Standard-library Python 3 only. About fifteen seconds.
set -euo pipefail
cd "$(dirname "$0")"
python3 -I code/checks.py | diff expected/checks.expected -
echo "self-reader-barrier: all checks passed"
