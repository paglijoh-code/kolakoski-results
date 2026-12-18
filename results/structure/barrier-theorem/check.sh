#!/usr/bin/env bash
# Sanity check of the construction in NOTE.md Section 3 (indexing and parity control); not part of the proof.
set -euo pipefail
cd "$(dirname "$0")"
python3 -I code/splice100.py | diff expected/splice.expected -
echo "barrier-theorem: all checks passed"
