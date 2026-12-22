#!/usr/bin/env bash
# Tests of the lemmas on small cases, the constants, and the computation quoted in Remark 6.1.
# Standard-library Python 3 and g++. About 15 seconds, one core, under 1 GB.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
python3 -I code/stays.py | diff expected/stays.expected -
python3 -I code/cycle.py | diff expected/cycle.expected -
python3 -I code/criterion.py | diff expected/criterion.expected -
g++ -O2 -o "$tmp/parity" code/parity.cpp && "$tmp/parity" | diff expected/parity.expected -
echo "finitely-many-subsystems: all checks passed"
