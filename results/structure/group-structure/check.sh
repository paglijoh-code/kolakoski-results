#!/usr/bin/env bash
# Needs GAP (on PATH as `gap`), Python 3 with NumPy and SciPy, and a C++17 compiler (g++).
# A few minutes; the ball enumeration of ball.cpp uses about 1.6 GB of memory.
set -euo pipefail
cd "$(dirname "$0")/code"
gap -q levels.g < /dev/null | diff ../expected/levels.expected -
gap -q branch.g < /dev/null | diff ../expected/branch.expected -
gap -q comparison.g < /dev/null | diff ../expected/comparison.expected -
python3 -I sections.py | diff ../expected/sections.expected -
python3 -I isotypic.py | diff ../expected/isotypic.expected -
python3 -I signclass.py | diff ../expected/signclass.expected -
python3 -I gap_certificate.py 3 14 2>/dev/null | diff ../expected/gap_certificate.expected -
python3 -I amenable.py | diff ../expected/amenable.expected -
python3 -I relator34.py | diff ../expected/relator34.expected -
python3 -I verify_L9.py | diff <(echo "OK: index 16, 128 surjections, rank 15, 128 distinct kernels") -
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
g++ -O2 -std=c++17 -o "$tmp/ball" ball.cpp
"$tmp/ball" G 16 24 6 26 2>/dev/null | awk '$1=="ret"{print $1,$2,$3; next}{print}' | diff ../expected/ball.expected -
echo "group-structure: all checks passed"
