#!/usr/bin/env bash
# Section 6: the rank computation. Section 7: the covering search for J = 5, 6, the criterion, and tests on small cases. Section 4: a test of Lemma 4.5. Section 8: a test of Theorem 8.1.
# Needs a C and a C++17 compiler (gcc, g++) and Python 3. Under a minute. The longer runs are in long.sh.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
g++ -O3 -std=c++17 code/rank.cpp -o "$tmp/rank"
"$tmp/rank" | diff expected/rank.expected -
gcc -O3 code/cover.c -o "$tmp/cover"
{ "$tmp/cover" 4 0; "$tmp/cover" 5 6; "$tmp/cover" 6 8; } | diff expected/cover.expected -
python3 -I code/check.py | diff expected/check.expected -
python3 -I code/reflection.py | diff expected/reflection.expected -
python3 -I code/coinvariants.py | diff expected/coinvariants.expected -
echo "omission-markers: all checks passed"
