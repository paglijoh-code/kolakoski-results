#!/usr/bin/env bash
# ./check.sh           default, about 4 minutes, one core, 0.8 GB; gcc and g++ on x86-64, Python 3.
# ./check.sh --quick   the Python programs only, under a minute.
# The longer range in the data of Section 6.3 (one program) is in the folder of the note prefix-returns:
#                      ./check.sh --scan34 there, 3.6 hours on 2 cores, 2.3 GB.
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-}" in ""|--quick) ;; *) echo "unknown option $1"; exit 2;; esac
python3 -I code/check.py | diff expected/check.expected -
python3 -I code/backward.py | diff expected/backward.expected -
python3 -I code/mirror.py | diff expected/mirror.expected -
python3 -I code/doubles.py | diff expected/doubles.expected -
if [ "${1:-}" = --quick ]; then echo "three-predecessors: quick checks passed"; exit; fi
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
gcc -O2 -o $tmp/cut2_walk code/cut2_walk.c
$tmp/cut2_walk 100000000 | diff expected/cut2_walk.expected -
g++ -O2 -march=native -o $tmp/cut2_heights code/cut2_heights.cpp
$tmp/cut2_heights 100000000 9 | diff expected/cut2_heights.expected -
echo "three-predecessors: all checks passed"
