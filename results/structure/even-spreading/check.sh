#!/bin/sh
# Reruns the checks and compares with the stored outputs (under 20 s, one core).
set -e
cd "$(dirname "$0")"
python3 -I code/check.py | diff - expected/check.txt
python3 -I code/check_top_a.py | diff - expected/check_top_a.txt
python3 -I code/check_top_b.py | diff - expected/check_top_b.txt
echo "even-spreading: ok"
