#!/bin/sh
# Reruns the checks and compares with the stored output (about 10 s, one core).
set -e
cd "$(dirname "$0")"
python3 -I code/check.py | diff - expected/check.txt
echo "even-spreading: ok"
