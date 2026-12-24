#!/bin/sh
# Reruns the three programs and compares with expected/ (under 30 s, one core; Python 3 with numpy).
set -e
cd "$(dirname "$0")"
python3 -I code/forks.py | diff - expected/forks.txt
python3 -I code/criterion.py | diff - expected/criterion.txt
python3 -I code/words.py | diff - expected/words.txt
echo "early-forks: ok"
