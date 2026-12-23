#!/usr/bin/env bash
# Reruns the checks and compares them with expected/. Python 3, standard library, one core, about 35 seconds.
set -euo pipefail
cd "$(dirname "$0")"
nice -n 10 python3 -I -B code/check.py | diff expected/check.expected -
nice -n 10 python3 -I -B code/model.py | diff expected/model.expected -
nice -n 10 python3 -I -B code/tiles.py 12 | diff expected/tiles12.expected -
nice -n 10 python3 -I -B code/tiles.py 16 | diff expected/tiles16.expected -
echo "rule-modulo-eight: all checks passed"
