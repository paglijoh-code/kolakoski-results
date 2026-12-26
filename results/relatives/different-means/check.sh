#!/usr/bin/env bash
# Reruns the checks and compares them with expected/. Python 3, standard library. Less than a minute.
set -euo pipefail
cd "$(dirname "$0")"
nice -n 10 python3 -I -B code/check.py | diff expected/check.expected -
nice -n 10 python3 -I -B code/columns.py code/table.txt | diff expected/columns.expected -
nice -n 10 python3 -I -B code/odd.py | diff expected/odd.expected -
nice -n 10 python3 -I -B code/loops.py | diff expected/loops.expected -
nice -n 10 python3 -I -B code/loops_second.py | diff expected/loops_second.expected -
nice -n 10 python3 -I -B code/six.py | diff expected/six.expected -
nice -n 10 python3 -I -B code/six_second.py | diff expected/six_second.expected -
echo "different-means: all checks passed"
