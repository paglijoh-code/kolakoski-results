#!/usr/bin/env bash
# Reruns the checks and compares them with expected/. Python 3, standard library, one core, about ten seconds.
set -euo pipefail
cd "$(dirname "$0")"
nice -n 10 python3 -I -B code/check.py | diff expected/check.expected -
nice -n 10 python3 -I -B code/groups.py | diff expected/groups.expected -
nice -n 10 python3 -I -B code/cover.py 5 10 14 18 | diff expected/cover.expected -
echo "free-levels: all checks passed"
