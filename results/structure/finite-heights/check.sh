#!/usr/bin/env bash
# Reruns the checks and compares them with expected/. Python 3, standard library, one core, a few seconds.
set -euo pipefail
cd "$(dirname "$0")"
nice -n 10 python3 -I -B code/check.py | diff expected/check.expected -
echo "finite-heights: all checks passed"
