#!/usr/bin/env bash
# Reruns the exact checks and compares them with expected/. Python 3, standard library. Under a minute.
set -euo pipefail
cd "$(dirname "$0")"
nice -n 10 python3 -I -B code/check.py | diff expected/check.expected -
echo "short-returns: all checks passed"
