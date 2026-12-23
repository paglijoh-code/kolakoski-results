#!/usr/bin/env bash
# Reruns the finite checks and compares them with expected/. Python 3, standard library. About ten seconds.
set -euo pipefail
cd "$(dirname "$0")"
nice -n 10 python3 -I -B code/check.py | diff expected/check.expected -
echo "rate-and-morphicity: all checks passed"
