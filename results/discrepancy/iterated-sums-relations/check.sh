#!/usr/bin/env bash
# Reruns the finite checks and compares them with expected/. Python 3, standard library, one core, a few seconds.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
nice -n 10 python3 -I -B code/check.py | diff expected/check.expected -
echo "iterated-sums-relations: all checks passed"
