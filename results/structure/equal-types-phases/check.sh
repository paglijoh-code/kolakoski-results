#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
nice -n 10 python3 -I -B code/check.py | diff expected/check.expected -
nice -n 10 python3 -I -B code/limit.py | diff expected/limit.expected -
echo "equal-types-phases: all checks passed"
