#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
nice -n 10 python3 -I -B code/check.py | diff expected/check.expected -
echo "equal-types-phases: all checks passed"
