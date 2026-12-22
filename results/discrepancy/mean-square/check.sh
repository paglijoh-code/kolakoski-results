#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -I code/check.py | diff expected/check.expected -
python3 -I code/towers_check.py | diff expected/towers_check.expected -
echo "mean-square: all checks passed"
