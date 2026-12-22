#!/usr/bin/env bash
# About 20 seconds; standard-library Python 3.
set -euo pipefail
cd "$(dirname "$0")"
python3 -I code/check.py | diff expected/check.expected -
python3 -I code/backward.py | diff expected/backward.expected -
echo "three-predecessors: all checks passed"
