#!/usr/bin/env bash
# A few seconds; standard-library Python 3.
set -euo pipefail
cd "$(dirname "$0")"
python3 -I code/check.py | diff expected/check.expected -
echo "three-predecessors: all checks passed"
