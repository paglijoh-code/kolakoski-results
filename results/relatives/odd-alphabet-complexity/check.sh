#!/usr/bin/env bash
# About 20 seconds; standard-library Python 3.
set -euo pipefail
cd "$(dirname "$0")"
python3 -I code/check.py | diff expected/check.expected -
echo "odd-alphabet-complexity: all checks passed"
