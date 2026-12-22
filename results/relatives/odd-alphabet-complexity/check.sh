#!/usr/bin/env bash
# About a minute; standard-library Python 3.
set -euo pipefail
cd "$(dirname "$0")"
python3 -I code/check.py | diff expected/check.expected -
python3 -I code/check2.py | diff expected/check2.expected -
echo "odd-alphabet-complexity: all checks passed"
