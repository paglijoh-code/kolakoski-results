#!/usr/bin/env bash
# Under a minute; standard-library Python 3.
set -euo pipefail
cd "$(dirname "$0")"
python3 -I code/check.py | diff expected/check.expected -
echo "complexity-exponent: all checks passed"
