#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -I code/order.py 9 | diff expected/order.expected -
python3 -I code/closure.py | diff expected/closure.expected -
echo "macaulay-conjecture: all checks passed"
