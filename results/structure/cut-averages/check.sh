#!/usr/bin/env bash
# About 20 seconds, one core, under 1 GB. Needs Python 3 (standard library) and g++.
set -euo pipefail
cd "$(dirname "$0")"
W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
export PYTHONDONTWRITEBYTECODE=1
python3 -I -B code/words.py > "$W/words.out"
diff expected/words.expected "$W/words.out"
g++ -O2 -std=c++17 code/lengths.cpp -o "$W/lengths"
"$W/lengths" 25 | python3 -I -B code/bounds.py > "$W/bounds.out"
diff expected/bounds.expected "$W/bounds.out"
echo "cut-averages: all checks passed"
