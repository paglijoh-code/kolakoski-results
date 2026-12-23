#!/usr/bin/env bash
# Appendix B: the table of the 21 rounds, and the block of 4,177,387 letters of K without one of the four words.
# About 5 minutes, up to 1.3 GiB of memory.  The arithmetic that uses the table is in check.sh.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
python3 -I code/length_gap.py | diff expected/length_gap.expected -
g++ -O3 -std=c++17 code/avoid_rounds.cpp -o "$tmp/avoid_rounds"
"$tmp/avoid_rounds" | diff expected/avoid_rounds.expected -
echo "parity-columns: Appendix B checked"
