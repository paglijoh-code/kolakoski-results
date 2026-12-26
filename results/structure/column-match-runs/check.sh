#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -I code/lifts.py | diff -u expected/lifts.txt -
echo "All vertex counts and rational bounds agree."
