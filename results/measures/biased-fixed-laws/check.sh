#!/usr/bin/env bash
set -e
cd "$(dirname "$0")/code"
python3 -I three_edge_check.py | diff - ../expected/three_edge_check.txt
echo "biased-fixed-laws: check passes"
