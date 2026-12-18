#!/bin/bash
# Exact-rational and literal-tower checks for the block-discrepancy note (a few seconds, standard library only).
set -euo pipefail
cd "$(dirname "$0")"
python3 -I code/checks.py | diff -u expected/checks.log - && echo "PASS: dual certificate, complement identity, literal towers"
