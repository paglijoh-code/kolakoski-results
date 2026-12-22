#!/bin/bash
# Exact finite checks for the one-ray note (a few seconds, one core, standard library only).
set -euo pipefail
cd "$(dirname "$0")"
python3 -I code/checks.py | diff -u expected/checks.log - && echo "PASS: laws, growth inequalities, identity (8), rows of K, constant ray over {1,3}"
