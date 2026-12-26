#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -I code/cuts40.py | diff -u expected/cuts40.out -
