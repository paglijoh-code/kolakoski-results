#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -I code/decodeevents.py | diff -u expected/decodeevents.txt -
echo "parity-palindrome decoding certificate passed"
