#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
python3 -I code/exceptional.py > "$tmp"
diff -u expected/exceptional.jsonl "$tmp"
