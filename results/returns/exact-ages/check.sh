#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
python3 -I code/bridges.py > "$tmp"
diff -u expected/bridges.out "$tmp"
python3 -I -B code/overlaps.py > "$tmp"
diff -u expected/overlaps.out "$tmp"
