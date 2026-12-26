#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -f "$tmp/simple" "$tmp/actual"; rmdir "$tmp"' EXIT
"${CXX:-c++}" -O3 -std=c++17 code/simple.cpp -o "$tmp/simple"
"$tmp/simple" > "$tmp/actual"
diff -u expected/simple.out "$tmp/actual"
