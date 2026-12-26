#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -f "$tmp/contact" "$tmp/actual"; rmdir "$tmp"' EXIT
"${CXX:-c++}" -O3 -std=c++17 code/contact.cpp -o "$tmp/contact"
"$tmp/contact" > "$tmp/actual"
diff -u expected/contact.out "$tmp/actual"
