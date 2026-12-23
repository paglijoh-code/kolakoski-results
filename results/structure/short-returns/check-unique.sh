#!/usr/bin/env bash
# Optional: recomputes U(n,n) exactly for n <= 11 and compares with expected/unique.expected. Needs g++ (or set CXX). About 10 seconds.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
"${CXX:-g++}" -O2 -o "$tmp/unique" code/unique.cpp
nice -n 10 "$tmp/unique" 1 11 | diff expected/unique.expected -
echo "short-returns: values of U(n,n) reproduced"
