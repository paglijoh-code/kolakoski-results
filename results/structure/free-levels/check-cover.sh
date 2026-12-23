#!/usr/bin/env bash
# Optional: all strings of 24 bits in one smooth word (Section 6.6, after Proposition F). Needs g++ (or set CXX). About two minutes, about 200 MB.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
"${CXX:-g++}" -O2 -o "$tmp/cover" code/cover.cpp
nice -n 10 "$tmp/cover" 14 18 24 | diff expected/cover24.expected -
echo "free-levels: all strings of 24 bits found"
