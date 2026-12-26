#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
for name in literal reproduce; do
    "${CXX:-c++}" -std=c++17 -O3 "code/$name.cpp" -o "$build/$name"
done
"$build/literal" | diff -u expected/literal.out -
"$build/reproduce" | diff -u expected/results.txt -
if [[ ${1:-} == --full ]]; then
    "${CXX:-c++}" -std=c++17 -O3 code/rows.cpp -o "$build/rows"
    "$build/rows" | diff -u expected/rows.out -
fi
echo "single-row rank drop: literal and gap-wise checks passed"
