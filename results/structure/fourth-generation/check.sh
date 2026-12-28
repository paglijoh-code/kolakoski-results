#!/usr/bin/env bash
# Default checks include both sharp chain bounds. --full also checks the
# two long K witnesses and the smooth-row example. --search repeats discovery.
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-}" in
    ""|--full|--search) ;;
    *) echo "Usage: $0 [--full|--search]" >&2; exit 2 ;;
esac
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
run() {
    local name=$1
    shift
    "$@" > "$tmp/$name.txt"
    diff -u "expected/$name.txt" "$tmp/$name.txt"
    echo "PASS $name"
}
build() {
    "${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra "code/$1.cpp" -o "$tmp/$1"
}
python3 -c 'assert __debug__; import sys; sys.exit(not __debug__)'
run tables python3 -B code/tables.py
run certify python3 code/certify.py
run alphabets python3 code/alphabets.py
build independent
run independent "$tmp/independent"
build witness
run witness "$tmp/witness"
build boundary
run boundary "$tmp/boundary"
if [[ -n "${1:-}" ]]; then
    build measure
    run measure "$tmp/measure"
    build branch
    run branch "$tmp/branch"
    build rule
    run rule "$tmp/rule"
    run full "$tmp/witness" --full
    build smooth
    run smooth "$tmp/smooth" 14
    run smooth "$tmp/smooth" 15
fi
if [[ "${1:-}" == --search ]]; then
    build scan
    run scan "$tmp/scan" 2500000000
fi
