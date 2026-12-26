#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
for program in wing sweep; do
    "${CXX:-c++}" -std=c++17 -O3 "code/$program.cpp" -o "$build/$program"
done

check_count() {
    local failures=$1
    local cases=$2
    shift 2
    local summary
    summary=$("$@" | tail -n 1)
    if [[ $summary != "miss $failures of $cases "* ]]; then
        printf '%s\n' "$summary" >&2
        return 1
    fi
}

while read -r p f q target failures; do
    check_count "$failures" "$((1 << f))" "$build/wing" "$p" "$f" "$q" "$target" "$f"
    check_count "$failures" "$((1 << f))" "$build/sweep" "$p" "$f" "$q" "$target"
done <<'CONTROLS'
3 9 7 1 402
5 15 10 1023 25677
7 18 12 777 213612
8 20 12 1 522444
CONTROLS

if [[ ${1:-} == --full ]]; then
    while read -r p f q width; do
        for target in "$(((1 << q) - 1))" 1; do
            check_count 0 "$((1 << f))" "$build/wing" "$p" "$f" "$q" "$target" "$width"
            check_count 0 "$((1 << f))" "$build/sweep" "$p" "$f" "$q" "$target"
        done
    done <<'TRANSFERS'
12 29 13 30
13 30 14 31
14 31 15 31
TRANSFERS
    echo "parity transfers: all six recorded targets passed in both programs"
else
    echo "parity transfers: four nonzero controls passed in both programs"
fi
