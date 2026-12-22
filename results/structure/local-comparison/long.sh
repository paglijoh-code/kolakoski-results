#!/usr/bin/env bash
# About 20 minutes on two cores, under 1 GB. Lines (S1) for z = 1... and (B) of the table once more, in the calculus of
# certificates.py. check.sh has already proved both lines with sections.py.
set -euo pipefail
cd "$(dirname "$0")"
W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
python3 -I -B code/certificates.py S1_1 > "$W/S1_1.out" & one=$!
python3 -I -B code/certificates.py B > "$W/B.out" & two=$!
bad=0
wait "$one" || bad=1
wait "$two" || bad=1
cat "$W/S1_1.out" "$W/B.out" | diff expected/long.expected - || bad=1
[ "$bad" = 0 ] || { echo "local-comparison: a long check FAILED"; exit 1; }
echo "local-comparison: long checks passed"
