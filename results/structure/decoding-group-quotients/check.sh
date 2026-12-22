#!/usr/bin/env bash
# Needs GAP (on PATH as `gap`).  About 45 seconds.
# `./check.sh all` also runs the list of subgroups of index at most 8 (Python 3 and GAP, one minute more).
set -euo pipefail
cd "$(dirname "$0")/code"
for f in coset identity depth frattini commutator; do
  gap -q -b "$f.g" < /dev/null | diff "../expected/$f.expected" -
done
if [ "${1:-}" = all ]; then
  tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
  python3 -I words.py > "$tmp/words.g"
  gap -q -b -c "words:=\"$tmp/words.g\";;" orbits.g < /dev/null | diff ../expected/orbits.expected -
fi
echo "decoding-group-quotients: all checks passed"
