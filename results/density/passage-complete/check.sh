#!/usr/bin/env bash
# Small cases of NOTE.md, a few seconds.  Python 3 (standard library).  If g++ and the search program of density-bound are
# there, the six counts of section 6 are rerun as well (about 20 seconds).  Set DB=path/to/passage.cpp if it lies elsewhere.
# With g++ also the bounds of Proposition 5 for 16 levels are certified (check-even.sh, a few seconds).
# check.sh --full adds the bounds for 20 and 21 levels (under a minute, up to 700 MB).
set -euo pipefail
MODE=${1:-}
cd "$(dirname "$0")"
W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
nice -n 10 python3 -I -B -c 'import sys; sys.path.insert(0, "code"); import runpy; runpy.run_path("code/check.py")' > "$W/check"
diff expected/check.expected "$W/check"
grep '^|' "$W/check" | while IFS= read -r line; do grep -qF -- "$line" NOTE.md || { echo "table row not in NOTE.md: $line"; exit 1; }; done
DB=${DB:-../density-bound/code/passage.cpp}
if [ -f "$DB" ] && command -v g++ > /dev/null; then
  g++ -std=c++17 -O2 -fopenmp "$DB" -o "$W/passage"
  for c in "16 8 1400" "16 8 700" "16 8 1000" "16 8 500" "18 9 1000" "18 9 500"; do
    set -- $c
    OMP_NUM_THREADS=1 nice -n 10 "$W/passage" $1 $2 $3 2048 $1 1 | awk -v c="$c" '/^sign/ {print c, $2, $3, $5}'
  done > "$W/cost"
  diff expected/cost.expected "$W/cost"
else
  echo "search program of density-bound not found: the counts of section 6 were not rerun"
fi
if command -v g++ > /dev/null; then ./check-even.sh $MODE; else echo "g++ not found: the bounds of Proposition 5 were not checked"; fi
echo "passage-complete: all checks passed"
