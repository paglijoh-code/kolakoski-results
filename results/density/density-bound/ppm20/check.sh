#!/bin/bash
# Quick check of the 20 ppm bound: hashes, small cases, starting cuts, logs. Not the full search.
set -eu
set -o pipefail
cd "$(dirname "$0")"
sha256sum --quiet -c SHA256SUMS && echo "PASS hashes"
W=$(mktemp -d); trap 'rm -r "$W"' EXIT
cp -r lab evidence "$W/"; here=$PWD; cd "$W"; mkdir -p lab/bin
g++ -O3 -std=c++20 -fopenmp -march=native lab/guard.cpp -o lab/bin/guard
python3 lab/audit_small.py | diff - "$here/evidence/audit_small.log" && echo "PASS 20 small cases"
for c in "12 300 1" "12 300 -1" "14 400 1" "14 400 -1"; do set -- $c
  python3 lab/small.py $1 $2 $3 > one
  lab/bin/guard $1 $1 $2 $3 5 6 4096 > two
  a=$(sed -nE 's/.*gate ([0-9]+) live ([0-9]+) longest ([0-9]+) max ([0-9]+).*/\1 \2 \3 \4/p' one)
  b=$(sed -nE 's/^total gate=([0-9]+) live=([0-9]+) longest=([0-9]+) max_score=([0-9]+) unresolved=0 .*EXHAUSTED/\1 \2 \3 \4/p' two)
  x=$(sed -nE 's/^seed //p' one); y=$(sed -nE 's/^seed=(-?[0-9]+) seed_state=([0-9]+) seed_cost=(-?[0-9]+) .*/\1 \2 \3/p' two)
  [ -n "$a" ] && [ "$a" = "$b" ] && [ -n "$x" ] && [ "$x" = "$y" ] || { echo "FAIL small case $c"; exit 1; }
  cat one >> small.log
done
diff small.log "$here/evidence/small.log" && echo "PASS 4 small cases of the paper"
python3 lab/check_seed.py | diff - "$here/evidence/seed.log" && echo "PASS starting cuts"
python3 lab/check_run.py > /dev/null && diff evidence/summary.json "$here/evidence/summary.json" && echo "PASS logs of the full runs"
for z in "A 1" "B -1"; do set -- $z
  l=$(awk -v k=$1 'substr($1,1,1)==k && NR>1 {s+=$2; n++} END {if (n==256) printf "%.0f", s}' evidence/lean-counts.tsv)
  s=$(sed -nE 's/^total .* live=([0-9]+) .*/\1/p' "evidence/short$2.log"); f=$(sed -nE 's/^total .* live=([0-9]+) .*/\1/p' "evidence/full$2.log")
  [ $((l - s)) = "$f" ] || { echo "FAIL Lean counts, sign $2"; exit 1; }
done; echo "PASS Lean counts minus short words = totals of the full runs"
echo "ALL CHECKS PASSED (the full search was not repeated)"
