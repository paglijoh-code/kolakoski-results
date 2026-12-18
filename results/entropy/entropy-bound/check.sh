#!/usr/bin/env bash
# Recompiles and reruns the programs and diffs their output against expected/.
# Usage: bash check.sh          fast subset (a few minutes): constants, literal cross-checks,
#                               weighted search for h = 2..14
#        bash check.sh full     everything, including the exhaustive searches (see README.md in this folder)
# Needs g++ (C++17, OpenMP) and python3. Memory use is under 1 GB.
set -euo pipefail
cd "$(dirname "$0")"
mode="${1:-subset}"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-4}"
# For h=18 several roots tie at ratio exactly 3650 and the one printed depends on thread scheduling.
# Normalise that (drop exact fraction, root and arg).
norm() { sed -E 's/ max=[0-9]+\/[0-9]+=/ max=/; s/ root=[0-9]+//; s/ arg=[0-9]+//'; }
ok() { echo "OK  $1"; }

python3 -I code/constants_and_witness.py | diff -u expected/constants_and_witness.out - ; ok constants_and_witness

g++ -O2 -std=c++17 code/literal_check.cpp -o "$tmp/literal_check"
{ "$tmp/literal_check" tab 3000 2>&1; "$tmp/literal_check" lit 7 2>&1; "$tmp/literal_check" wit 2>&1; } \
  | diff -u expected/literal_check.out - ; ok literal_check

g++ -O2 -std=c++17 -fopenmp code/weighted_search.cpp -o "$tmp/weighted_search"
hmax=14; [[ "$mode" == full ]] && hmax=18
for h in $(seq 2 $hmax); do "$tmp/weighted_search" "$h" 12 21 3650 1 9; done | norm \
  | diff -u <(norm < expected/weighted_search.out | head -n $(( (hmax-1)*11 ))) - ; ok "weighted_search h=2..$hmax"

if [[ "$mode" != full ]]; then echo "subset passed (run 'bash check.sh full' for the exhaustive searches)"; exit 0; fi

for f in unweighted_search unweighted_recheck weighted_recheck; do
  g++ -O2 -std=c++17 -fopenmp code/$f.cpp -o "$tmp/$f"
done
"$tmp/unweighted_search" 18 12 21 5400 1 2>"$tmp/witness.err" | diff -u expected/unweighted_search.out - ; ok unweighted_search
diff -u <(LC_ALL=C sort expected/unweighted_search.witnesses) <(LC_ALL=C sort "$tmp/witness.err") ; ok unweighted_search_witnesses
"$tmp/unweighted_recheck" | diff -u expected/unweighted_recheck.out - ; ok unweighted_recheck
"$tmp/weighted_recheck" | diff -u expected/weighted_recheck.out - ; ok weighted_recheck
echo "all checks passed"
