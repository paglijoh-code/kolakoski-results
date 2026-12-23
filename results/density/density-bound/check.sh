#!/bin/bash
# Reduced-parameter rerun of the density-bound certificates (about 3.5 minutes on one core, less with three; under 3 GB).
# Compiles both independent programs, runs them on smaller towers (d = 20, 24, 26 levels instead of 28),
# checks they agree with each other and with the logged outputs in expected/, checks chunk additivity,
# the minimal two-letter expansion lengths, and the smooth-word recognizers.
# For Theorem C (one counted row) it reruns two small towers and checks the logs of the long run (coverage of all roots, sums,
# equal totals), the additive constant and Lemma 3 on random words.  The full certificates are described in README.md.
# Exit code 0: all passed.  1: a check failed.  2: a log of a long run is incomplete.
set -euo pipefail
cd "$(dirname "$0")"
W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-1}
g++ -std=c++17 -O2 -fopenmp code/passage.cpp -o "$W/passage"   # program A
g++ -std=c++17 -O2 -fopenmp code/search.cpp  -o "$W/search"    # program B (independent)
g++ -O2 code/minpair.cpp -o "$W/minpair"
g++ -O2 code/ends.cpp -o "$W/ends"
g++ -std=c++17 -O2 -fopenmp code/recog.cpp   -o "$W/recog"
normA() { grep '^sign=' | sed -E 's/^sign=(-?[0-9]+) live=([0-9]+) longest=([0-9]+) max_excess=([0-9]+) unresolved=([0-9]+).*/sign=\1 live=\2 longest=\3 maxB=\4 unresolved=\5/; s/^sign=1 /sign=+1 /'; }
normB() { grep '^sign=' | sed -E 's/^sign=([+-][0-9]+) ppm=[0-9]+ roots=[^ ]+ live=([0-9]+) longest=([0-9]+) maxB=([0-9]+) .* unresolved=([0-9]+) .*/sign=\1 live=\2 longest=\3 maxB=\4 unresolved=\5/'; }
fail=0
# The two longest jobs run in the background; program A at d = 26 (1.5 GB) starts only after program B at d = 26 (1.0 GB) has ended.
runA() { nice -n 10 "$W/passage" $1 $2 $3 2048 $1 | normA > "$W/A_$1_$2"; }
runB() { nice -n 10 "$W/search" run $1 $2 $3 2048 $1 0 $(($1/2)) | normB > "$W/B_$1_$2"; }
runB 26 13 250 & pB=$!
"$W/minpair" > "$W/minpair_all.txt" & pM=$!
for c in "20 10 900" "24 12 400" "20 1 900" "24 1 600"; do runA $c; runB $c; done
wait $pB || { echo "FAIL program B, d=26"; exit 1; }
runA 26 13 250
for c in "20 10 900" "24 12 400" "26 13 250" "20 1 900" "24 1 600"; do set -- $c; d=$1; r=$2; p=$3
  if diff -u "$W/A_${d}_$r" "$W/B_${d}_$r" && diff -u expected/small_d${d}_r${r}_ppm${p}.txt "$W/A_${d}_$r"; then
    echo "PASS d=$d r=$r ppm=$p: programs agree and match expected"; else echo "FAIL d=$d r=$r"; fail=1; fi
done
# chunk additivity (d=20): two block ranges sum to the unchunked run
BLO=0 BHI=64   "$W/passage" 20 10 900 2048 20 > "$W/chunk_1"
BLO=64 BHI=128 "$W/passage" 20 10 900 2048 20 > "$W/chunk_2"
for s in 1 -1; do
  sg=$s; [ $s = 1 ] && sg=+1
  full=$(grep "^sign=$sg " "$W/A_20_10" | sed -E 's/.*live=([0-9]+) .*maxB=([0-9]+).*/\1 \2/')
  got=$(grep -h "^sign=$s " "$W"/chunk_1 "$W"/chunk_2 | sed -E 's/.*live=([0-9]+) .*max_excess=([0-9]+).*/\1 \2/' | awk '{L+=$1; if($2>M)M=$2} END{print L, M}')
  if [ "$full" = "$got" ]; then echo "PASS chunk additivity sign=$sg ($got)"; else echo "FAIL chunk sign=$sg: $full vs $got"; fail=1; fi
done
# minimal expansion length of two consecutive input letters after h levels (h=16 gives 496 >= 388)
wait $pM || { echo "FAIL minpair"; exit 1; }; head -16 "$W/minpair_all.txt" > "$W/minpair.txt"
if diff -u expected/minpair_h1-16.txt "$W/minpair.txt"; then echo "PASS minpair (h=16: 496)"; else fail=1; fi
# recognizers of finite smooth words: brute force n<=14, prefix tree n<=40, generative set n<=30, factors of K
if "$W/recog" 14 40 30 60 | tail -1 | diff -u expected/recog.txt -; then echo "PASS recognizers agree"; else fail=1; fi
# one counted row: the two signs have the same tree (Theorem C)
for t in 20 24; do
  if [ "$(sed -n 's/^sign=+1 //p' "$W/A_${t}_1")" = "$(sed -n 's/^sign=-1 //p' "$W/A_${t}_1")" ]; then echo "PASS d=$t r=1: equal totals for both signs"
  else echo "FAIL signs d=$t"; fail=1; fi
done
# Theorem C: additive constant, logs of the long run, Lemma 3 on random words
"$W/ends" > "$W/ends.txt"
if diff -u expected/ends.txt "$W/ends.txt"; then echo "PASS expansions of one letter (sum 584)"; else fail=1; fi
rc=0; python3 -I code/smooth_check.py "$W/ends.txt" || rc=$?
if [ $rc = 0 ]; then echo "PASS logs, constant and Lemma 3"; elif [ $rc != 2 ]; then echo "FAIL smooth_check"; fail=1; fi
if [ $fail != 0 ]; then echo "SOME CHECKS FAILED"; exit 1; fi
if [ $rc = 2 ]; then echo "INCOMPLETE: no check failed, but a log of a long run is not complete"; exit 2; fi
echo "ALL CHECKS PASSED"
