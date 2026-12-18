#!/bin/bash
# Reduced-parameter rerun of the density-bound certificate (about 1 minute, under 2 GB).
# Compiles both independent programs, runs them on smaller towers (d = 20, 24, 26 levels instead of 28),
# checks they agree with each other and with the logged outputs in expected/, checks chunk additivity,
# the minimal two-letter expansion lengths, and the smooth-word recognizers.
# The full certificate (d = 28, 2^28 roots, about 2 hours per program) is described in README.md.
set -euo pipefail
cd "$(dirname "$0")"
W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-2}
g++ -std=c++17 -O2 -fopenmp code/passage.cpp -o "$W/passage"   # program A
g++ -std=c++17 -O2 -fopenmp code/search.cpp  -o "$W/search"    # program B (independent)
g++ -O2 code/minpair.cpp -o "$W/minpair"
g++ -std=c++17 -O2 -fopenmp code/recog.cpp   -o "$W/recog"
normA() { grep '^sign=' | sed -E 's/^sign=(-?[0-9]+) live=([0-9]+) longest=([0-9]+) max_excess=([0-9]+) unresolved=([0-9]+).*/sign=\1 live=\2 longest=\3 maxB=\4 unresolved=\5/; s/^sign=1 /sign=+1 /'; }
normB() { grep '^sign=' | sed -E 's/^sign=([+-][0-9]+) ppm=[0-9]+ roots=[^ ]+ live=([0-9]+) longest=([0-9]+) maxB=([0-9]+) .* unresolved=([0-9]+) .*/sign=\1 live=\2 longest=\3 maxB=\4 unresolved=\5/'; }
fail=0
for c in "20 10 900" "24 12 400" "26 13 250"; do set -- $c; d=$1; r=$2; p=$3
  nice -n 10 "$W/passage" $d $r $p 2048 $d | normA > "$W/A_$d"
  nice -n 10 "$W/search" run $d $r $p 2048 $d 0 $((d/2)) | normB > "$W/B_$d"
  if diff -u "$W/A_$d" "$W/B_$d" && diff -u expected/small_d${d}_r${r}_ppm${p}.txt "$W/A_$d"; then
    echo "PASS d=$d r=$r ppm=$p: programs agree and match expected"; else echo "FAIL d=$d"; fail=1; fi
done
# chunk additivity (d=20): two block ranges sum to the unchunked run
BLO=0 BHI=64   "$W/passage" 20 10 900 2048 20 > "$W/chunk_1"
BLO=64 BHI=128 "$W/passage" 20 10 900 2048 20 > "$W/chunk_2"
for s in 1 -1; do
  sg=$s; [ $s = 1 ] && sg=+1
  full=$(grep "^sign=$sg " "$W/A_20" | sed -E 's/.*live=([0-9]+) .*maxB=([0-9]+).*/\1 \2/')
  got=$(grep -h "^sign=$s " "$W"/chunk_1 "$W"/chunk_2 | sed -E 's/.*live=([0-9]+) .*max_excess=([0-9]+).*/\1 \2/' | awk '{L+=$1; if($2>M)M=$2} END{print L, M}')
  if [ "$full" = "$got" ]; then echo "PASS chunk additivity sign=$sg ($got)"; else echo "FAIL chunk sign=$sg: $full vs $got"; fail=1; fi
done
# minimal expansion length of two consecutive input letters after h levels (h=16 gives 496 >= 388)
"$W/minpair" > "$W/minpair_all.txt"; head -16 "$W/minpair_all.txt" > "$W/minpair.txt"
if diff -u expected/minpair_h1-16.txt "$W/minpair.txt"; then echo "PASS minpair (h=16: 496)"; else fail=1; fi
# recognizers of finite smooth words: brute force n<=14, prefix tree n<=40, generative set n<=30, factors of K
if "$W/recog" 14 40 30 60 | tail -1 | diff -u expected/recog.txt -; then echo "PASS recognizers agree"; else fail=1; fi
if [ $fail = 0 ]; then echo "ALL CHECKS PASSED"; else echo "SOME CHECKS FAILED"; exit 1; fi
