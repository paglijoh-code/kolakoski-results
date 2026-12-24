#!/usr/bin/env bash
# Proposition 5 (the alphabets {1,b}, b even) with code/potentials.cpp, one core, needs g++ (128-bit integers).
#   check-even.sh          b = 12, ..., 46 at 16 levels: a few seconds, about 10 MB
#   check-even.sh --full   also 20 levels for b = 4, 6, 8, 10, 22, 21 levels for b = 2, and the means of the last remark of
#                          section 5 at 20 and 22 levels: under a minute, up to 700 MB
# Each line "b d p q" asks for a certificate that no cycle at d levels has (#b - #1)/length > p/q.  So delta_b = p/(2q).
set -euo pipefail
FULL=""; [ "${1:-}" = "--full" ] && FULL=1
cd "$(dirname "$0")"
W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
g++ -O3 code/potentials.cpp -o "$W/potentials"
P="nice -n 10 $W/potentials"
while read -r b d p q; do $P 1 $b $d cert $p $q; done > "$W/16" <<'T'
12 16 28 100000
14 16 24 10000000
16 16 49 1000
18 16 118 100000000
20 16 52 100000
24 16 36 1000
26 16 80 1000000000
28 16 98 1000000
30 16 46 100000000
32 16 282 10000
34 16 66 1000000000
36 16 116 1000000
38 16 54 100000000
40 16 23 1000
42 16 110 10000000000
44 16 102 1000000
46 16 34 100000000
T
diff expected/even16.expected "$W/16"
if [ -n "$FULL" ]; then
  { while read -r b d p q; do $P 1 $b $d cert $p $q; done <<'T'
2 21 168 100000
4 20 82 100000
6 20 66 10000000
8 20 712 10000
10 20 130 1000000000
22 20 36 1000000000
T
    for c in "8 20" "24 20" "8 22" "24 22"; do set -- $c; $P 1 $1 $2 mean; done; } > "$W/20"
  diff expected/even20.expected "$W/20"
fi
echo "passage-complete: the bounds for {1,b}, b even, are certified${FULL:+ (full)}"
