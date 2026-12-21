#!/usr/bin/env bash
# Rerun the computations of NOTE.md and compare with the stored outputs.
# Needs Python 3 (standard library only), a C++ compiler (g++) and a C compiler (gcc, or g++). About one and a half minutes;
# the search uses about 400 MB of memory.
#   prove_parity.py          the graph identities (14) behind Theorem 3 (a proof step; Section 7)
#   single_double_verify.py  the certificate checker of Section 2.3, on an example certificate
#   avoidance_scan.py        the avoidance pullbacks of Appendix B (not a proof step of any theorem)
#   dnr2.cpp                 the phase-visit counts F_n(2^n) of Appendix C, n = 3..7 (not a proof step)
#   rays_and_towers.py       the ray and tower identities of Section 10 (Appendix D; not a proof step)
#   near_symmetry.py         the tables behind Theorem 18 and the pairings of Theorem 20 (Appendix D; not a proof step)
#   dimension_checks.py      the identities and constants of Sections 11.1, 11.5 and 11.7 (Appendix E; not a proof step)
#   crossing_parity.py       Lemma 11.1, the identities of Theorem 26 and a brute-force check of 26(d) up to 12 rays (Appendix E)
#   orbitbound.c             Theorem 26(d), the exact search, here with bound 20 (Appendix E; needs a C compiler)
#   graph_encoding.py        Lemma 9.9: prefix isometries and the prefix-tree encoding (Appendix F; not a proof step)
#   reflection_filter.py     the reflection-shift table of Theorem 31(c), m <= 8 (Appendix F; not a proof step)
# Run "./check.sh --full" to add n = 8 (about one minute on 4 cores; uses OpenMP if available) and
# the search of Theorem 26(d) with bound 24 (about eleven minutes; this is the run behind Theorem 26(d)).
set -euo pipefail
cd "$(dirname "$0")"
echo "8f38f92248321963bb8acad0e8693160f809dea9cc2ea4de718970cbe43222a6  code/prove_parity.py" | sha256sum -c -
echo "1d28ce1a5685638b861c6e89650c149458a8f356d98626ffa9075768b96508d1  code/single_double_verify.py" | sha256sum -c -
echo "df33c87b19f5d8cf1d05c563d5e112c1d45a9d28f2f1811cb7bd80537f169e45  code/dnr2.cpp" | sha256sum -c -
echo "a5f6fcf502980683702784b853f0c15b55784abc77ab3824ab24259363e3ed2a  code/rays_and_towers.py" | sha256sum -c -
echo "38bb8e85e12f67c7f603d3a0bfee88dac49b3723574a4ef550998c9e0053566d  code/near_symmetry.py" | sha256sum -c -
echo "b1070a3f430e75a9c62c4f27c12e529e5eb2cf234ece007575c12fe934c1c33d  code/dimension_checks.py" | sha256sum -c -
echo "39eeea5bdec845327d58d2e92586f49fc430294461aeb03f1a2eecb3bb0c066b  code/crossing_parity.py" | sha256sum -c -
echo "d9964486e945879a7dd4db63e9962f1e00687032ce2b3d7211a77e785e61204b  code/orbitbound.c" | sha256sum -c -
echo "172a9ebbfd2b2c37f5c51cdd67daf0ac15833883509d7e3b5f14aa2da0fb75d8  code/graph_encoding.py" | sha256sum -c -
echo "562b1ebc5eae01ff86c30681a689b05c74c4130a3fbf13161a02ada46ff0e9d5  code/reflection_filter.py" | sha256sum -c -
python3 -I code/prove_parity.py | diff expected/prove_parity.expected -
python3 -I code/single_double_verify.py < code/example_certificate_M2_H16.json | diff expected/single_double_verify.expected -
python3 -I code/avoidance_scan.py 26 8 | diff expected/avoidance_scan.expected -
python3 -I code/rays_and_towers.py | diff expected/rays_and_towers.expected -
python3 -I code/near_symmetry.py | diff expected/near_symmetry.expected -
python3 -I code/dimension_checks.py | diff expected/dimension_checks.expected -
python3 -I code/crossing_parity.py | diff expected/crossing_parity.expected -
python3 -I code/graph_encoding.py | diff expected/graph_encoding.expected -
python3 -I code/reflection_filter.py | diff expected/reflection_filter.expected -
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
g++ -O3 -fopenmp code/dnr2.cpp -o "$tmp/dnr2" 2>/dev/null || g++ -O3 -Wno-unknown-pragmas code/dnr2.cpp -o "$tmp/dnr2"
{ "$tmp/dnr2" 3 8; "$tmp/dnr2" 4 16; "$tmp/dnr2" 5 32; "$tmp/dnr2" 6 64; "$tmp/dnr2" 7 128; } | diff expected/phase_visits.expected -
gcc -O2 code/orbitbound.c -o "$tmp/orbitbound" 2>/dev/null || g++ -O2 -x c code/orbitbound.c -o "$tmp/orbitbound"
"$tmp/orbitbound" 20 | diff expected/orbitbound_S20.expected -
if [ "${1:-}" = "--full" ]; then
  "$tmp/dnr2" 8 256 | diff expected/phase_visits_n8.expected -
  "$tmp/orbitbound" 24 | diff expected/orbitbound_S24.expected -
fi
echo "dekking-zero-one: all checks passed"
