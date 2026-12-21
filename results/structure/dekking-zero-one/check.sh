#!/usr/bin/env bash
# Rerun the computations of NOTE.md and compare with the stored outputs.
# Needs Python 3 (standard library only) and a C++ compiler (g++). About one minute.
#   prove_parity.py          the graph identities (14) behind Theorem 3 (a proof step; Section 7)
#   single_double_verify.py  the certificate checker of Section 2.3, on an example certificate
#   avoidance_scan.py        the avoidance pullbacks of Appendix B (not a proof step of any theorem)
#   dnr2.cpp                 the phase-visit counts F_n(2^n) of Appendix C, n = 3..7 (not a proof step)
#   rays_and_towers.py       the ray and tower identities of Section 10 (Appendix D; not a proof step)
#   near_symmetry.py         the tables behind Theorem 18 and the pairings of Theorem 20 (Appendix D; not a proof step)
# Run "./check.sh --full" to add n = 8 (about one minute on 4 cores; uses OpenMP if available).
set -euo pipefail
cd "$(dirname "$0")"
echo "8f38f92248321963bb8acad0e8693160f809dea9cc2ea4de718970cbe43222a6  code/prove_parity.py" | sha256sum -c -
echo "1d28ce1a5685638b861c6e89650c149458a8f356d98626ffa9075768b96508d1  code/single_double_verify.py" | sha256sum -c -
echo "df33c87b19f5d8cf1d05c563d5e112c1d45a9d28f2f1811cb7bd80537f169e45  code/dnr2.cpp" | sha256sum -c -
echo "a5f6fcf502980683702784b853f0c15b55784abc77ab3824ab24259363e3ed2a  code/rays_and_towers.py" | sha256sum -c -
echo "38bb8e85e12f67c7f603d3a0bfee88dac49b3723574a4ef550998c9e0053566d  code/near_symmetry.py" | sha256sum -c -
python3 -I code/prove_parity.py | diff expected/prove_parity.expected -
python3 -I code/single_double_verify.py < code/example_certificate_M2_H16.json | diff expected/single_double_verify.expected -
python3 -I code/avoidance_scan.py 26 8 | diff expected/avoidance_scan.expected -
python3 -I code/rays_and_towers.py | diff expected/rays_and_towers.expected -
python3 -I code/near_symmetry.py | diff expected/near_symmetry.expected -
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
g++ -O3 -fopenmp code/dnr2.cpp -o "$tmp/dnr2" 2>/dev/null || g++ -O3 -Wno-unknown-pragmas code/dnr2.cpp -o "$tmp/dnr2"
{ "$tmp/dnr2" 3 8; "$tmp/dnr2" 4 16; "$tmp/dnr2" 5 32; "$tmp/dnr2" 6 64; "$tmp/dnr2" 7 128; } | diff expected/phase_visits.expected -
if [ "${1:-}" = "--full" ]; then
  "$tmp/dnr2" 8 256 | diff expected/phase_visits_n8.expected -
fi
echo "dekking-zero-one: all checks passed"
