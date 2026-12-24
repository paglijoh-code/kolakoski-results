#!/usr/bin/env bash
# Rerun the computations of NOTE.md and compare with the stored outputs.
# Needs Python 3 (standard library only), a C++ compiler (g++) and a C compiler (gcc, or g++). About two minutes;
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
#   collisions.cpp, collisions_18k.py       the remarks after Corollary 8.1 (Appendix G)
#   exact_forks.cpp, exact_forks_reversal.cpp   the table of Remark 8.2, here for t <= 9 and t = 5..9 (Appendix G; t = 10..15 is not rerun, also not with --full)
#   bispecial_tree.c, bispecial_range.py    Proposition 10.3; lists of 18 generations here, arithmetic also with 22 (Appendix G)
#   closed_ray_sets.cpp, closed_ray_sets.py Theorem 26(d), second proof, and Remark 11.2(d), here with bounds 400 and 100 (Appendix G)
#   adjacent_rows.cpp, adjacent_rows_hash.cpp   Remark 13.2, here with word length 100 (Appendix G)
# Run "./check.sh --full" to add n = 8 (about one minute on 4 cores; uses OpenMP if available) and
# the search of Theorem 26(d) with bound 24 (about eleven minutes; this is the run behind the first proof of Theorem 26(d)),
# and the runs behind Proposition 10.3 (22 generations), Theorem 26(d) (bound 1267) and Remark 13.2 (length 300), about twenty minutes.
# The certificates of density-bound and the table of tile-theorem used in Proposition 10.3 are not rerun here.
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
echo "9d7f1c05c1ee49205ef153b79f1f6e2d3d4322b1abbe6d6f662ab91b772f12c7  code/collisions.cpp" | sha256sum -c -
echo "4fdaf3ce4915217fb3440c7d06575350eb5b54dd25247eae21790c4b9064c285  code/collisions_18k.py" | sha256sum -c -
echo "4de51037d17f352da6e6c6cfa7c24224f39b3c161315ebdf2ded2e3fe65aca96  code/exact_forks.cpp" | sha256sum -c -
echo "0eb9e2c9246ffca94be91f0a119998bc5e69f8522882418fd05c96d6b4ef9967  code/exact_forks_reversal.cpp" | sha256sum -c -
echo "13004cfaeb59cc3e753f6bed3488436bec7d285a2418ba39ff74e28b955f00cf  code/bispecial_tree.c" | sha256sum -c -
echo "13a6866c645f9c2f7d21673df49f75c682c9d805067d0ff656d17d483805999d  code/bispecial_range.py" | sha256sum -c -
echo "e523a397dbd2b381f98946cf02e511c8286d6cb322bad7a166bd6c1864d1ad9c  code/closed_ray_sets.cpp" | sha256sum -c -
echo "6baa08f2bf174880241f77444c6bef713c9a44c19ed1ed523d2090cd78952911  code/closed_ray_sets.py" | sha256sum -c -
echo "595781db88cf1ce7f40354f52402d933f3d8eebd0b51be0ea06891a6dd3679af  code/adjacent_rows.cpp" | sha256sum -c -
echo "44db762f9f04f3b4ec8e3a30a674443a0ff1a8ad466e739c8b4e66e356fb8241  code/adjacent_rows_hash.cpp" | sha256sum -c -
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
g++ -O2 code/collisions.cpp -o "$tmp/collisions"
"$tmp/collisions" 8 | diff expected/collisions.expected -
python3 -I code/collisions_18k.py | diff expected/collisions_18k.expected -
g++ -O3 -std=c++17 code/exact_forks.cpp -o "$tmp/exact_forks"
awk '$2 <= 9' expected/exact_forks.expected > "$tmp/exact_forks_9"
for t in 1 2 3 4 5 6 7 8 9; do "$tmp/exact_forks" "$t" 2>/dev/null; done | diff "$tmp/exact_forks_9" -
g++ -O3 -std=c++17 code/exact_forks_reversal.cpp -o "$tmp/exact_forks_reversal"
for t in 5 6 7 8 9; do "$tmp/exact_forks_reversal" "$t" 2>/dev/null; done > "$tmp/exact_forks_reversal_9"
awk '$2 <= 9' expected/exact_forks_reversal.expected | diff - "$tmp/exact_forks_reversal_9"
awk '$2 >= 5' "$tmp/exact_forks_9" | diff - "$tmp/exact_forks_reversal_9"
gcc -O2 code/bispecial_tree.c -o "$tmp/bispecial_tree" 2>/dev/null || g++ -O2 -fpermissive -w -x c++ code/bispecial_tree.c -o "$tmp/bispecial_tree"
"$tmp/bispecial_tree" 18 | diff expected/bispecial_tree_18.expected -
{ python3 -I code/bispecial_range.py < expected/bispecial_tree_18.expected; python3 -I code/bispecial_range.py < expected/bispecial_tree_22.expected; } | diff expected/bispecial_range.expected -
g++ -O2 code/closed_ray_sets.cpp -o "$tmp/closed_ray_sets"
{ "$tmp/closed_ray_sets" U 400; "$tmp/closed_ray_sets" R 400; } | diff expected/closed_ray_sets_400.expected -
python3 -I code/closed_ray_sets.py 100 | diff expected/closed_ray_sets_small.expected -
g++ -O2 code/adjacent_rows.cpp -o "$tmp/adjacent_rows"
g++ -O2 code/adjacent_rows_hash.cpp -o "$tmp/adjacent_rows_hash"
"$tmp/adjacent_rows" 100 | diff expected/adjacent_rows_100.expected -
"$tmp/adjacent_rows_hash" 100 | diff expected/adjacent_rows_hash_100.expected -
if [ "${1:-}" = "--full" ]; then
  "$tmp/bispecial_tree" 22 | diff expected/bispecial_tree_22.expected -
  { "$tmp/closed_ray_sets" U 1267; "$tmp/closed_ray_sets" R 1267; } | diff expected/closed_ray_sets_1267.expected -
  "$tmp/adjacent_rows" 300 | diff expected/adjacent_rows_300.expected -
  "$tmp/adjacent_rows_hash" 300 | diff expected/adjacent_rows_hash_300.expected -
  "$tmp/dnr2" 8 256 | diff expected/phase_visits_n8.expected -
  "$tmp/orbitbound" 24 | diff expected/orbitbound_S24.expected -
fi
echo "dekking-zero-one: all checks passed"
