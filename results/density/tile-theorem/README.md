# tile-theorem

Statement and proof: `NOTE.md`. Faithfulness table: `FAITHFULNESS.md`. This is a **conditional criterion** (it needs F_j = o(1.49992^j),
which is not proved), not a proof of Keane's conjecture.

## Quick check (`./check.sh`, about 1 minute, under 300 MB)
* `code/brute.py`: brute force over all types of depth ≤ 14 in exact arithmetic; identity f_n(t) = 1 + (1/3)Σδ(u_j)/1.5^j, the recursion for C_{n+1},
  monotonicity of C_n; compares with `expected/brute.log`.
* `code/tiles.c` with a 2^24-entry table and three extension levels: exact C_n for n ≤ 27; compares with `expected/tiles_k24_m3.txt`.
* `code/delta2.c` likewise: exact F_j for j ≤ 27; compares with `expected/delta2_k24_m3.txt`.

## Full computation (logged in `expected/full-run/`)
    gcc -O3 -march=native -fopenmp code/tiles.c  -o tiles  -lm && ./tiles 28 6 1     # C_n for n <= 34 (the logged run was stopped after n = 33)
    gcc -O3 -march=native -fopenmp code/delta2.c -o delta2 -lm && ./delta2 27 3       # F_j for j <= 30
`tiles 28 6` needs a 4 GB table and about 2.5 CPU-hours up to n = 33 (n = 33 alone about 65 minutes); `delta2 27 3` takes about 6 minutes.
`expected/full-run/tiles_depth0-33.txt` has columns: n, max length, C_n, argmax type, (max for a = 1 or "-"), min length over a = 2 types, min/1.5^n, argmin
type, log₂ change; `expected/full-run/delta_F_j0-30.txt` has j, F_j, min δ, F_j/1.5^j, F_j^{1/j}. Types are printed as `a:γ_0γ_1…`.
(Where two types tie for the maximum, the printed argmax can differ between runs; lengths and C_n do not.)
