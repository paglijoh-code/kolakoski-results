# returns/prefix-returns

`NOTE.md`: exact return formula and staircase theorem (Sections 1–3), the scan and the effective bound R(n) > 125,179,746·n for n > 99,667 (Section 4), ice(K) = 16/9 (Section 5), the isolation theorem (Section 6).

`./check.sh` (about 4 minutes, under 1 GB, 2 threads): reruns `control91.py`, `staircase.py`, `return_bound.cpp` (the 23-level certificate), `isolate.cpp 23 51`, `stats91.py`, the 7·10⁸-letter scan `anchor.cpp 26 700000000`, and `proof_checks.py`; diffs against `expected/`.

Not rerun by `check.sh`: the second, independent scan `cross91.cpp` (about 8·10⁹ letters; long-running). Full command:

    g++ -O3 -std=c++17 -fopenmp code/cross91.cpp -o cross91 && OMP_NUM_THREADS=4 ./cross91 | diff expected/cross91.log -

Its stored output `expected/cross91.log` agrees with `expected/anchor.log` on the final line (checked by `proof_checks.py`).
