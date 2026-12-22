# returns/packing-ratio

`NOTE.md`: Theorem 1 (r = R almost surely), Theorem 2 (R > 4.1029, and R > 4.1101 in the remark after it), Theorem 3 (r ≥ 3.0144 on every double), Theorem 4 (exponential alternative), Theorem 5 (A > 7/2), Theorem 6 (certified deadlines), plus the table of the ratio on K up to height 71.

**Prior art not yet checked.** No literature check has been done for this result.

## Checks

`./check.sh` (about 3.5 minutes, under 1 GB): reruns every finite certificate and diffs against `expected/`. Fast subset: the K ratio is rerun to height 44 with three programs; the stored logs for heights 45–71 (`expected/ring95.log`, `expected/spine95.log`) are checked for consistency (`audit95.py`) but not recomputed. Heights 67–71 rest on one implementation (`ring95`).

Full commands for the long runs (tens of minutes, about 3 GB for the largest):

    g++ -O3 -std=c++17 code/spine95.cpp -o spine95 && ./spine95 66 18 | diff expected/spine95.log -
    g++ -O3 -std=c++17 code/ring95.cpp  -o ring95  && ./ring95 71 19 | diff expected/ring95.log -

Program map: `ratio94`, `spine94` (exact ratios on all types to height 24; literal K to height 44); `force94`, `both94` (Theorem 3 finite ingredient); `mass95` (table of Theorem 4); `relaxed95`, `verify95` (Theorem 5, three implementations); `gap95` (Theorem 6); `ring95`, `spine95` (K to height 71); `audit94.py`, `audit95.py` (exact-arithmetic audits).
