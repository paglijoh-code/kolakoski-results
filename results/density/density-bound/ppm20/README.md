# The bound of 20 ppm: programs and logs

For Theorem D and Proposition 5 of [NOTE.md](../NOTE.md), §6: 0.49998 ≤ liminf q(N) ≤ limsup q(N) ≤ 0.50002.

## Quick check (about a minute; needs g++ and Python 3)

    ./check.sh

It checks the file hashes, compiles `guard.cpp`, and compares it with two separately written Python programs on 20 and 4 small cases. It recomputes the two starting cuts by
counting letters. It reads the logs of the full runs: every state covered exactly once, sums right, no word at the cap. **It does not repeat the full search.**

## The full search

About 55 minutes for each sign on four threads, and 12 GiB of memory while the table is built:

    mkdir -p lab/bin
    g++ -O3 -std=c++20 -fopenmp -march=native lab/guard.cpp -o lab/bin/guard
    bash lab/production.sh

`production.sh` overwrites the two logs in `evidence/`. Run it in a copy of this folder. A run counts only if the program ends without an error, the last line has `unresolved=0` and `EXHAUSTED`,
and the 128 parts cover 0 to 131072 without a gap; `python3 lab/check_run.py` tests the log for this. A run over a part of the range ends with `PARTIAL` and exit code 0, and proves nothing alone.

To repeat the second program on one part for each sign (about 16 GiB, some minutes):

    g++ -O3 -std=c++20 -fopenmp -march=native lab/crosscheck.cpp -o lab/bin/crosscheck
    python3 lab/check_run.py --replay

## Files

* `lab/guard.cpp`: the search. This is the file that made the runs, unchanged. Its hash is also in `evidence/build.sha256`, with the hash of the compiled program.
* `lab/crosscheck.cpp`: includes `guard.cpp` for its table, recomputes every table entry from literal expansions, and searches parts with another smoothness test and another order. So it is not a fully separate program.
* `lab/audit_small.py`: small cases from the definitions, starting before the past instead of reading backwards. `lab/small.py`: small cases from the pseudocode in the paper.
* `lab/check_seed.py`: the starting cuts 6 and 8, without the machine. `lab/check_run.py`: reads the logs.
* `evidence/full1.log`, `full-1.log`: the full runs for σ = 1 and σ = −1 (26 December 2026). `replay1.log`, `replay-1.log`: one part of each, by the second program. `seed.log`, `audit_small.log`, `small.log`, `summary.json`: outputs of the checks.
* `evidence/lean-counts.tsv`: the live words counted in each of the 512 pieces of the formal proof (A: σ = 1, B: σ = −1). These counts include the words v with at most 5 letters. `short1.log`, `short-1.log`: the number of those short words, from `guard 29 29 25000 1 0 6 5 0 131072 131072` and the same with −1. The cap is 5 there, so `CAP_REACHED` and exit code 2 are expected. The sums of the pieces minus the short words are the totals of `full1.log` and `full-1.log`.
* `SHA256SUMS`: hashes of all files above.

A separate full search, with another program, is part of the formal proof: `PpmFinal.lean` in the folder [lean](../../../../lean/README.md).
