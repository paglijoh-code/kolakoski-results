# structure/parity-lock-morphicity

`NOTE.md`: Theorem A (equivalence of the parity lock with non-morphicity), Theorem B (p(n) ≥ 8n − O(1), computer-assisted) and Appendix A (consequences of a lock: complexity O(n log n), irrational density), and §6 Theorem C (v2, computer-assisted: any lock has length ≥ 22,701,074; column counts).

`check.sh` (about 6 seconds): `code/check.py` prints the lifting tables (compare `expected/check.expected`); `code/trace.cpp` runs the exhaustive trace search of Lemma 7 (compare `expected/trace.expected`).

The independent re-implementation of Lemma 7 by the referee (numpy, 55 s) is not included; the search is exhaustive and the program is the one in `code/`.

`lock/check-lock.sh` (about 15 minutes, about 2.5 GB) checks Theorem C and the column counts with two independent sets of programs.

Prior art: see the note's header, §6 and the references.
