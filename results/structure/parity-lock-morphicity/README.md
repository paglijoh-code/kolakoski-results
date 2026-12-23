# structure/parity-lock-morphicity

`NOTE.md`: Theorem A (equivalence of the parity lock with morphicity), Theorem B (p(n) ≥ 8n − O(1), computer-assisted) and Appendix A (consequences of a lock: complexity O(n log n), irrational density), and §6 Theorem C (v2, computer-assisted: any lock has length ≥ 22,701,074; column counts). Version 3 adds §7, Theorem D: if K is not morphic, then p(n) > n log₂n − 2.028n for every n ≥ 1, and p(n) ≥ 2.46·n ln n for large n. Version 4 adds Appendix B, Theorem E: if some tail of K is Toeplitz (built by periodic filling), then K is morphic. Version 5 adds Appendix C, a restatement of Theorem A that brings no progress on whether K is morphic: K is morphic if and only if the iterated sums n, P(n), P(P(n)), … are linearly dependent (Theorem F), and what an approximate relation would force (Theorem G).

`check.sh` (about 20 seconds): `code/check.py` prints the lifting tables (compare `expected/check.expected`); `code/relations.py` checks the relations and controls of Appendix C (also for words over {1,3} and {1,8}) and the independence mod 2 used in Corollary F1(a) (compare `expected/relations.expected`); `code/trace.cpp` runs the exhaustive trace search of Lemma 7 (compare `expected/trace.expected`).

The independent re-implementation of Lemma 7 by the referee (numpy, 55 s) is not included; the search is exhaustive and the program is the one in `code/`.

`lock/check-lock.sh` (about 15 minutes, about 2.5 GB) checks Theorem C and the column counts with two independent sets of programs.

Prior art: see the note's header, §6 and the references.
