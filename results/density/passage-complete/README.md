# density/passage-complete

`NOTE.md` (version 1.1): the search behind `../density-bound` (the passage test) and the maximal cycle ratios of Chvátal and Nilsson have the same limit, the true worst-case letter imbalance β\* of long smooth words. All alphabets {a,b}, a < b.

- **Theorem 1.** At every fixed number of levels the test closes for every β above the true constant and for no β below it. The cycle ratios decrease to the same constant. With several counted rows the constant depends on the number of rows and may depend on the sign.
- **Corollary 2.** Smooth words are uniformly balanced if and only if the test with one level closes for every β > 0, and if and only if the cycle ratios tend to 0.
- **Proposition 3.** What is known when β equals the constant.
- **Proposition 4.** Over {1,3} the constant is (3−√5)/2. That a smooth sequence attains it was known (Brlek, Jamet and Paquin; Cassaigne and Henry). The note adds the upper bound over all smooth sequences. This answers the question on sup F in Problem 1 of arXiv:2604.11387, not the other parts of that problem.
- **Proposition 5 (computer-assisted).** Bounds for the share of the letters in long smooth words over {1,b}, for all even b ≤ 46: for example 1/2 ± 3.3·10⁻⁶ over {1,6} and 1/2 ± 1.8·10⁻⁸ over {1,22}. If 8 divides b, the shares really can differ from 1/2, and the bounds are near the known examples. "Long" means very long: the error term is C/length with a huge C, and over {1,6} it is as small as the bound only from about 7.5·10¹⁶ letters on.

**Not claimed:** any new bound for the Kolakoski sequence K; that β\* = 0 over {1,2}; any speed. The test for K bounds a constant of all smooth words, which may be larger than that of K.

All proofs but that of Proposition 5 are by hand. `./check.sh` (a few seconds, Python 3, standard library) tests the lemmas on small cases and computes the table of §5. If the program of `../density-bound` and g++ are there, it also reruns the six counts of §6 (about 20 seconds, one core). With g++ it calls `check-even.sh`, which certifies the bounds of Proposition 5 that use 16 levels (a few seconds). `./check.sh --full` adds the bounds for 20 and 21 levels and the means in the last remark of §5 (under a minute, up to 700 MB).

Files: `code/machine.py` (machine, exact cycle ratios, test), `code/check.py`, `code/potentials.cpp` (Proposition 5), `expected/`.
