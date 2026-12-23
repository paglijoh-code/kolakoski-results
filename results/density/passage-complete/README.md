# density/passage-complete

`NOTE.md`: the search behind `../density-bound` (the passage test) and the maximal cycle ratios of Chvátal and Nilsson have the same limit, the true worst-case letter imbalance β\* of long smooth words. All alphabets {a,b}, a < b.

- **Theorem 1.** At every fixed number of levels the test closes for every β above the true constant and for no β below it. The cycle ratios decrease to the same constant. With several counted rows the constant depends on the number of rows and may depend on the sign.
- **Corollary 2.** Smooth words are uniformly balanced if and only if the test with one level closes for every β > 0, and if and only if the cycle ratios tend to 0.
- **Proposition 3.** What is known when β equals the constant.
- **Proposition 4.** Over {1,3} the constant is (3−√5)/2. That a smooth sequence attains it was known (Brlek, Jamet and Paquin; Cassaigne and Henry). The note adds the upper bound over all smooth sequences. This answers the question on sup F in Problem 1 of arXiv:2604.11387, not the other parts of that problem.

**Not claimed:** any new bound for the Kolakoski sequence K; that β\* = 0 over {1,2}; any speed. The test for K bounds a constant of all smooth words, which may be larger than that of K.

All proofs are by hand. `./check.sh` (a few seconds, Python 3, standard library) tests the lemmas on small cases and computes the table of §5. If the program of `../density-bound` and g++ are there, it also reruns the six counts of §6 (about 20 seconds, one core).

Files: `code/machine.py` (machine, exact cycle ratios, test), `code/check.py`, `expected/`.
