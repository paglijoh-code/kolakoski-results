# no-affine-trend

`NOTE.md`, version 4. K leaves every line locally, at a positive proportion of starts and with one length for all slopes (Theorem A),
now with explicit constants: L = 1/δ = 2^2^2^2^(24600(M+2)) for all slopes, and a double exponential at slope 3/2 (Theorem A*, Corollary A*).
The mean of one logarithm of the increments diverges with the slope refitted for every N (Theorem B); the same holds for the number of runs and
for the counts of all words of length 2 and 3 (Theorem C4), and for the sum of the counts of 1122 and 2211 (Theorem D1). For one of these two words
alone, a bounded mean would make the parity of the index readable from the letters in a limit law of K (Theorem D2); whether this happens is open.
The counts of words of length at most 3 also have the same local excursions and diverging fitted errors in the maximum norm and in every mean of a power (Theorems C1–C3).
At slope 3/2, Theorem A is due to Liu and Liu, and so is an upper-limit form of Theorem B. The theorem of version 1, that P(n) − βn is unbounded for every
real β, is Theorem 1. Nothing is proved about the density of 2s.

Version 4 adds two conditional results for one of the words 1122, 2211 alone (Section 10A), both computer-assisted. Theorem D4: a bounded mean would give a limit
law of the letters that is not equivalent to its reversal. So if every limit law of K either does not let one read the parity from the letters, in the sense of condition (S), or is equivalent to
its reversal, the mean diverges for each of the two words. Theorem D5: it also diverges for each word alone if some later cut has the column of cut 2; there is such a cut if K is recurrent and some smooth word
does not occur in K. None of these hypotheses is proved. Section 10A, with Proposition 10.7 on the common part of a limit law and its reversal, was read by a blind AI reader, who found no gap. Proposition 9.2 and its imports were not read again.

Version 3.1 adds Theorem E (Section 12), on all smooth sequences and not only K: among H ≥ H₀(B) consecutive rows of run lengths, the rows whose
#2 − #1 exceeds B in absolute value on some factor of a bounded length have total logarithm of the largest difference above H/20. That not all rows can stay within B was known;
new are the exceptions, the bounded length and a better rate. It says nothing new about K. Two AI referees, not blind, checked it; the first proved the form stated. A blind AI reader then rebuilt the proof and found no gap.

The parts added in version 3 were each checked by an independent referee, and a further independent referee checked the merged text of version 3.

`./check.sh` (about 1.5 minutes on one core, needs python3 with sympy and numpy) reruns ten finite checks and diffs against `expected/`:
- `pisot_check.py`: exact Pisot-interval inequalities, Sturm counts, small Pisot numbers, a search of integer polynomials of degree ≤ 6;
- `window_check.py`: the window substitution on the real sequence;
- `excursions_check.py`: the least fraction of bad starts over all slopes, for K and two control words, and the code used at slope 3/2;
- `logarithm_check.py`: the expansion rule, inequalities of the stopping lemma on K, a control word, constants;
- `patterns_check.py`: the exact formulas for the word counts, and fitted errors for K and control words;
- `explicit_check.py`: the inequalities between the constants of Appendix A, the word count bound on K, the steps of Section 8.3 on the control word over {1,3}, and lower bounds for the constant of Theorem A* from the start 0;
- `runs_check.py`: the reduction of the word counts to P + bJ, the recurrence (9.2) on K, and sampled costs for K and the word over {1,3};
- `pairs_check.py`: the identities of Lemma 10.1, gaps between double pairs, the identity of Step 3 of Proposition 10.2, a form of the input [DZ, (7.1)] without tags, sampled costs, and the control run list (2211)^∞;
- `rows_check.py`: the constants of Section 12, and its code and lengths on random stacks with small parameters;
- `reversal_check.py`: the identities of Lemma 10.5 on windows of K, the estimate for the mean ratio in Lemma 10.4, and the two counting steps of Section 10A.6.

`./check.sh --inputs` also recomputes the two literature inputs (Appendix B; needs a C and a C++ compiler, about 15 s more):
`code/inputs/chvatal_machine.c` checks Chvátal's density bound on the machine of Lemma 6.3, and `code/inputs/pisot_schur.cpp` excludes Pisot numbers from [1.499, 1.501] by Schur's algorithm, with a control on [1.3, 1.6].

The checks do not prove the theorems; only the exact inequalities of Lemma 3.2 and Appendix A enter a proof.
