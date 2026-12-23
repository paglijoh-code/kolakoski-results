# discrepancy/mean-square

`NOTE.md`, version 2.1, proves that the mean square of the Kolakoski discrepancy h(n) = #2 − #1 is unbounded. With V_Y the variance of h(n) for n uniform in {0, …, Y−1}, the average of V_Y over Y ≤ N with weights 1/Y is at least log₂log₂N / 30000 for every N ≥ 2, and max_{Y≤N} V_Y ≥ log₂log₂N / 15000. Lengths Y with large V_Y occur in every window [X, X·2^{(log₂X)^δ}] with X ≥ 17, and for every B the lengths with V_Y ≥ B have positive lower logarithmic density.

Section 7 (new in version 2) proves the same bound along any aligned tower: rows of smooth words over {1,2}, each row being the sequence of run lengths of the next, with a free choice of the first letter of every row. If the rows repeat with period p, the weighted average of the largest of the p variances is at least log₂log₂N / 30000. K is the case p = 1 with first letter 1. Version 2.1 states a corollary: if H consecutive rows of run lengths of a smooth word all have range at most B, then H < 2^{3612B²}.

Not claimed: a growing bound for V_N at every single N; for p > 1, a growing bound for one fixed row; that most sites have large |h|; anything about the density of 2s.

`check.sh` (about 15 seconds, standard-library Python 3) runs two programs. `code/check.py` re-evaluates the main constants of the proof and tests the elementary inequalities on a prefix of K. `code/towers_check.py` tests the facts used in Section 7 on small towers. No proof step rests on either.
