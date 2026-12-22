# discrepancy/mean-square

`NOTE.md` proves that the mean square of the Kolakoski discrepancy h(n) = #2 − #1 is unbounded. With V_Y the variance of h(n) for n uniform in {0, …, Y−1}, the average of V_Y over Y ≤ N with weights 1/Y is at least log₂log₂N / 30000 for every N ≥ 2, and max_{Y≤N} V_Y ≥ log₂log₂N / 15000. Lengths Y with large V_Y occur in every window [X, X·2^{(log₂X)^δ}], and for every B they have positive lower logarithmic density.

Not claimed: a growing bound for V_N at every single N; that most sites have large |h|; anything about the density of 2s.

`check.sh` (a few seconds, standard-library Python 3) re-evaluates the main constants of the proof and tests the elementary inequalities on a prefix of K. No proof step rests on data about K.
