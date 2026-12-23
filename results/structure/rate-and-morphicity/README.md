# structure/rate-and-morphicity

`NOTE.md`: the density of the letter 2 in the Kolakoski sequence K, under a rate of cancellation. Let e_m be the largest difference between the biases (#2−#1)/length of the two halves when a pair 22 is expanded m+1 times.

- Theorem 1: if k·Σ_{m≥k}e_m² → 0, for example if e_m = o(1/m), then 2 has a density in K, and it is 1/2 if and only if K is not morphic.
- Corollary 2: under this rate, Dekking's conjecture (K contains every smooth word) implies density 1/2.
- Theorem 3: the same conclusion from two bounds that concern only the cuts and tiles of K.
- Theorem 4: if only e_m → 0, long intervals of a tile have the bias of the tile, and 2 has a density in K if and only if the biases of the rows of K converge.
- Proposition 5: if e_m → 0 and K is morphic, 2 has a uniform frequency in K, and it is irrational.
- Theorem 6: the estimate behind Theorem 1, for the windows of any tile, with explicit constants and no hypothesis.

**The rate is not proved;** it is not known that e_m → 0, nor whether K is morphic. So the question whether 2 has density 1/2 in K stays open, and nothing is proved on Dekking's conjecture. If Σe_m < ∞, the equivalence already follows from `../local-comparison` (Corollary 10) and `../finitely-many-subsystems` (Theorem 8); section 1.5 compares the hypotheses.

`./check.sh` (about ten seconds, Python 3, standard library) tests the identities and finite inequalities. No proof depends on it, and it does not test the hypotheses.

Companions: `../one-mean` (limit laws under Σe_m² < ∞), `../local-comparison` (the constants e_m), `../parity-lock-morphicity` (morphicity and parity locks).
