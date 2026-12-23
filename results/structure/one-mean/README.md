# structure/one-mean

`NOTE.md`: limit laws of the Kolakoski sequence K and the density of its 2s, under a condition (H) on the cancellation constants e_m. Here e_m is the largest difference between the biases (#2−#1)/length of the two halves when a pair 22 is expanded m+1 times.

- Theorem 2(a): under (H), almost all ergodic components of a limit law of prefixes, or of single rows, of K have the same mean letter. It may depend on the limit law.
- Theorem 2(c): under (H), the letter 2 has density 1/2 in K if and only if almost all components of all these laws have mean letter 3/2, and if and only if the biases of the rows of K tend to 0.
- Theorem 1: the estimate behind it, for every tile of a letter 2, with explicit constants and no hypothesis.
- Theorem 3: the same for weak limits of ergodic laws on all two-sided smooth sequences.
- Proposition 1: simple conditions that imply (H), for example e_m = O(m^{−α}) with α > 2/3.
- Proposition 4: a model that shows why the method stops near square-summable e_m.

**(H) is not proved.** No density follows. Theorem 2(c) is an equivalent form of the density question, and only under (H). Nothing follows for Dekking's conjecture.

`./check.sh` (a few seconds, Python 3, standard library) tests the identities and inequalities on finite cases. No proof depends on it, and it does not test (H).

Companions: `../local-comparison` (the constants e_m and what a summable e_m gives), `../cut-averages` (another consequence of Σe_m² < ∞), `../colour-entropy` (Proposition 8 there has Theorem 3 under stronger conditions).
