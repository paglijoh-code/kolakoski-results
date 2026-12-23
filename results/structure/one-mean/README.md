# structure/one-mean

`NOTE.md`: limit laws of the Kolakoski sequence K and the density of its 2s, under the condition Σe_m² < ∞. Here e_m is the largest difference between the biases (#2−#1)/length of the two halves when a pair 22 is expanded m+1 times.

- Theorem 2(a): under this condition, almost all ergodic components of a limit law of prefixes, or of single rows, of K have the same mean letter. It may depend on the limit law.
- Theorem 2(c): under this condition, the letter 2 has density 1/2 in K if and only if almost all components of all these laws have mean letter 3/2, and if and only if the biases of the rows of K tend to 0.
- Theorem 1: the estimate behind it, for every tile of a letter 2, with explicit constants and no hypothesis.
- Theorem 3: the same for weak limits of ergodic laws on all two-sided smooth sequences.
- Proposition 4: a model that shows which facts alone do not suffice under a weaker condition.
- Theorem 5: if e_m = O(1/m), the bias of the tile of height k around a uniform site differs from that of the whole tile by t or more only with probability exponentially small in k. If e_m = o(1/m) and 0 < t < 2/3, the exact exponential rate over all tiles.
- Corollary 6: under these rates, a share of complementary tiles in the rows of K that is not exponentially small gives density 1/2. Such a share is not known.

**Σe_m² < ∞ is not proved,** nor are the rates in Theorem 5; it is not known that e_m → 0. No density follows. Theorem 2(c) is an equivalent form of the density question, and only under this condition. Nothing follows for Dekking's conjecture.

`./check.sh` (a few seconds, Python 3, standard library) tests the identities and inequalities on finite cases. No proof depends on it, and it does not test the conditions on e_m. One remark (8.1) is computer-assisted, through `../../density/density-bound`.

Companions: `../local-comparison` (the constants e_m and what a summable e_m gives), `../cut-averages` (another consequence of Σe_m² < ∞), `../colour-entropy` (Proposition 8 there has Theorem 3 under stronger conditions).
