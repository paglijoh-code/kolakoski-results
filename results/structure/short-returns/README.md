# structure/short-returns

`NOTE.md`: two-sided smooth sequences over {1,2} (run lengths can be taken again and again without leaving the alphabet). A shift-invariant ergodic law on them is called balanced if it is invariant under exchange of the letters. It is open whether one exists. The note works out what follows if none exists.

- **Theorem 1.** Inside a typical large tile almost all sites lie in n-cells of only 2^{o(n)} types, and the parity of the number of runs 22 before a cell is almost a function of its type.
- **Theorem 2.** For all large n a smooth word of even length at most e^{γn} fixes at least the share e^{−κn} of all columns of height n, for all γ > δ and κ > 2δ. The value δ < 3.48·10⁻¹⁰ is computer-assisted (from `../dekking-zero-one`, Theorem 23).
- **Theorem 3 and Corollary 9.** Low powers of 2 in the lengths of the expansions are fatal with a fixed probability. So an explicit upper bound for the probability that 2⁹ divides almost all lengths would prove that a balanced ergodic law exists. That bound is open.
- **Proposition D and Corollary D.** The entropy inside a tile is the sum, over the levels above, of what the type of a small piece tells about the half of the cell in which it lies. So if the two halves of a cell can be told apart by a fixed amount, for infinitely many n and in the mean over the heights from n to 2n, then a balanced ergodic law exists. That is open too.
- **Proposition 12.** The identities used here, with any bound on the letter imbalance of the form c·length, cannot prove that bound.

**Not claimed:** that a balanced ergodic law exists or does not exist; anything about the density of 2s in the Kolakoski sequence K.

`./check.sh` (a few seconds, Python 3, standard library) tests the finite identities exactly on small cases: the law of a cell and the rule for equal cells, Lemma 8, Proposition 10, Theorem 3, the construction of Proposition 12, the entropy identity (5.3) on finite systems, the identity (5.6) (with floating point logarithms), and the constants of Corollary 9. No proof depends on it. It does not rerun the computations behind δ and behind the letter bound in Proposition 11.
