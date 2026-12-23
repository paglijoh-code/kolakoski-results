# structure/balanced-hull

Let K be the Kolakoski sequence. If K omits a smooth word, its two-sided hull X_K may have infinitely many minimal subsystems, and this can happen in two ways. `NOTE.md` (version 2) proves necessary conditions for one of them, if 2 has the uniform frequency 1/2 in K, and a sufficient condition for the other. Version 2 adds an example and a linear programme, both as controls.

**The theorems are statements about objects that may not exist.** It is not known whether K omits a smooth word, or whether the letter 2 has a density or a uniform frequency in K. Nothing unconditional follows for Dekking's conjecture (K contains every smooth word) or for the density of 2s.

- **Equal masses (Theorem 1).** Suppose that 2 has the uniform frequency 1/2 in K and that K omits a smooth word. Then each minimal subsystem of X_K can be cut, for all a, b ≥ 0, into 2^a·3^b closed and open pieces that have exactly the same mass under every shift-invariant probability on it. This gives no eigenvalue.
- **Long memory (Theorem 2).** In the same situation take minimal subsystems, each the set of run-length sequences of the next. Where the letters of the runs are determined by the run lengths, the radius needed to read them, at step j, is not O(d^j) for any d < 3/2.
- **For K (Corollary 3).** So if 2 has the uniform frequency 1/2 and one minimal subsystem lacks such a partition, or one chain has shorter radii, then K contains every smooth word. All these conditions are open.
- **A fast locked cycle leaves (Proposition 4).** Suppose only that 2 has a frequency φ in the prefixes of K. If p minimal subsystems form a cycle under taking run lengths, none is invariant under exchange of the letters, and the product of their mean letters is larger than (1+φ)^p, then the image of one of them under this exchange is also in X_K, and X_K has infinitely many minimal subsystems. An open statement, (Slow), asks whether this case can be excluded for p = 1 at density 1/2.
- **An example (Example 5).** Chains above the Thue–Morse shift have exact balance and only locked steps, with any prescribed finite number of derivatives over {1, 2}. So these properties alone cannot give a contradiction. They are not chains in the hull of K: each member has only finitely many derivatives over {1, 2}, has the masses 3^{−b} only up to some b, and no smooth word is missing from all late members. Whether their balance is uniform is not known.
- **A linear programme (Proposition 6).** A smooth word is missing from some law of mean letter 3/2 that is fixed under taking run lengths if and only if a finite linear programme is solvable for every number J of steps. No single J serves for all words. For K this gives nothing new.

Theorems 1 and 2 hold for every closed set of smooth sequences, other than the set of all of them, that is invariant under the shift, equals the set of its run-length sequences, and has the mean letter 3/2 under every invariant probability.

Sister notes: `structure/finitely-many-subsystems` (the two ways), `structure/limit-laws` (how much of K one minimal subsystem can fill).

`check.sh` (a few seconds, standard-library Python 3) tests the formulas on finite models, the example for small n, and certificates of the linear programme for seven short words. No proof rests on it, and no proof uses a computation.

Prior art is in Section 6 of the note, which also says what is new.
