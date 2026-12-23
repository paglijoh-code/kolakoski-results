# structure/limit-laws

Let K be the Kolakoski sequence. `NOTE.md` (version 2) studies the *limit laws* of K: choose a cut of a long prefix at random, or first a level of the self-reading of K and then a cut in it, and let the length grow.

**It is not known whether K has a limit law with finitely many ergodic components, whether its hull has finitely many minimal subsystems, whether K omits a smooth word, or whether the letter 2 has a density or a uniform frequency in K.** Nothing unconditional follows for Dekking's conjecture (K contains every smooth word) or for the density of 2s. Most results are necessary conditions on objects that may not exist.

- **Shares (Theorem 1).** A minimal subsystem of the hull that never returns to itself under taking run lengths has mass at most 5/14 in every limit over prefixes and at most 1/27 in every average over levels. With a computer-assisted input: 0.33337 and 1/20000. If the letter 2 has the density 1/2, the first bound is 1/3 without a computation. Proposition 2 gives mass 0 for averages over levels, under an open condition on lengths.
- **Finitely many components (Theorem 3).** If a limit law of K has finitely many ergodic components, then one of them is Dekking's measure and K contains every smooth word, or the components run into cycles of laws of which at least every second one has the eigenvalue −1. The second case is not excluded.
- **Laws on a cycle (Theorem 4, Corollary 5).** If minimal subsystems form a cycle under taking run lengths, and one of them is invariant under exchange of the letters, then each has exactly one ergodic invariant law or each has infinitely many. A condition on one such member can replace the condition on all words in Theorem 2 of the note `structure/finitely-many-subsystems`. If K is not morphic, it is not a weaker condition.
- **A density with a rate (Proposition 6).** Finitely many minimal subsystems, the density 1/2 of the letter 2 with the error O(M^{0.9999}), and a member of a cycle with finitely many ergodic laws together imply that K contains every smooth word. The exponent is computer-assisted; O(M^{0.906}) needs no computation.
- **Products of mean letters (Theorem 7, Corollary 8, Proposition 9).** Suppose that 2 has a frequency φ in K, and that a limit law has finitely many ergodic components. Neither is known. Then the mean letters along each cycle of p components have the product (1+φ)^p. At density 1/2, a prefix limit that charges a cycle of minimal subsystems, none of them invariant under exchange of the letters, has infinitely many ergodic components, and the hull has infinitely many minimal subsystems. Proposition 9 is a version for compact families of minimal subsystems.
- **Reflected components (Theorem 10).** Suppose that K omits a smooth word, and draw two components of an average over levels independently. The second is the image of the first under exchange of the letters with at most 0.70 times the probability that it equals the first. This is new only for a law with infinitely many components, one of them of positive mass. No such law is known.

Sister notes: `structure/finitely-many-subsystems`, `structure/balanced-hull` (used in Corollary 8), `structure/smooth-hull`, `entropy/information-gap`.

`check.sh` (a few seconds, standard-library Python 3) tests formulas and constants on small cases. No proof rests on it.

Prior art is in Section 8 of the note, which also says what is new.
