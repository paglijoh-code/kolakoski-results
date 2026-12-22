# structure/limit-laws

Let K be the Kolakoski sequence. `NOTE.md` (version 1) studies the *limit laws* of K: choose a cut of a long prefix at random, or first a level of the self-reading of K and then a cut in it, and let the length grow.

**It is not known whether K has a limit law with finitely many ergodic components, whether its hull has finitely many minimal subsystems, or whether the letter 2 has a density in K.** Nothing is decided about Dekking's conjecture (K contains every smooth word), and nothing follows for the density of 2s.

- **Shares (Theorem 1).** A minimal subsystem of the hull that never returns to itself under taking run lengths has mass at most 2/5 in every limit over prefixes and at most 1/9 in every average over levels. With a computer-assisted input: 0.33337 and 1/20000. If the letter 2 has the density 1/2, the first bound is 1/3 without a computation. Proposition 2 gives mass 0 for averages over levels, under an open condition on lengths.
- **Finitely many components (Theorem 3).** If a limit law of K has finitely many ergodic components, then one of them is Dekking's measure and K contains every smooth word, or the components run into cycles of laws of which at least every second one has the eigenvalue −1. The second case is not excluded.
- **Laws on a cycle (Theorem 4, Corollary 5).** If minimal subsystems form a cycle under taking run lengths, and one of them is invariant under exchange of the letters, then each has exactly one ergodic invariant law or each has infinitely many. A condition on one such member can replace the condition on all words in Theorem 2 of the note `structure/finitely-many-subsystems`. If K is not morphic, it is not a weaker condition.
- **A density with a rate (Proposition 6).** Finitely many minimal subsystems, the density 1/2 of the letter 2 with the error O(M^{0.9999}), and a member of a cycle with finitely many ergodic laws together imply that K contains every smooth word. The exponent is computer-assisted; O(M^{0.864}) needs no computation.

Sister notes: `structure/finitely-many-subsystems`, `structure/smooth-hull`, `entropy/information-gap`.

`check.sh` (a few seconds, standard-library Python 3) tests formulas and constants on small cases. No proof rests on it.

Prior art is in Section 6 of the note, which also says what is new.
