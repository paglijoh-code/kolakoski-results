# structure/finitely-many-subsystems

Let K be the Kolakoski sequence. `NOTE.md` (version 1) asks what follows if the two-sided hull of K has only finitely many minimal subsystems.

**It is not known whether this is so. The other hypotheses below are open too.** Nothing is decided about Dekking's conjecture (K contains every smooth word), and nothing follows for the density of 2s.

- **What "finitely many" means (Proposition 1).** The space X of all two-sided smooth sequences is minimal or has infinitely many minimal subsystems. This needs no hypothesis. If the hull of K has finitely many, then K is morphic, or the hull is X and X is minimal, or some minimal subsystems form a mixed cycle under taking run lengths: some of them, but fewer than half, are invariant under exchange of the letters. No mixed cycle is known.
- **Frequencies (Theorem 2).** Suppose that there are finitely many minimal subsystems, that every word has a frequency in K, and that the number of 2s among the first M letters is φM + O(M^{0.9997}) for some φ. Then there is exactly one minimal subsystem, and K is morphic or contains every smooth word. The exponent is computer-assisted; O(M^{0.563}) needs no computation.
- **Comparison at cuts (Theorem 3).** Suppose that there are finitely many minimal subsystems, and that a letter 2 expands to comparable lengths on the two sides of every late cut of K, at all heights. Then every shift-invariant probability on the hull lives on the minimal subsystems. The words of a fixed large length from one minimal subsystem start at a set of cuts that has a density if and only if there is no other minimal subsystem. In that case K is morphic or contains every smooth word.
- **Complexity of one cycle (Theorem 4).** If p minimal subsystems form a cycle and f ≥ 1 of them are invariant under exchange of the letters, all p have the same complexity exponent 1 + a, with a·log(4/3) ≤ (f/p)·log 2 ≤ a·log(5/3), and at least c·n^{1+a} factors of length n. No such cycle is known, except X itself if X is minimal.
- **Complexity of K (Corollary 5).** If there are finitely many minimal subsystems and K is not morphic, one of them has at least c·n^{1+d_K} factors of length n, where 1 + d_K > 1 is the complexity exponent of K. The number of factors of K and the number of those with positive upper Banach density have the same order. If K is morphic, d_K = 0.

Three sister notes: `structure/omission-markers` (at most two minimal subsystems, or at most five if K is recurrent, without the other hypotheses), `structure/complexity-exponent` (existence of the exponent, for any number of minimal subsystems), and `structure/local-comparison` (equivalent forms of the comparison at cuts).

`check.sh` (under a minute, standard-library Python 3) tests the lemmas on small cases. No proof rests on it. Computer-assisted are the exponent 0.9997, through the note `density/block-discrepancy`, and a remark on the size of d_K.

Prior art: the case of a uniformly recurrent K (Cassaigne–Henry, arXiv:2603.10733); invariant probabilities of non-primitive tiling substitutions (Cortez–Solomyak, arXiv:1007.1686). Section 7 of the note says what is new.
