# structure/cut-averages

Expand a single letter 1 or 2 again and again: each letter becomes a run of that length, the runs alternate, and the first letter of each new row is free. The note [local-comparison](../local-comparison/NOTE.md) asks whether the lengths on the two sides of a cut are comparable for *all* first letters. This is open. `NOTE.md` asks how often it can fail when the first letters are random and weighted by the length they produce. There are two such laws, σ for the expansions of a 1 and ν for those of a 2.

- **An identity.** With each further first letter, the relative entropy of σ to fair coin tossing grows by exactly 2/9 of the distance between two numbers: the information about the two sides of a cut (a weighted sum of two Jensen–Shannon divergences), and an explicit upper bound for it.
- **A 1 against the block 22 across its cut.** The σ-probability that the 1 is ever longer is less than 12/25 (by hand) and less than 4·10⁻⁶ (computer-assisted).
- **A 2 against the 2 across its cut.** The ν-probability that their ratio is unbounded is less than 0.036 (by hand) and less than 3·10⁻⁷ (computer-assisted).
- **A zero-one law.** Every Borel set of rays that is invariant under a certain group of changes of the first letters has probability 0 or 1, the same for σ and ν. One such set consists of the rays for which all comparisons under the group stay bounded. It has probability 1 if and only if ν has no part that is singular to its mirror image.
- **Overlaps.** Compare ν, given any first letters, with its mirror image, given the same letters. If the two laws always overlap by a fixed amount, then the ν-probability of an unbounded ratio is 0. This condition follows from the comparison for all first letters, and also from "ν and fair coin tossing have the same null sets". All three statements are open.

What this does not say:

- σ and ν are not the law of cuts of the Kolakoski sequence K. All cuts of K together have probability 0 under both. Nothing here is a statement about cuts of K.
- A small probability is not probability 0. The comparison for all first letters stays open, and it is also open whether the probability of an unbounded ratio is 0.
- The numbers e_m in Section 8 of the note are data for m ≤ 24, not evidence for a limit.
- Nothing follows for Dekking's conjecture or for the density of 2s in K.

`check.sh` (about 20 seconds, one core, under 1 GB, Python 3 and g++) recomputes the two computer-assisted bounds from exact integers, with rounded logarithms, and the numbers e_m, and tests the basic formulas on literal words.
