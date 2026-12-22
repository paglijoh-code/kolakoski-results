# structure/local-comparison

Expand a single letter 2 again and again: each letter becomes a run of that length, the runs alternate between 1 and 2, and the first letter of each new row is free. Take a cut between two neighbouring letters 2 and compare the lengths of their expansions. Is the ratio bounded, for all depths and all choices? This is the *cut comparison*. **It is open.** `NOTE.md` proves:

- **Equivalent forms.** The cut comparison is equivalent to a weaker-looking bound: a single 1 is at most a constant times the 2 on the other side of its cut. It is also equivalent to several other one-line inequalities (three by hand, the rest by finite certificates), and to the comparison of consecutive letters 2 in all two-sided smooth sequences.
- **An order.** If the 2 is first expanded to 22, the result after n ≥ 2 expansions is longer than if it is first expanded to 11, when all later first letters are the same.
- **The alphabet {1,3}.** There the cut comparison holds, although lengths at the same depth are not within a bounded factor.
- **Slow growth.** Lengths at depth n, for any two choices, differ by a factor of at most C·e^{0.000034n}. This is computer-assisted, through the certificate of `density/density-bound`.
- **A power law.** Take a segment of l ≥ 3 letters in a smooth sequence and a single letter 2 that starts at the same cut with the same first letters. The cut comparison is equivalent to this: at every depth the expansion of the segment is at least c·l^α times as long as that of the 2, with fixed c, α > 0.
- **A limit of method.** No finite list of linear inequalities near a cut can prove the cut comparison by induction, if the induction step and the conclusion are valid, with one constant, for all positive functions of the first letters that obey the reflection rule. Inequalities for given first letters only are allowed, and so are all identities that hold for such functions, at once or after a bounded number of expansions. Not excluded: other exact relations between lengths, if there are any; steps or conclusions valid for the true lengths only; infinite lists; constants that depend on the depth; non-linear statements and case distinctions by size.

Not known: whether the cut comparison holds. The largest ratio seen is 3.862, over all choices at depth 22. This proves nothing. Nothing unconditional follows for the Kolakoski sequence, for Dekking's conjecture or for the density of 2s.

`check.sh` (about 20 seconds on one core, under 1 GB, Python 3 and g++) recomputes the finite certificates, on which Theorem 4 and one part of Theorem 7 rest. It also tests the lemmas, identities and inequalities on all short strings; no proof rests on that part.
