# structure/colour-entropy

Let K be the Kolakoski sequence and 1 + d_K the growth exponent of the number of its factors of length n, which exists by the note `structure/complexity-exponent`. At a cut of K, note the letters of the runs that this place opens in k successive expansions. Let h be the growth rate, in bits per level, of the number of these strings. `NOTE.md` (version 2) compares h with an entropy: how uncertain is the letter of a run if all run lengths are known?

**It is not known whether the letter 2 has a uniform frequency in K. If it has one different from 1/2, K is morphic and the formula in Theorem 3 reads 0 = 0; so the formula has content only for the frequency 1/2.** That some law fixed under taking run lengths leaves the letter of a run undetermined is necessary for Dekking's conjecture (K contains every smooth word), with or without a uniform frequency. It is not a route to the conjecture: we cannot show that such a law exists. d_K = 0 is not excluded, and nothing follows for the density of 2s.

- **A formula for h (Theorem 1).** h is the limit, and the infimum over k, of log₂(m_k)/k, where m_k is the largest number of strings of length k that one point of the two-sided hull allows.
- **Without hypothesis (Theorem 2).** Taking run lengths maps ergodic laws on the hull to ergodic laws. For every probability α on them that is invariant under this map, a conditional entropy of α is at most h, and at most d_K times the mean of log₂ of the mean letter. It is not known without a hypothesis whether such an α exists.
- **Under a uniform frequency of 2 (Theorem 3).** All laws have one mean letter b, and d_K·log₂ b = h is the largest conditional entropy of the letter of a run given all run lengths, over the laws that are fixed under taking run lengths. The maximum is attained.
- **Laws that attain h (Proposition 4).** If K omits a smooth word and h > 1/2, a probability α as in Theorem 2 whose entropy equals h has no atoms. So under a uniform frequency a law that attains the maximum in Theorem 3 has no ergodic component of positive mass.

New in version 2:

- **The exponent without a common mean letter, no hypothesis (Theorem 5).** Draw a law on the hull, and let a fair coin decide whether it or its image under exchange of the letters is shown. d_K is the maximum of the entropy of the coin, given what is shown, divided by the mean of log₂ of the mean letter. The maximum is over the laws on the space of **all** laws on the hull that are invariant under taking run lengths, and it is attained. These may give mass to laws that are not ergodic. On ergodic laws the entropy is that of Theorem 2.
- **If the maximum is not attained on ergodic laws (Proposition 6).** Let d_K > 0. Then for every maximising law a certain relative entropy tends to infinity outside a set of levels of density 0, but more slowly than the number of levels.
- **Attainment on ergodic laws, conditional (Theorem 7, Proposition 8).** It holds if every weak limit of ergodic laws has components with only one mean letter. This follows from a rate for the difference e_m between the two sides of a cut, for example e_m ≤ c/m with c < 2. **No such rate is proved**; it is not known whether e_m → 0.
- **Subshifts, no hypothesis (Theorem 9).** h is the maximum of the same coin entropy over the laws on the subshifts of the hull that are invariant under taking run lengths. So d_K = 0 if and only if each of these laws is singular to its image under exchange of the letters.

Open without a condition: whether the maximum in Theorem 5 is attained on ergodic laws, and whether its supremum there is d_K. The laws in Theorem 5 are chosen on the hull and have no known relation to the rows of K. Nothing follows for the density of 2s or for Dekking's conjecture.

Section 6 shows on an example over {1, 3} that the common mean letter cannot be dropped in the formula behind Theorem 3.

Sister notes: `structure/complexity-exponent`, `structure/finitely-many-subsystems`, `structure/limit-laws`, `structure/local-comparison`, `entropy/information-gap`.

`check.sh` (a few seconds, standard-library Python 3) tests identities and inequalities on small cases and prints the numbers of Section 6. No proof rests on it. Computer-assisted is only the constant 1.709 after Theorem 2, through `density/block-discrepancy`.

Section 12 of the note says what was known and what is new.
