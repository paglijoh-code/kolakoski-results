v1.2 (2026-12-23):
- Lower thresholds, from the new note `structure/free-levels`: if Dekking's law is not ergodic, its balanced components have mass at most 27/67 (before: less than 1/2). So Dekking's law is ergodic already if one of these holds: the mean entropy in Corollary 7(b) is at least cn for infinitely many n with one constant c > 27/67 (before: n/2); liminf S_n < 0.1819 in Corollary D(c) (before: 0.0849); limsup U(n,n) ≥ 0.689 in Corollary U(a) (before: 0.855); U(n,⌈θn⌉) does not tend to 0 for one θ ≥ 0.689 in Corollary R(d) (before: θ = 1). None of these is proved.
- Status, Section 5, the credits and the references are adapted. No other statement has changed.

v1.1 (2026-12-23):
- Added: Corollary R in Section 5. If the probability U(n,n) that the n-type of a random site is unique in its cell of height 2n does not tend to 0, then Dekking's law is ergodic, and in almost every sequence drawn from it both letters have frequency 1/2. It is not proved that this happens. The corollary is the almost sure form of Theorem R; it uses results in `measures/dekking-law`. A remark on the sharpness of Theorem R follows it.
- Added: Theorem R in Section 5, a sufficient condition for a balanced ergodic law. One exists if, for infinitely many n and with probability bounded below, the n-type of a random site next occurs to the right only after exponentially many n-cells. Its parts (a) and (b) follow from results in `measures/dekking-law` and Kac's lemma. The conditions in Corollary U and in (2.1) each imply this one (Section 7).
- New: Theorem U and Corollary U in Section 5, on the first height at which the type of a small piece occurs a second time. They give another sufficient condition for a balanced ergodic law: for infinitely many n, with probability bounded below, the n-type of a random site is unique in its cell of height 2n.
- New: Remark 4 after Corollary U, on the number of copies. With it Theorem 1(d) holds for all c < 3/2 (before: c < 27/20).
- Theorem 2 is stronger: (a) holds for all γ > 0 and κ > δ (before: γ > δ and κ > 2δ), (b) for all γ > 0 and η > δ (before: γ > δ). The proof after Claim 3 is new and shorter; the count of cells without a near copy is no longer needed.
- The sufficient estimate (2.1) asks for less: words of length at most e^{γn} for some fixed γ > 0 (before: γ = 3.5·10⁻¹⁰), the power 2¹¹ (before: 2⁹), the bound e^{−3.6·10⁻¹⁰n} (before: e^{−7.2·10⁻¹⁰n}).
- Corollary 9: (a) any γ > 0, probability at least e^{−3.6·10⁻¹⁰n} (before: e^{−7.1·10⁻¹⁰n}), 2²⁵ (before: 2²⁴) at more than half of the levels, 2⁹ at all levels except for a share 1.5·10⁻⁶ (before: 3·10⁻⁶); (c) any γ > 0 and the power 2¹¹.
- Abstract, status, Sections 8, 10 and 11 adapted. Check 9 has the new constants; check 8 also tests the mean return in (5.11); check 11 (Theorem U(a) and U(n,n) for n ≤ 6) and the optional `check-unique.sh` (U(n,n) for n ≤ 11) are new.
- The new parts were read by an independent blind AI reader, who found no error in the proofs. Remark 4, Corollary R and the remark on sharpness were supplied by that reader; the status in `NOTE.md` says who checked them. No error in version 1 is known.

v1 (2026-12-23): first version.
