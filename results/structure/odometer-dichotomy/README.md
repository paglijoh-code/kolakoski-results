# structure/odometer-dichotomy

`NOTE.md`: two-sided smooth sequences over {a,b}, a + b odd. A sequence is smooth if its sequence of run lengths can be taken again and again without leaving the alphabet.

- **Theorem 1.** Exactly one of two statements holds. (i) Some ergodic shift-invariant measure is invariant under exchange of the letters; then smooth sequences with letter frequency exactly 1/2 exist. (ii) Every ergodic measure has all eigenvalues exp(2πi/2^k), so it has the 2-adic odometer as a measurable factor.
- **Corollary 2.** One ergodic measure without one of these eigenvalues gives (i). In case (ii) there are uncountably many ergodic measures.
- **Propositions 10 and 11.** Over {1,b}, b = 8, 24, 40, …, case (i) holds. An explicit morphic smooth sequence has the uniform frequency exactly 1/2, and its set of words is invariant under exchange of the letters.
- **Proposition 12** (version 1.1). For an ergodic measure the share of sites whose piece of depth k has no partner of the exchanged type is 0 at all depths or tends to 1. So, for a + b odd, a paired share of at least a fixed θ > 0 at infinitely many depths gives case (i).
- **Controls.** For a + b even (i) is false (Proposition 8). Proposition 9 is a topological companion.

**Not claimed:** which case holds for {1,2} or for any other pair with a + b odd; anything about the Kolakoski sequence K. In case (ii) the frequency 1/2 is not excluded.

All proofs are by hand. `./check.sh` (a few seconds, Python 3, standard library) tests small cases of Lemma 4, the tables in the proofs of Propositions 10 and 11 for b = 8, 24, 40, 56, the primitivity of the substitution on 48 pairs for b = 8 and 24, prefixes of the sequences built from run lengths alone, and small cases of the remark on even k. For b = 24 the prefix is too short to contain a whole piece, so the states at the borders are tested for b = 8 only.

Companion: `../../relatives/mixed-alphabets`, which has the table of 24 symbols.
