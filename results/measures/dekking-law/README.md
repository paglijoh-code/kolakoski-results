# measures/dekking-law

`NOTE.md` studies how much probability Dekking's law μ, a shift-invariant law on the smooth sequences over {1,2}, gives to the window x_{−n}…x_n.

- For μ-almost every x it is n^{−e+o(1)}, with one constant e, 2.7095 < e < 2.7096.
- Either, or: the frequency with which this window occurs in x itself is n^{−κ+o(1)}, with κ = e if μ is ergodic and κ < 1.6890 if not. Nothing in between is possible. Which case holds is open, and no finite sample decides it.
- In both cases κ = 1 + 𝔟 log 2/γ. Here 𝔟 is the probability that the ergodic component of x is invariant under the exchange of 1 and 2, and γ = (log 3)/e. So κ = 1 if and only if 𝔟 = 0 (Corollary 7.5, new in version 1.1).
- Return times (Section 8, new in version 1.1): if for some ε > 0, with positive probability, the window x_{−n}…x_n returns later than n^{1+ε} for infinitely many n, then 𝔟 > 0, and an ergodic law invariant under the exchange exists. This condition is not proved for {1,2}. A self-similar control system shows that equal masses, self-similarity and Kac's lemma do not suffice to prove it.
- The same follows if, for some ε > 0 and infinitely many n, a block of ⌈n^{1+ε}⌉ consecutive starting places contains on average a fixed positive share of different words of length n; for ε = 0.689 even ergodicity of μ follows. If 𝔟 = 0, this share tends to 0 for every ε > 0 (Corollary 8.6). It is not proved that the hypothesis holds for any ε.
- The sum of the r-th powers of the masses of all n-words (r > 1; for r = 2, the probability that two independent samples agree on n sites) has an exact finite formula and a power-law exponent.
- The number of minimal forbidden words of length at most n+1 is s(n) − 2 + E(n), with s the first difference of the complexity and E(n) the number of forks of length n with even odds.
- μ is compared with the walk that chooses every free letter by a fair coin.

Corollary 7.5 and Section 8 were read by a further independent blind AI reader. Corollary 8.6 and some short additions named in the status paragraph of `NOTE.md` were supplied by this reader and checked by another AI reader who was not blind.

Not claimed: that μ is ergodic, that 𝔟 > 0, that the exponents equal log 3/log(3/2), or anything about the Kolakoski sequence K (its letter density, or which smooth words occur in it).

`check.sh` (about ten seconds, standard-library Python 3) tests the finite statements, in exact arithmetic except where the output says otherwise: word masses, bispecial words, the count of forbidden words for n ≤ 19, the fork walk for words up to length 46, and the formula for power sums for n ≤ 20. It also computes the floating-point sum behind the bound 2.7095, and tests the theorem on components on the analogous law over {1,3}, where the components are known. For the new parts it tests Step 2 of Corollary 7.5 on finite mixtures of periodic laws, Lemma 8.2 inside one tile, the control system for small heights, and formula (8.1) on periodic laws. The limit theorems themselves are proved, not computed.
