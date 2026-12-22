# measures/dekking-law

`NOTE.md` studies how much probability Dekking's law μ, a shift-invariant law on the smooth sequences over {1,2}, gives to the window x_{−n}…x_n.

- For μ-almost every x it is n^{−e+o(1)}, with one constant e, 2.7095 < e < 2.7096.
- Either, or: the frequency with which this window occurs in x itself is n^{−κ+o(1)}, with κ = e if μ is ergodic and κ < 1.8624 if not. Nothing in between is possible. Which case holds is open, and no finite sample decides it.
- The sum of the r-th powers of the masses of all n-words (r > 1; for r = 2, the probability that two independent samples agree on n sites) has an exact finite formula and a power-law exponent.
- The number of minimal forbidden words of length at most n+1 is s(n) − 2 + E(n), with s the first difference of the complexity and E(n) the number of forks of length n with even odds.
- μ is compared with the walk that chooses every free letter by a fair coin.

Not claimed: that μ is ergodic, that the exponents equal log 3/log(3/2), or anything about the Kolakoski sequence K (its letter density, or which smooth words occur in it).

`check.sh` (a few seconds, standard-library Python 3) tests the finite statements, in exact arithmetic except where the output says otherwise: word masses, bispecial words, the count of forbidden words for n ≤ 19, the fork walk for words up to length 46, and the formula for power sums for n ≤ 20. It also computes the floating-point sum behind the bound 2.7095, and tests the theorem on components on the analogous law over {1,3}, where the components are known. The limit theorems themselves are proved, not computed.
