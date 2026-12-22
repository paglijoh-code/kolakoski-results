# entropy/critical-order

Let p(n) be the number of smooth words of length n over {1,2}, and H(n) the entropy of a window of n letters under Dekking's law μ. The critical exponent is ρ = log 3/log(3/2) = 2.7095…. `NOTE.md` studies when p(n) and H(n) have exactly the critical order.

- **Entropy.** H(n) = ρ log n + O(1) if and only if the length-weighted law of the phases (the starting letters in repeated expansions of a 2) is equivalent to fair coin tossing. Otherwise ρ log n − H(n) → ∞. An exact formula with a bounded remainder is included.
- **Count.** If p(n) has exact order n^ρ, as Dekking conjectured, then the entropy is in the bounded case. The converse is open.
- **Profile.** If p(n) has exact order n^ρ, then p(n)/n^ρ follows a continuous periodic function of log n.
- **No hypothesis needed.** limsup p(n)/n^ρ ≥ 0.05135.
- **Oscillation.** If one explicit moment is below 1.03158, then p(n)/n^ρ has no limit. The computed values are near 1.0055, but no upper bound for the moment is proved.

Not known: which case holds, for the entropy or for the count. Nothing follows for the density of 2s in the Kolakoski sequence K, or for whether every smooth word occurs in K.

The note uses the criterion for the order of p(n) from `relatives/odd-alphabet-complexity` (version 2) and the existence of Dekking's law. The other proofs are included.

`check.sh` (a few seconds, standard-library Python 3) tests the identities on small cases and computes the tables. No proof rests on it.
