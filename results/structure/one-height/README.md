# structure/one-height

Expand a letter 2 over {1,2} m times: each letter becomes a run of that length, the runs alternate, and the first letter of each new row is free. Let δ_m be the largest |#2−#1|/length among the 2^m results. `NOTE.md` proves:

- **One height is enough.** For every m ≥ 3 and every smooth word u, |#2−#1| ≤ (7/3)·δ_m·|u| + 3·2^m.
- **Two heights, constant 1.** For every m ≥ 2, |#2−#1| ≤ max(δ_m, δ_{m+1})·|u| + 2^m.
- **An equivalence.** Long smooth words are uniformly balanced if and only if liminf δ_m = 0, and then δ_m → 0. Otherwise δ_m stays above a positive constant at every height m ≥ 3.
- **Three quiet levels.** Uniform balance follows if a weighted sum of the quantity e_m of `structure/local-comparison` over three consecutive levels tends to 0 along some sequence of heights. This hypothesis is open.

The height m = 2 is excluded in the first bound, because δ₂ = 0.

All statements are worst case, over all smooth words. **Whether liminf δ_m = 0 is open.** For the density of 2s in the Kolakoski sequence nothing unconditional follows, except a band much wider than the known one. Nothing follows for Dekking's conjecture. The exact values for m ≤ 25 put the share of 2s in long smooth words within .00241 of ½. This is about 30 times weaker than the known bound for the same words.

The proofs are by hand. `check.sh` (a few seconds, Python 3 and g++) recomputes δ_m for m ≤ 20 and tests the lemmas on short words. `long.sh` (about 5 seconds, 1 GB) recomputes the whole table, m ≤ 25.

Related notes: `density/tile-theorem` (another bound from one height), `structure/local-comparison` (§9, the quantity e_m), `measures/one-ray` (balance and δ_m → 0), `density/density-bound` (the density band for K).
