# structure/equal-types-phases

`NOTE.md`: cut a large piece of a smooth sequence over {1,2} into small pieces of height n (n-cells). Between two n-cells of the same type there is an even number of runs. How often is this number not divisible by 4, 8, …?

- **Theorem 1.** For every shift-invariant law the mean share φ_{n,H} of such pairs does not decrease when the height H of the large piece grows, does not increase when n grows, and tends to an exact limit (first H → ∞, then n → ∞), given by the eigenvalues exp(2πi/2^j) of the laws of the run-length sequence.
- **Corollary 2 (criterion).** For Dekking's law the share stays bounded below as n grows, for one or for every power of 2, if and only if the balanced ergodic components have positive total mass.
- **Proposition 6.** Over {1,3} the share stays bounded below although no ergodic law is balanced. So the criterion fails there; the proof for {1,2} uses that 1 + 2 is odd.
- Exact tables of φ_{n,H} for the moduli 4 and 8.

**Not claimed:** the criterion is equivalent to the existence of balanced components of positive mass and does not decide it. The tables prove nothing about large n. Nothing follows for the Kolakoski sequence K.

**Reading status:** proved by hand; read in full by one independent blind AI referee. See the status paragraph of `NOTE.md`.

`./check.sh` (about 75 seconds, Python 3, standard library, exact fractions) computes φ_{n,H} by two programs, reruns the tables and tests the monotonicity and the finite steps of Proposition 6.
