# structure/equal-types-phases

`NOTE.md`: cut a large piece of a smooth sequence over {1,2} into small pieces of height n (n-cells). Between two n-cells of the same type there is an even number of runs. How often is this number not divisible by 4, 8, …?

- **Theorem 1.** For every shift-invariant law the mean share φ_{n,H} of such pairs does not decrease when the height H of the large piece grows, does not increase when n grows, and tends to an exact limit (first H → ∞, then n → ∞), given by the eigenvalues exp(2πi/2^j) of the laws of the run-length sequence.
- **Corollary 2 (criterion).** For Dekking's law the share stays bounded below as n grows, for one or for every power of 2, if and only if the balanced ergodic components have positive total mass.
- **Corollary 7.** Dekking's law is ergodic if and only if the share tends to its largest possible value: 1/2 for the modulus 4. Rests on `../free-levels`.
- **Theorem 10 (new in version 1.2).** If Dekking's law is not ergodic, the limit for the modulus 4 is less than 0.4174 (0.41667 with a computer-assisted input), and it is at least 0.746 times the mass of the balanced components. So shares of at least 0.4174 at infinitely many n would prove ergodicity. We do not have such an estimate.
- **Proposition 11 (new in version 1.2).** The method stops at 5/12: there are stationary processes of groups, driven by fair bits, that satisfy all the relations used in the proof and have values that increase to 5/12. They are not sequences.
- **Proposition 6.** Over {1,3} the share stays bounded below although no ergodic law is balanced. So the criterion fails there; the proof for {1,2} uses that 1 + 2 is odd.
- Exact tables of φ_{n,H} for the moduli 4 and 8.

**Not claimed:** the criterion is equivalent to the existence of balanced components of positive mass and does not decide it. Nor is ergodicity decided. The share does not increase when n grows, and our tables bound it from below for single n only; they prove nothing about large n. Nothing follows for the Kolakoski sequence K.

**Reading status:** version 1 was read in full by one independent blind AI referee; Corollary 7 with Lemmas 8 and 9 (version 1.1), and Theorem 10 with Proposition 11 (version 1.2), were each read in a separate reading by one independent blind AI referee. No gap was found; later small repairs were not read again. See the status paragraph of `NOTE.md`.

`./check.sh` (about 60 to 90 seconds, Python 3, standard library, exact arithmetic) computes φ_{n,H} by two programs, reruns the tables and tests the monotonicity, the finite steps of Proposition 6 and Lemma 9, the numbers in Theorem 10 and the groups of Proposition 11 in five cases.
