# structure/matched-counts

`NOTE.md` pairs the words of two of the three trees of bispecial smooth words over {1,2} by a random element g of the closure of the run-length decoding group (Haar measure), and counts the pairs. For almost every g:
- the number of pairs weighted by the product of the two lengths, divided by its mean, converges to a positive random limit;
- the histories along which both words grow at the typical rate have the Hausdorff dimension predicted by the codimension formula;
- the sum of length^s · length^t over the pairs grows at the exponential rate of its mean, for all real s, t in [0, t_*), where t_* ≥ 3.289;
- the number of pairs at a given growth rate has an explicit exponent, and beyond t_* there are bounds, with a linear regime if the pressure is differentiable at t_*.

**The effect is not visible.** By known computer-assisted bounds the pressure is almost linear, and the dimension in the second item lies in [1 − 1.01·10⁻⁹, 1]. The theorems say that a random matching loses nothing beyond what the mean predicts.

The method (intersection martingales, truncated second moments) is standard; the note gives the credits. What is added is that it works for this proper closed subgroup, where only pairwise orthogonality outside blocks of four is available.

Not claimed: anything about a single given element of the group, or about the Kolakoski sequence itself. The randomness is Haar measure on the group; it is no law of positions, cuts or factors of K.

Status: the two parts were checked by independent readers, and the text of the note was read blind by a further one; all repairs are applied.

`check.sh` (Python 3 with NumPy, under a minute) tests the finite statements for small n. No proof rests on it.

Companions: `structure/decoding-group-random-elements` (the input on the group), `measures/dekking-law` (the three trees).
