# relatives/odd-fine-structure

`NOTE.md` proves three results about the smooth sequences over an alphabet {a,b} of two odd letters, a < b.

- **Branching pasts.** Let R be the set of left-infinite words that can be continued by both letters. With its natural ultrametric, R is Ahlfors regular if and only if a > 1 or {a,b} = {1,3}. For a = 1 and b ≥ 5 no exponent and no gauge function works, the lower density of Hausdorff measure is 0 almost everywhere, and the packing measure is infinite.
- **A leading constant.** Over {1,3} the number N(n) of n-letter suffixes of branching pasts satisfies N(n)/n^d → κ with 0 < κ < ∞, where 1+d is the growth exponent of the number p(n) of smooth words. Also p(n)/n^{1+d} converges to a positive constant.
- **Two exponents.** Under the natural shift-invariant law (Sing) a typical window of n letters has probability n^{−α+o(1)} with 1 < α < log(a+b)/log((a+b)/2). Under almost every ergodic component of this law it has probability n^{−1+o(1)}. Over {1,3}, 1.948 < α < 1.989.

Numerical only: d ≈ 1.02919, κ ≈ 0.68598, and α ≈ 1.97688 over {1,3}.

Not claimed: anything about {1,2}, other mixed alphabets, or the Kolakoski sequence K.

The first two results use the note [odd-alphabet-complexity](../odd-alphabet-complexity/NOTE.md), version 2, which rests on one published inequality of Cassaigne and Henry. The third is self-contained up to standard theorems.

`check.sh` (under a minute; standard-library Python 3, and a C compiler for one optional check) tests finite statements and computes the numerical values. No proof rests on it.
