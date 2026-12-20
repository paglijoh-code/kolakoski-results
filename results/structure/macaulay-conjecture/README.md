# structure/macaulay-conjecture

`NOTE.md` proves MacAulay's Conjecture 1 (arXiv:2605.14234): for every n ≥ 1 and all positive p, q with p + q odd, the group K_n^{p,q} of n-fold iterated run-length decoding equals MacAulay's explicit recursive group J_n^{p,q}. Consequences:
- |K_n^{p,q}| = 2^{⌈(2^n+3n)/6⌉};
- the first-level stabiliser is a fibre product of two copies of K_{n−1}^{p,q} over the dihedral group of order 2^{⌊(n−1)/2⌋+1}.

The pair p, q = 1, 2 is the Kolakoski case.

`check.sh` (about 80 seconds; Python 3 with SymPy) computes |K_n^{p,q}| for n ≤ 9 and six pairs, and compares each with the formula.

Prior art: the groups, J_n, its order and the conjecture are MacAulay's.
