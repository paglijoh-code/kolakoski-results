# structure/decoding-group-random-elements

`NOTE.md`, version 3, studies uniform random elements of the finite groups G_n by which iterated run-length decoding over {1,2} permutes the binary strings of length n. It proves:
- for even n ≥ 2, the patterns by which the elements that act trivially on strings of length n swap the strings of length n + 1 are constant on blocks of four and are exactly the cuts of a diamond graph, so the exponential moments of the number of swaps, for a uniform such element, are partition functions of an exactly solvable Ising model;
- a uniform element fixes some string of length n with probability 1/(2n + 2 log n + O(1)), and then the number F of fixed strings, divided by n, is asymptotically exponential of mean 2, with error of exact order (log n)/n;
- for a uniform element conditioned on fixing some string of length n, the numbers of fixed strings of lengths 0, …, n, divided by n, converge as a path to a conditioned Feller diffusion;
- under the weight F(F−1), the exact law of the depth at which two random fixed strings split, and a joint limit for size and split with error O(1/n);
- for a uniform element and any fixed k, the exact mean number of k-tuples of fixed strings, listed in lexicographic order, with given split depths of neighbours, up to a described family of exceptions; and, under the weight given by the number of k-sets of fixed strings, convergence of the k − 1 split depths divided by n to independent uniform variables, with total variation error O(1/n);
- for k random fixed strings of a uniform element that has at least k, a different limit law of the split depths, with an explicit integral for its density (for k = 2 in closed form);
- for a uniform element conditioned on fixing some string of length n, all splits of neighbouring fixed strings at once: place in the list and height, both divided by n, converge jointly with F/n to a Poisson process with intensity dx dy/(2y²) on a strip of exponential length; splits at height o(n) are not seen (new in version 3);
- an exact product formula for the next number of fixed strings, given the action on the present level;
- for a typical element (Haar measure on the limit group), given its action on strings of length 2m + 2, the number of swaps at the next level is governed by an Ising model on the diamond graph in which some couplings are zero and the others have either sign; its free energy converges to a deterministic function, analytic below the critical point of the undiluted model (new in version 3). Whether it is analytic at that point or beyond is open.

The limit laws are the known ones for critical branching processes with offspring variance 4, and the Ising model without dilution is a classical one; the note gives the credits. What is added is that the group obeys them although the two subtrees below a fixed string are dependent.

Not claimed: anything about the Kolakoski sequence itself, its density, or Dekking's conjecture. Every law is named in the note, and none is a law of positions or factors of K.

`check.sh` (Python 3 with NumPy, about fifteen seconds) tests the statements for small n. No proof rests on it.

The proofs of the two sections new in version 3 (§§10, 11) were checked by independent readers. A further independent referee then read the text of version 3; the repairs are applied.

The algebraic companion is `structure/decoding-group-quotients`.
