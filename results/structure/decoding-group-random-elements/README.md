# structure/decoding-group-random-elements

`NOTE.md` studies uniform random elements of the finite groups G_n by which iterated run-length decoding over {1,2} permutes the binary strings of length n. It proves:
- for even n ≥ 2, the patterns by which the elements that act trivially on strings of length n swap the strings of length n + 1 are constant on blocks of four and are exactly the cuts of a diamond graph, so the exponential moments of the number of swaps, for a uniform such element, are partition functions of an exactly solvable Ising model;
- a uniform element fixes some string of length n with probability 1/(2n + 2 log n + O(1)), and then the number F of fixed strings, divided by n, is asymptotically exponential of mean 2, with error of exact order (log n)/n;
- under the weight F(F−1), the exact law of the depth at which two random fixed strings split, and a joint limit for size and split with error O(1/n);
- for two random fixed strings of a uniform element that has some, a different limit law of the split, in closed form;
- an exact product formula for the next number of fixed strings, given the action on the present level.

The limit laws are the known ones for critical branching processes with offspring variance 4, and the Ising model is a classical one; the note gives the credits. What is added is that the group obeys them although the two subtrees below a fixed string are dependent.

Not claimed: anything about the Kolakoski sequence itself, its density, or Dekking's conjecture. Every law is named in the note, and none is a law of positions or factors of K.

`check.sh` (Python 3 with NumPy, a few seconds) tests the statements for small n. No proof rests on it.

The algebraic companion is `structure/decoding-group-quotients`.
