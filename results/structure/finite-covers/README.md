# structure/finite-covers

`NOTE.md` studies finite covers of the full two-sided Kolakoski shift X: extensions of a power S^d of the shift by continuous permutations of m sheets.

- Every minimal distal factor of such a cover is a finite cycle, of order dividing m.
- The largest order is read from one explicit finite graph: for d = 1 it is the gcd of the periods of its components.
- For d = 1 the components of that graph give the chain components of the cover, with their periods. This holds over run lengths {p, p+1} and fails over {p, q} when q ≥ p+2.

The proof quotes one classical theorem, Furstenberg's structure theorem for distal systems.

Not claimed: anything about K itself, its density, or Dekking's conjecture that X is minimal; anything about dense orbits; anything about non-minimal factors. For {1,2}, the absence of finite factors of X is due to Mitchell, Walton and Whittaker.

`check.sh` (a few seconds, standard-library Python 3) tests the statements on graphs of short words for several pairs of run lengths. No step of the proof rests on it.
