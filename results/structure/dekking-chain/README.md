# structure/dekking-chain

`NOTE.md` reduces a conjecture of Dekking, that every smooth word is a factor of the Kolakoski sequence K, to counting problems on the rows of K. It proves:
- **missing keys are expensive:** if K misses a typed phase key, the fair mass of the keys occupied at the critical depth n decays exponentially in n, and the largest multiplicity C_max of a key grows exponentially;
- **multiplicity against opposite seeds:** m_g ≤ C_max ≤ 1 + g(4 + 2m_g), where m_g counts cuts that share all phases but are followed by different letters. So a subexponential bound for m_g along some sequence of rows implies that every smooth word is a factor of K;
- **Input R:** these two results together are the statement called "Input R" in the note `structure/self-reader-barrier`, which cites its proof from here (Theorem 5);
- **a determinant score:** given Carpi's theorem that K is cube-free (cited, not checked), m_g is subexponential if and only if a sum of 2×2 determinants of extension counts is sublinear, and it is enough to control this sum on a share 2^{−o(n)} of the sites.

None of the hypotheses is known to hold for K. The note does not concern the stronger conjecture that the smooth hull is uniquely ergodic, which implies the word statement; the converse is not known.

There is no code: no proof step depends on a computation.

Prior art: the shape of bispecial smooth words (Weakley; Cassaigne–Henry, arXiv:2603.10733) and cube-freeness (Carpi 1994). The note says what is new.
