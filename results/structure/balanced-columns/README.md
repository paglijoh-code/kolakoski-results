# structure/balanced-columns

`NOTE.md` (version 1.1): the number of columns against the balance of the letters, for smooth sequences over two letters and for the Kolakoski sequence K. The column of a cut n lists the parities of n, P(n), P(P(n)), …, where P(n) is the sum of the first n terms. v(k) counts the strings of k digits with which the columns of infinitely many cuts begin. v is bounded if and only if K is morphic.

- Theorem 3 (no hypothesis): read a smooth sequence over {1,2} as a walk, +1 for a 2 and −1 for a 1. If it has only n phases (beginnings of columns) of k digits, then one of its first k sequences of run lengths has a walk of range at least 2^{k/n}/(6n²) − 1. The same holds, with another constant, over every alphabet {a,b} with a + b odd; over {2,4} it is false.
- Corollaries 2 and 3: if K is not morphic, slow growth of v forces long walks over certain minimal subsystems of the hull. If the walk over *every* block w of K is at most (log|w|)^C, then v(k+1) − v(k) is at least of the order k/log k. This hypothesis is open and much stronger than a uniform frequency.
- Theorem 1: if the 2s have the uniform frequency 1/2 in K (all long blocks are balanced; open, and stronger than Keane's question), then liminf (v(k+1) − v(k))/log₂k ≥ 1.505, and v(n) is at least of the order n·log n. A law with the right probabilities on one part Z of the hull suffices, with 1.255 by hand and 1.504 computer-assisted.
- Corollary 1: if K is not morphic and the letter 2 has any uniform frequency, v(k+1) − v(k) tends to infinity.
- Theorem 2: slow growth of v allows only few ergodic laws on Z, and the probabilities of closed and open sets then have small rank over ℚ. Known in kind for the graphs of words; we did not find it for columns.
- Section 6: frequency 1/2 along the beginnings of K alone gives the 2s frequency 1/2 at even and at odd places, but the argument for Theorem 1 does not reach this case.

Not claimed: that K is not morphic, that the 2s have a frequency, or that it is uniform.

`check.sh` (a few seconds, Python 3, standard library) tests the formulas. The proofs use no program, apart from an earlier note for the constant 1.504.

What has been read, and by whom, is in the status paragraph of the note.
