# structure/three-predecessors

`NOTE.md` (version 4) is about reading the Kolakoski sequence K = 1221121221… from right to left, and about the predecessors of smooth words, the words over {1,2} whose repeated run-length sequences stay over {1,2}.

**On K.** From site 3 on, every letter of K is forced by the letters after it: no smooth word has the other letter there. Fewer than 7t letters are enough for site t, and the order t is attained. If t is drawn uniformly from {3,…,N}, the mean number of letters needed has the exact order log N. The probability that more than m are needed is at least 1/(7m) for all m ≥ 1 and N ≥ 60m (by hand), and at most (3360κ log m + C)/m, with κ = 0.58 by hand and κ < 0.00065 with a published computer-assisted bound on letter frequencies. Whether it is at most C/m is open. For every site s ≥ 3 there is an exact formula for the number of sites t < s for which the window t+1, …, t+R(t)−1 contains s, where R(t) is the number of letters needed for site t. Factors of K of the same length n have pairwise different follower sets, if the continuations are long enough. K₃K₄K₅… is recurrent if and only if K contains every smooth word or a certain exact repetition starts at site 3. In the second case the reversal of every prefix of K₃K₄K₅… occurs in K, at a distance at most a constant times its length.

**On smooth words.** For each n every smooth word of length at least C·n^θ has at most three predecessors of length n, that is, words u of length n with uv smooth. Three is best possible. At lengths of the same order every smooth word of length n has a continuation that has no other predecessor. The value θ = 1.26 is proved by hand; θ = 1.00027 uses the computer-assisted bound, and there C is not effective. Consequence: the number of bits one player must send another to decide whether two words concatenate is ⌈log₂ p(n)⌉ without coins (for long enough second words; p(n) is the number of words of length n), at most 2 with public coins, and log₂ log₂ n + O(1) with private coins. There the error bound holds for every input.

Not claimed: the upper bound C/m for the probability above; anything about the density of 2s in K, whether K is recurrent, or whether every smooth word occurs in K.

`check.sh` (about 4 minutes, one core, 0.8 GB; `--quick` runs only the first three programs, under a minute) compares all outputs with `expected/`.
- `code/check.py` compares the bound by three with a complete list of smooth words up to length 64 and with a prefix of K.
- `code/backward.py` compares the exact formula for the forced letters with the definition, and tests the linear bound, the mean, the tail with the lower bound, and the exact count, for sites up to 200,000.
- `code/mirror.py` tests the word identities in the proofs of Proposition D1 and of the remark on cut 1.
- `code/cut2_walk.c` and `code/cut2_heights.cpp` search the cuts below 10⁸ for the column of cut 2, by two different methods. There is none.

No theorem, proposition or corollary rests on these programs. Only the explicit constant 100 in the remark after Theorem E uses an enumeration. The bound 66,008,055,103 in the remark on cut 1 and the longer range for cut 2 come from the scan in [prefix-returns](../../returns/prefix-returns/NOTE.md); for the first the scan was done by two programs, the second comes from one.

Status: the text of version 2 was read in full by an independent referee. The new parts of version 3 were checked by two independent readers; the first of them also proved the sharper forms (see the status paragraph of `NOTE.md`). The new parts of version 4 were read in full by an independent reader; Proposition D1 and Corollary D2 had also been checked by another one in an earlier wording.
