# structure/decoding-group-quotients

`NOTE.md` studies the finite 2-quotients of the group G of tree automorphisms that drives iterated run-length decoding over {1,2}. Let S_n be the subgroup that acts trivially on strings of length n. It proves:
- a normal subgroup of index 2^k contains S_{2k}, and S_{2k−2} if the quotient is not cyclic; both levels are attained for every k (k ≥ 2 in the second case);
- for k ≥ 2, the complete list of quotients that attain them; all others contain S_{2k−3}, which is attained for every k ≥ 3;
- G is the largest residually-2 quotient of the group defined by the formally terminating relations.

So G has the congruence subgroup property for 2-quotients, with exact constants, although it does not have it for all finite quotients. Effective results of this kind are known for other groups; the note gives the credits.

Not claimed: anything about the Kolakoski sequence itself, its density, or Dekking's conjecture. No probability enters.

The proof quotes one step from `structure/group-structure` (§2.3). `check.sh` (GAP, about 10 seconds) lists all normal subgroups of index at most 32 with their levels. No proof rests on it.

The companion on random elements is `structure/decoding-group-random-elements`.
