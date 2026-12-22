# structure/decoding-group-quotients

`NOTE.md` studies the finite 2-group actions of the group G of tree automorphisms that drives iterated run-length decoding over {1,2}. Let Ḡ be its closure, and let S_n and S̄_n be the subgroups that act trivially on strings of length n. It proves:
- the Frattini subgroup of S̄_n is S̄_{n+2} for every n ≥ 0 (added in version 2);
- in an action of Ḡ whose orbits have at most 2^k points, S̄_{2k} acts trivially; the same holds for G and S_{2k} if G acts on each orbit through a 2-group; 2k is attained for every k ≥ 1 (added in version 2);
- a normal subgroup of G of index 2^k contains S_{2k}, and S_{2k−2} if the quotient is not cyclic; both levels are attained for every k (k ≥ 2 in the second case);
- for k ≥ 2, the complete list of quotients that attain them; all others contain S_{2k−3}, which is attained for every k ≥ 3;
- G is the largest residually-2 quotient of the group defined by the formally terminating relations.

So G has the congruence subgroup property for 2-groups, with exact constants, although it does not have it for all finite quotients. The hypothesis "through a 2-group" is needed for G: there is an action on 3 points that no S_n controls. Results of this kind are known for other groups; the note gives the credits.

Not claimed: anything about the Kolakoski sequence itself, its density, or Dekking's conjecture. No probability enters.

The statements about G quote one step from `structure/group-structure` (§2.3). Those about Ḡ added in version 2 do not. `check.sh` (GAP, about 45 seconds) tests the statements in small cases; no proof rests on it. `./check.sh all` (also Python 3, one minute more) adds the computation behind one remark, on orbits of at most 8 points.

The companion on random elements is `structure/decoding-group-random-elements`.
