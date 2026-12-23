# Changelog

## v2 (2026-12-23)
- *Weaker hypothesis.* Condition (H) is replaced by the weaker condition Σe_m² < ∞ in Theorems 2 and 3. For e_m = O(m^{−α}) this asks for α > 1/2 in place of α > 2/3.
- *No logarithm.* Theorem 1 now has the plain sum of e_m², without the factor 1 + log R_m and without dyadic blocks, and with the constant 19 in place of 61. The new step compares a tile twice with the tile of the opposite column. It is the new Lemma 3. The old Lemma 3 and the old Lemma 1(b), on quotients of lengths, are no longer needed; the old Lemma 1(c) is now Lemma 1(b).
- *New tail theorem.* Theorem 5 (exponential tails if e_m = O(1/m), and, for 0 < t < 2/3, the exact rate over all tiles if e_m = o(1/m)), Corollary 6 (complementary tiles in the rows of K) and Proposition 7 (the explicit form), with proofs in the new §8. The former §§8 and 9 are now §§9 and 10.
- Proposition 1 is shorter, because its five cases all imply Σe_m² < ∞. Theorems 1 to 3 and Propositions 1 and 4 keep their numbers. The proofs of Theorems 2 and 3 and of Proposition 4 are unchanged. §7.2, on what the model shows, is rewritten.
- New Remark 8.1 on the size of the rate. It is computer-assisted, through the note on the density bound, and no proof uses it. The question of version 1 whether the factor 1 + log R_m is needed is answered: it is not. The definitions of d_i and R_m are gone from §1.2; (H) and R_m are recalled in §1.6. The status and the credits are rewritten.
- `check.sh` tests the new inequalities.
- Still open: Σe_m² < ∞, the rates of e_m in Theorem 5, and the shares of complementary tiles in Corollary 6. It is not known that e_m → 0. No density follows.

## v1 (2026-12-23)
First version.
