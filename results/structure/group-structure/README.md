# structure/group-structure

`NOTE.md` studies the group G = ⟨g₁, g₂⟩ of tree automorphisms that drives iterated run-length decoding over {1, 2} (MacAulay's groups K_n^{1,2} are its level quotients). It proves:
- G contains a free abelian subgroup of rank two, so it is not virtually free;
- the first-level stabiliser has abelianisation Z² and is torsion-free;
- G modulo the normal closure of an explicit element is D∞ × C₃, and the first-level stabiliser is the full fibre product of two copies of G over this quotient;
- G is weakly regular branch over K₀ = H′, which needs exactly five generators and has abelianisation Z³ ⊕ C₄²;
- from level three on, the last-bit-odd level module is two copies of one absolutely irreducible representation, with an explicit matrix recursion;
- (version 2) on these modules, one lifted commutator per depth cuts the symmetric harmonic cocycle space down by exactly half, leaving only the sign class at full depth; no bounded depth suffices, by finite-image irreducible counterexamples; and a uniform spectral gap is equivalent to a uniform floor for one minimum angle, with an explicit single-matrix test that is, up to constants, the same statement.

`check.sh` (a few minutes; GAP, and Python 3 with NumPy and SciPy) verifies the statements level by level for n ≤ 10, and the computations of §5 (`code/signclass.py`, NumPy only, about 1.5 minutes).

Prior art: the group, its level quotients and the weak-branch suggestion for the closure are MacAulay's (arXiv:2605.14234); the note says what is new.
