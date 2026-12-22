# structure/group-structure

`NOTE.md` studies the group G = ⟨g₁, g₂⟩ of tree automorphisms that drives iterated run-length decoding over {1, 2} (MacAulay's groups K_n^{1,2} are its level quotients). It proves:
- G contains a free abelian subgroup of rank two, so it is not virtually free;
- the first-level stabiliser has abelianisation Z² and is torsion-free;
- G modulo the normal closure of an explicit element is D∞ × C₃, and the first-level stabiliser is the full fibre product of two copies of G over this quotient;
- G is weakly regular branch over K₀ = H′, which needs exactly five generators and has abelianisation Z³ ⊕ C₄²;
- from level three on, the last-bit-odd level module is two copies of one absolutely irreducible representation, with an explicit matrix recursion;
- (version 2) on these modules, one lifted commutator per depth cuts the symmetric harmonic cocycle space down by exactly half, leaving only the sign class at full depth; no bounded depth suffices, by finite-image irreducible counterexamples; and a uniform spectral gap is equivalent to a uniform floor for one minimum angle, with an explicit single-matrix test that is, up to constants, the same statement;
- (version 3) amenability of G stays open, but every proper quotient of G is virtually abelian, so a non-amenable G is just non-amenable; the simple random walk has log Fol(R) ≥ cR^{3.179} log R and return probabilities at most C exp(−c n^{0.613}(log n)^{0.387}), and spectral gap κ_G < 0.1074; the closure of G is tree-conjugate to the closure of an amenable bounded-automaton group, so closure-only arguments cannot prove non-amenability; and the subgroup ⟨B⁴, AB³A⟩, whose freeness would make G non-amenable, is not elementary amenable (exact finite certificate).

`check.sh` (about six minutes; GAP, Python 3 with NumPy and SciPy, and a C++17 compiler) verifies the statements level by level for n ≤ 10, the computations of §5 (`code/signclass.py`, NumPy only, about 1.5 minutes), the certified spectral gaps for n ≤ 14 (`code/gap_certificate.py`, under a minute), and those of §6: the exact constants and word identities (`code/amenable.py`, `code/comparison.g`), the finite certificate for ⟨B⁴, AB³A⟩ (`code/verify_L9.py`, standard library only, under a second), and the ball of radius 16 with a relator of length 34 (`code/ball.cpp`, about 15 seconds and 1.6 GB; `code/relator34.py`).

Prior art: the group, its level quotients and the weak-branch suggestion for the closure are MacAulay's (arXiv:2605.14234); the note says what is new. The amenability results use Kesten's criterion and the theorem of Bartholdi, Kaimanovich and Nekrashevych on bounded automata (for the comparison group only).
