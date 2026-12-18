# Block discrepancy of the Kolakoski sequence: any o(N) cutting has mean |#2 − #1| at most 87.92 ppm

Author: Johnny Paglino

**Abstract.** Let K = 1,2,2,1,1,2,1,2,2,1,… be the Kolakoski sequence. Cut the first N letters into m(N) = o(N) consecutive
blocks, in any way, even depending on K. We prove that the sum over the blocks of the absolute difference |#2 − #1|
between the numbers of 2s and 1s is at most (87.92·10⁻⁶ + o(1))·N. Equivalently, the length-weighted mean over blocks of
|frequency of 2s − ½| is at most 43.96·10⁻⁶ in the limit. A bound of 150·10⁻⁶ for each single long block follows from the
same ingredients without the new step; the improvement to 87.92·10⁻⁶ on average uses K's own nesting and a linear-programming
(dual) certificate. The single-block bound for the whole prefix, 50·10⁻⁶ (the [density bound](../density-bound/NOTE.md)),
is stronger and is not changed. The result is computer-assisted: its only computational input is the certificate of the
density-bound result.

**Status.** Computer-assisted; the proofs were independently refereed (blind; the written-out proof of Lemma 3 and the unit-weight form of Theorem A were refereed separately, with repairs applied) and the exact constants recomputed; the
search behind the input certificate was rerun (see the density-bound result). Keane's conjecture (density ½) is not
touched.

**Disclosure.** This result was discovered with AI research tools, directed by the author. The proof was checked by an
independent blind AI referee and all computations were rerun.

---

## 1. Statement and notation

K = K₁K₂K₃… (one-based) is the sequence over {1,2} with K₁ = 1 that equals its own sequence of run lengths. Put
P(n) = K₁+…+K_n, J(n) = max{i : P(i) ≤ n}, so J(P(m)) = m and P(J(n)) ∈ (n−2, n]. The letters of K at positions
(P(i−1), P(i)] form the i-th run, of length K_i. For an interval I of positive integers put

  D(I) = #{t ∈ I : K_t = 2} − #{t ∈ I : K_t = 1} = Σ_{t∈I}(2K_t − 3).

Units are *discrepancy units* (twos minus ones per letter); frequency deviations are half as large. Put
b = 1/20000 (50 ppm), c = 3b, q = 2/(3+b), r = 2/(3−b).

**Theorem A.** For each N let (0, N] be partitioned into consecutive blocks I, their number m(N) being o(N); the partition may
depend on K. Put V_N = (1/N) Σ_I |D(I)|. Then limsup_N V_N ≤ 87.92·10⁻⁶.

The theorem is unconditional given the computer certificate quoted in §2.

## 2. Inputs

**(D) Density bound.** [../density-bound](../density-bound/NOTE.md), Theorem B: for the first m letters,
|D((0,m])| ≤ b·m + O(log m). We use it as the signed prefix bound (D).

**(C) Passage certificate in interval form.** Let a < a′ and let w = K(a, a′] (the factor of K at those positions); it is a
finite smooth word, see [density-bound](../density-bound/NOTE.md) §1, Lemma 1. Place w on top of a 28-level expansion machine
(density-bound §1) in *any* of its 2²⁸ states. Let row 0 be w and row t the output of level 29−t. The rows 14,…,28 are
counted. By the passage lemma (density-bound Lemma 2) and its Theorem A (50 ppm, d = 28, r = 15), the total cost of the word
w from any state is at most B = 3,588,876,400·10⁻⁶ < 3600 for σ = +1, and 3,391,681,950·10⁻⁶ < 3600 for σ = −1. In terms of
the rows I_j = row (28−j) (so I_0 is the last, longest row) with D_j, L_j its discrepancy and length:

  σ Σ_{j=0}^{14} D_j ≤ b Σ_{j=0}^{14} L_j + 3600      (σ = ±1).      (10)

For the rows of K itself (the machine in the state given by K's own phases) the rows are I_j = (P^{28−j}a, P^{28−j}a′]. Other
states give "towers over the same top word with other phases"; (10) holds for all of them.

**Rounding.** For an arbitrary interval I = (u, v] put a = J²⁸(u), a′ = J²⁸(v). Each endpoint of the rows differs from the
corresponding endpoint of the predecessors I_j = (Jʲu, Jʲv] by a bounded amount (at most 2^{29}), so replacing the exact
tower by the one over (a, a′] changes every D_j and L_j, and hence every inequality below, by an absolute constant. We write
O(1) for such constants (they depend only on the fixed number of levels used); the number of intervals is o(N), so all
accumulated errors are o(N).

**(E) Elementary facts about K.** Among any three consecutive letters of K there is a 2, so any m consecutive runs cover at least m + ⌊m/3⌋ letters; hence L_{j+1} ≤ (3/4)L_j + O(1).
A row is the run-length expansion of the next one: 2L_j = 3L_{j+1} + D_{j+1} + O(1) (a run of length k contributes k letters
and (2k−3) to D; the O(1) accounts for partial runs at the two ends).

## 3. Two orientations, and a bound for every single block

**Lemma 1 (complement identity).** Let w be a word over {1,2} and w̄ its complement (1↔2). Expanding w̄ and w from the same
first letter, the discrepancies satisfy D(E(w̄)) = −D(E(w)) + (0 if |w| is even, ±3 if |w| is odd), and the lengths add up to
3|w|. Expanding w from the other first letter negates the discrepancy exactly. (Immediate: runs alternate; the two expansions
carry complementary letters in matching positions, with run lengths k and 3−k.)

**Lemma 2 (two orientations).** For every interval I, with the notation of (10),

  |D_0| + |D_1| + |Σ_{j=2}^{14} D_j| ≤ b Σ_{j=0}^{14} L_j + b|D_1| + O(1).     (11)

*Proof.* Take the tower over the top word for K's own phases. Flipping the phase of level 27 (the penultimate expansion)
leaves the rows I_j, j ≥ 2, unchanged, replaces the row I_1 by its complement (so D_1 ↦ −D_1, L_1 unchanged), and replaces
the last row by the expansion of the complement of I_1 with the same last phase. By Lemma 1 the new last row has length
L_0′ = L_0 − D_1 or L_0 (according to whether the flip is made), so L_0′ ≤ L_0 + |D_1|, and its discrepancy has absolute value
≥ |D_0| − 3; flipping the last phase (level 28) negates D_0′ exactly and leaves its length. Let σ be the sign of Σ_{j≥2}D_j.
Choose the penultimate phase so that σD_1′ = |D_1| and then the last phase so that σD_0′ = |D_0′| ≥ |D_0| − 3. These are towers
over the same top word with other phases, so (10) applies to them:
|D_0| − 3 + |D_1| + |Σ_{j≥2}D_j| ≤ σ(D_0′ + D_1′ + Σ_{j≥2}D_j) ≤ b(L_0′ + Σ_{j≥1}L_j) + 3600 ≤ b(Σ_jL_j + |D_1|) + 3600. ∎

(Flipping any phase above the penultimate one changes all later rows in an uncontrolled way; two orientations is where this
argument stops.)

**Lemma 3 (every block).** For every interval I, |D(I)| ≤ c|I| + O(1), with c = 3b = 150 ppm.

*Proof.* Flip only the last phase: this complements the last row, so D_0 ↦ −D_0 and no length or other row changes. With σ the sign of
Σ_{j≥1}D_j and the last phase chosen so that σD_0′ = |D_0|, (10) gives |D_0| ≤ b Σ_{j=0}^{14}L_j + O(1) for every interval I, hence for I_j in place of I:
|D_j| ≤ b Σ_{i=j}^{j+14}L_i + O(1) (each of these needs predecessors up to depth j+28 ≤ 42). By (E), Σ_{i=j}^{j+14}L_i ≤ 4L_j + O(1),
so |D_j| ≤ 4bL_j + O(1) for 1 ≤ j ≤ 14. Substituting in 2L_j = 3L_{j+1}+D_{j+1}+O(1) gives L_{j+1} ≤ (2/(3−4b))L_j + O(1), and
Σ_{j=0}^{14}(2/(3−4b))^j < 3 (exact arithmetic, see `check.sh`). Hence Σ_{j=0}^{14}L_j < 3L_0 + O(1) and |D_0| ≤ 3bL_0 + O(1). ∎

(This is the per-block bound that gives V_N ≤ 150 ppm directly; Theorem A improves it on average.)

## 4. Proof of Theorem A

Fix N, a partition into B = o(N) blocks, and a depth M (finally M → ∞ after N → ∞).
Put n_j = JʲN and I^j = (n_{j+1}, n_j], so |I^j| = n_j − n_{j+1}. Write X_j = n_j.

*Geometry of the nesting.* Since 2n_j = 3n_{j+1} + D((0,n_{j+1}]) + O(1) (the first n_{j+1} runs cover P(n_{j+1}) ∈ (n_j − 2, n_j]),
(D) gives, for each fixed j,

  q X_j − o(N) ≤ X_{j+1} ≤ r X_j + o(N).                                     (14)

*Common subdivision.* For every cut m of the partition lying in the interior of I^j, 0 ≤ j ≤ M, the point P^j(m) lies in I^0
(because m > Jʲ(JN) ⇔ Pʲ(m) > JN and m ≤ JʲN ⇔ Pʲ(m) ≤ N). Collect these points together with n_1 and N: they cut I^0 into
T = o(N) cells (x_l, x_{l+1}] (at most (M+1)(B+1) of them). The J^i-predecessors of the cells tile I^i, and since J^j(P^j m) = m
every designated cut of I^i is a cell boundary there. Let C^i_l be the cell of I^i with index l and let
Y_i be the vector of D(C^i_l), l = 0,…,T−1. Put v_i = ‖Y_i‖₁ and u_i = ‖Σ_{k=2}^{14}Y_{i+k}‖₁ (ℓ¹-norm of the vector sum).
Every block is a union of cells of the I^i it meets, so by the triangle inequality

  Σ_I |D(I)| ≤ Σ_{i=0}^{M} v_i + n_{M+1} + O(M B).                           (15)

(the cells of the inner prefix (0, n_{M+1}] are bounded by their length).

*Inequalities.* Apply Lemma 2 to every cell C^i_l as terminal interval and sum over l. Using |D(C)| ≤ c|C| + O(1) (Lemma 3)
for the term b|D_1| and the fact that Σ_l |C^{i+k}_l| = |I^{i+k}|,

  v_i + v_{i+1} + u_i ≤ b(X_i − X_{i+15}) + bc(X_{i+1} − X_{i+2}) + o(N) ≤ b X_i + o(N).    (17)

The last step needs c X_{i+1} ≤ X_{i+15} + o(N), true because X_{i+15} ≥ q^{14}X_{i+1} − o(N) by (14) and q^{14} > c (exact
arithmetic). Since Y_{i+2} = (Σ_{k=2}^{14}Y_{i+k}) − (Σ_{k=2}^{14}Y_{i+1+k}) + Y_{i+15}, the triangle inequality gives

  v_{i+2} ≤ u_i + u_{i+1} + v_{i+15}.                                         (18)

Also v_i ≤ cX_i + o(N) by Lemma 3. These inequalities compare signs in actual nested intervals; they do not replace the signed
vectors by an arbitrary choice of row signs.

*Dual certificate.* Let a_j and z_j (j ≥ 0) be given by the following numerators over 40, with a_j = 20/40 for j ≥ 12 and z_j = 0 for j ≥ 12:

| j | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 40·a_j | 40 | 7 | 26 | 14 | 16 | 20 | 8 | 24 | 16 | 14 | 20 | 12 |
| 40·z_j | 7 | 0 | 10 | 4 | 12 | 8 | 0 | 10 | 6 | 8 | 12 | 0 |

They satisfy a_j ≥ z_j + z_{j−1} and a_j + a_{j−1} + z_{j−2} ≥ 1 for all j (a_{−1} = z_{−1} = z_{−2} = 0); `check.sh` verifies this in exact arithmetic.
Multiply (17) by a_j, multiply (18) (rewritten as v_{j+2} − u_j − u_{j+1} ≤ v_{j+15} ≤ cX_{j+15} + o(N)) by z_j, and add over j ≤ M−16
(all nonzero z_j have j ≤ 10, so the indices involved are ≤ 25 ≤ M). The coefficient of each u_j on the left is a_j − z_j − z_{j−1} ≥ 0 and
that of each v_j (j ≤ M−16) is a_j + a_{j−1} + z_{j−2} ≥ 1; all unused terms are ≥ 0 and are dropped. Hence

  Σ_{j=0}^{M−16} v_j ≤ b Σ_j a_j X_j + c Σ_j z_j X_{j+15} + o(N),

and with X_j ≤ r^j N + o(N) from (14),

  Σ_j v_j ≤ N·[ b( Σ_{j=0}^{11} a_j r^j + r^{12}/(2(1−r)) ) + c Σ_{j=0}^{11} z_j r^{j+15} ] + o(N) = 87.91027556…·10⁻⁶·N + o(N).

The remaining terms satisfy Σ_{j=M−15}^{M} v_j + n_{M+1} ≤ n_{M−15} ≤ r^{M−15}N + o(N) (each v_j ≤ |I^j|). Together with (15), N → ∞ and then M → ∞, this gives limsup V_N ≤ 87.9103…·10⁻⁶ < 87.92·10⁻⁶. ∎

## 5. Remarks

* **Units.** All constants are in discrepancy units. The block mean of |frequency of 2s − ½| is half of V_N, 43.96·10⁻⁶.
* **Not optimal.** The method does not give exactly 87.92. The referee's independent solution of the linear program built from
  (17), (18) is 87.704 ppm, and the optimum of the underlying vector problem (over all cell vectors, truncated at 26 levels) is
  about 84.99 ppm; with the same inputs it cannot go below about 84.97 ppm. The dual certificate above is a rational certificate
  that is easy to check, not the best one. (These LP values were computed by the referee and are not reproduced by `check.sh`.)
* **What the theorem does and does not say.** It bounds the *mean over blocks* of the absolute discrepancy. It does not change
  the signed prefix interval [0.499975, 0.500025] of the [density-bound](../density-bound/NOTE.md) result, and does not prove
  that the frequency of 2s exists.
* **Context.** The in-house per-block bound (Lemma 3) is 150 ppm; for the whole prefix the signed bound is 50 ppm; Theorem A is the
  first bound between them for the mean absolute value. A per-factor bound of this kind with a constant of about 160 ppm also
  follows from the published cycle-ratio bounds of Chvátal and Nilsson (Chvátal, *Notes on the Kolakoski sequence*, DIMACS
  Technical Report 93-84 (1993); Nilsson, *Letter frequencies in the Kolakoski sequence*, Acta Phys. Polon. A 126 (2014),
  549–552) by the flip automorphism, as a reading of those papers rather than a statement in them. We found no earlier
  treatment of block sums of |D(I)| over o(N)-cuttings, nor of subsequential limits of P(⌊Nx⌋)/N.
* **Consequences stated in the refereed source (not proved here).** For every locally uniform subsequential limit f of
  P(⌊Nx⌋)/N, ∫₀^X|2f′ − 3| ≤ 87.92·10⁻⁶ X; and if f(f(x)) = 9x/4 every secant of f satisfies |2(f(y)−f(x))/(y−x) − 3| ≤ 77.36·10⁻⁶.

## References

* [density-bound](../density-bound/NOTE.md): the 50 ppm certificate (input (C)) and the density bound (D).
* V. Chvátal, *Notes on the Kolakoski sequence*, DIMACS Technical Report 93-84 (1993).
* J. Nilsson, *Letter frequencies in the Kolakoski sequence*, Acta Phys. Polon. A 126 (2014), 549–552.
