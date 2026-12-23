# Block discrepancy of the Kolakoski sequence: any o(N) cutting has mean |#2 − #1| at most 82.09 ppm

Author: Johnny Paglino

**Abstract.** Let K = 1,2,2,1,1,2,1,2,2,1,… be the Kolakoski sequence. Cut the first N letters into m(N) = o(N) consecutive
blocks, in any way, even depending on K. We prove that the sum over the blocks of the absolute difference |#2 − #1|
between the numbers of 2s and 1s is at most (82.09·10⁻⁶ + o(1))·N. Equivalently, the length-weighted mean over blocks of
|frequency of 2s − ½| is at most 41.05·10⁻⁶ in the limit. For each single long block the bound is 100·10⁻⁶; this is Theorem C of
the [density bound](../density-bound/NOTE.md), and it holds for every smooth word. The improvement on average uses K's own nesting
and a linear-programming (dual) certificate that branches on signs and keeps the sign of every cell (§5; 50 leaves).
Theorem C rests on a second exhaustive search. Without that search we have 150·10⁻⁶ for a single block (Lemma 3(b)); with
this constant the same proof gives 84.81·10⁻⁶ on average (63 leaves, version 2 of this note), and a short rational certificate gives 87.92·10⁻⁶ (§4, version 1). The bound for the
whole prefix, 50·10⁻⁶ (density bound, Theorem B), is stronger and is not changed. The result is computer-assisted: its computational
inputs are the two searches of the density-bound note and the dual certificates (checked in seconds by `check.sh`).

**Status.** Computer-assisted. *Refereed (blind):* everything that does not use Theorem C, that is, Lemmas 1, 2 and 3(b), §4, and §5 with
the constant 3b (84.81 ppm). The written-out proof of Lemma 3(b) and the unit-weight form of Theorem A were refereed separately,
with repairs applied; §5 was refereed separately in version 2 (the source argument needed no repairs, and a faithfulness check
of the write-up led to minor wording repairs, applied); the exact constants and the certificate were recomputed, and the search
behind the input certificate was rerun (see the density-bound note).
*New in version 3:* the bound 82.09 ppm, that is, Lemma 3(a), §5 with the constant 2b in place of 3b, and the 50-leaf certificate
`code/variation-100ppm.json`. These were read by a separate blind AI referee, who found no gap; the changes of wording that this referee
asked for were made. The referee recomputed the certificate with a separate program and also found a second certificate from the text of
§5 alone. Theorem C was taken as given in that reading; for its status see the density-bound note.
Keane's conjecture (density ½) is not touched.

**Disclosure.** This result was discovered with AI research tools, directed by the author. The proofs were checked by independent
blind AI referees, and the certificates of this note were recomputed. Theorem C of the density-bound note is an input here; for its status see that note.

---

## 1. Statement and notation

K = K₁K₂K₃… (one-based) is the sequence over {1,2} with K₁ = 1 that equals its own sequence of run lengths. Put
P(n) = K₁+…+K_n, J(n) = max{i : P(i) ≤ n}, so J(P(m)) = m and P(J(n)) ∈ (n−2, n]. The letters of K at positions
(P(i−1), P(i)] form the i-th run, of length K_i. For an interval I of positive integers put

  D(I) = #{t ∈ I : K_t = 2} − #{t ∈ I : K_t = 1} = Σ_{t∈I}(2K_t − 3).

Units are *discrepancy units* (twos minus ones per letter); frequency deviations are half as large. Put
b = 1/20000 (50 ppm), c = 3b, q = 2/(3+b), r = 2/(3−b).

**Theorem A.** For each N let (0, N] be partitioned into consecutive blocks I, their number m(N) being o(N); the partition may
depend on K. Put V_N = (1/N) Σ_I |D(I)|. Then limsup_N V_N ≤ 82.09·10⁻⁶.

The theorem is unconditional given three computer results: the two searches quoted in §2, (C) and (S), and the dual certificate
`code/variation-100ppm.json` of §5, checked by `check.sh`. Without (S) the proof gives 84.81·10⁻⁶, with the certificate
`code/variation.json` in place of the other one.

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

**(S) Every smooth word.** [../density-bound](../density-bound/NOTE.md), Theorem C (version 2 of that note): for every finite smooth
word w, |#2 − #1| ≤ 10⁻⁴·|w| + 2769. It comes from a second search, with 26 levels and only the last row counted. Its proof uses
nothing from the present note. In §§3–5 it is used only through Lemma 3(a).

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
3|w|. Expanding w from the other first letter negates the discrepancy exactly. (From the same first letter,
the i-th runs of the two expansions have the same letter and lengths k and 3 − k. So their signed lengths add up to 3 times an
alternating sum of signs, which is 0 for |w| even and ±3 for |w| odd. Changing only the first letter complements the whole output.)

**Lemma 2 (two orientations).** For every interval I, with the notation of (10),

  |D_0| + |D_1| + |Σ_{j=2}^{14} D_j| ≤ b Σ_{j=0}^{14} L_j + b|D_1| + O(1).     (11)

*Proof.* Take the tower over the top word for K's own phases. Flipping the phase of level 2 (the penultimate expansion)
leaves the rows I_j, j ≥ 2, unchanged, replaces the row I_1 by its complement (so D_1 ↦ −D_1, L_1 unchanged), and replaces
the last row by the expansion of the complement of I_1 with the same last phase. By Lemma 1 the new last row has length
L_0′ = L_0 − D_1 or L_0 (according to whether the flip is made), so L_0′ ≤ L_0 + |D_1|, and its discrepancy has absolute value
≥ |D_0| − 3; flipping the last phase (level 1) negates D_0′ exactly and leaves its length. Let σ be the sign of Σ_{j≥2}D_j (σ = +1 if the sum is 0).
Choose the penultimate phase so that σD_1′ = |D_1| and then the last phase so that σD_0′ = |D_0′| ≥ |D_0| − 3. These are towers
over the same top word with other phases, so (10) applies to them:
|D_0| − 3 + |D_1| + |Σ_{j≥2}D_j| ≤ σ(D_0′ + D_1′ + Σ_{j≥2}D_j) ≤ b(L_0′ + Σ_{j≥1}L_j) + 3600 ≤ b(Σ_jL_j + |D_1|) + 3600. ∎

(Flipping any phase above the penultimate one changes all later rows in an uncontrolled way; two orientations is where this
argument stops.)

**Lemma 3 (every block).** For every interval I:
(a) |D(I)| ≤ 2b|I| + 2769, where 2b = 100 ppm;
(b) |D(I)| ≤ c|I| + O(1), where c = 3b = 150 ppm. The proof of (b) does not use the second search (S).

*Proof of (a).* The word K(I) is a factor of K, so it is finite smooth ([density-bound](../density-bound/NOTE.md), Lemma 1). Apply (S). ∎

*Proof of (b).* Flip only the last phase: this complements the last row, so D_0 ↦ −D_0 and no length or other row changes. With σ the sign of
Σ_{j≥1}D_j (σ = +1 if the sum is 0) and the last phase chosen so that σD_0′ = |D_0|, (10) gives |D_0| ≤ b Σ_{j=0}^{14}L_j + O(1) for every interval I, hence for I_j in place of I:
|D_j| ≤ b Σ_{i=j}^{j+14}L_i + O(1) (each of these needs predecessors up to depth j+28 ≤ 42). By (E), Σ_{i=j}^{j+14}L_i ≤ 4L_j + O(1),
so |D_j| ≤ 4bL_j + O(1) for 1 ≤ j ≤ 14. Substituting in 2L_j = 3L_{j+1}+D_{j+1}+O(1) gives L_{j+1} ≤ (2/(3−4b))L_j + O(1), and
Σ_{j=0}^{14}(2/(3−4b))^j < 3 (exact arithmetic, see `check.sh`). Hence Σ_{j=0}^{14}L_j < 3L_0 + O(1) and |D_0| ≤ 3bL_0 + O(1). ∎

(So V_N ≤ 100 ppm directly from (a), and 150 ppm from (b); Theorem A improves this on average. Both parts are applied below only
to intervals of K. The rows of the flipped towers in Lemma 2 are bounded through (10) alone.)

## 4. A first bound: 87.92 ppm

This section is the proof of version 1. It uses Lemma 3(b), not the second search. Its geometry and its common subdivision are used again in §5.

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

*Inequalities.* Apply Lemma 2 to every cell C^i_l as terminal interval and sum over l. Using |D(C)| ≤ c|C| + O(1) (Lemma 3(b))
for the term b|D_1| and the fact that Σ_l |C^{i+k}_l| = |I^{i+k}|,

  v_i + v_{i+1} + u_i ≤ b(X_i − X_{i+15}) + bc(X_{i+1} − X_{i+2}) + o(N) ≤ b X_i + o(N).    (17)

The last step needs c X_{i+1} ≤ X_{i+15} + o(N), true because X_{i+15} ≥ q^{14}X_{i+1} − o(N) by (14) and q^{14} > c (exact
arithmetic). Since Y_{i+2} = (Σ_{k=2}^{14}Y_{i+k}) − (Σ_{k=2}^{14}Y_{i+1+k}) + Y_{i+15}, the triangle inequality gives

  v_{i+2} ≤ u_i + u_{i+1} + v_{i+15}.                                         (18)

Also v_i ≤ cX_i + o(N) by Lemma 3(b). These inequalities compare signs in actual nested intervals; they do not replace the signed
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

## 5. Proof of Theorem A: keeping the sign of every cell (82.09 ppm)

Section 4 adds each inequality over all cells before optimizing, so only norms of cell vectors survive. Here each cell keeps
its own signed sequence through the optimization, and the cells are added only at the end.

Let κ = 2 or κ = 3. By Lemma 3, |D(I)| ≤ κbL + O(1) for every interval I of length L: this is part (a) for κ = 2 and part (b) for κ = 3.
The proof is the same for both values. κ = 2 gives Theorem A; κ = 3 gives the bound 84.81 ppm of version 2, without (S).
Put r̃ = 2/(3−κb), that is 20000/29999 for κ = 2 and 40000/59997 for κ = 3; A = Σ_{j=0}^{14} r̃^j, q = 40000/60001 (as in §1) and n = 24.
Note r = 2/(3−b) < r̃.

**One cell.** Let C be an interval with predecessors C_j = Jʲ(C) (C_0 = C), D_j = D(C_j), L_j = |C_j|, for 0 ≤ j ≤ 38.
By Lemma 3, |D_{j+1}| ≤ κbL_{j+1} + O(1), and with 2L_j = 3L_{j+1} + D_{j+1} + O(1) this gives L_{j+1} ≤ r̃L_j + O(1); hence
L_j ≤ r̃^jL_0 + O(1) and Σ_{i=0}^{14} L_{j+i} ≤ r̃^jA·L_0 + O(1). Normalize: x_j = D_j/(bAL_0), v_j = |x_j|,
u_j = |Σ_{i=2}^{14} x_{j+i}| for 0 ≤ j ≤ 24. Up to additive O(1) before normalization,

  v_j + (1−b) v_{j+1} + u_j ≤ r̃^j          (0 ≤ j ≤ 24),      (19)
  v_{j+2} ≤ v_{j+15} + u_j + u_{j+1}        (0 ≤ j < 24),      (20)
  v_j ≤ κr̃^j/A                             (0 ≤ j < 39).      (21)

(19) is Lemma 2 applied with C_j as the last row (its b|D_{j+1}| moved to the left). (20) is (18) for one cell: subtract the
signed sums of two consecutive windows. (21) is Lemma 3 with L_j ≤ r̃^jL_0. All of these use predecessors to a bounded depth
(at most 24 + 28 = 52 for κ = 2; at most 38 + 42 = 80 for κ = 3, where the proof of Lemma 3(b) is counted).

*Which intervals.* The constant κb enters twice: in the ratio r̃ (so in A and in the right-hand sides of (19), (21) and (22)) and in (21). Both times Lemma 3 is
applied to the intervals C_j of K itself. The flipped towers occur only inside the proof of Lemma 2. There the lengths of the flipped rows are
known exactly, up to |D_1| and O(1), and the bound is (10), which holds for every state. So no bound for single rows of a flipped tower is needed.

**The certificate.** Consider the maximum of Σ_{j<24} v_j over real x_0,…,x_38, with v_j = |x_j| and
u_j = |Σ_{i=2}^{14} x_{j+i}| (0 ≤ j ≤ 24), subject to (19)–(21). The file
`code/variation-100ppm.json` (κ = 2) or `code/variation.json` (κ = 3) bounds it as follows. Write each absolute value through the two linear inequalities
v_j ≥ ±x_j, u_j ≥ ±Σ x_{j+i} (relaxing in the safe direction). Global sign reversal x ↦ −x preserves every constraint, so
v_0 = x_0 may be fixed. A binary tree branches on the sign of further coordinates (adding v_j = ±x_j); each of its leaves
carries nonnegative integer dual multipliers (scaled by 10¹²) for the linear program at that leaf.

*Format of the files.* An inner node is {"split": j, "branches": [T₊, T₋]}; T₊ adds the row v_j ≤ x_j and T₋ the row v_j ≤ −x_j. A leaf is a list of pairs
[row number, multiplier]. The rows are numbered from 0 in this order. First, for j = 0, …, 24: (19) multiplied by 20000; Σ_{i=2}^{14} x_{j+i} ≤ u_j; −Σ_{i=2}^{14} x_{j+i} ≤ u_j;
and (20) if j < 24. Then, for j = 0, …, 38: x_j ≤ v_j; −x_j ≤ v_j; −u_j ≤ 0; and (21). (For j > 24 the variable u_j occurs nowhere else and is set to 0.)
These are the rows 0–254. Row 255 is v_0 ≤ x_0, and the rows from 256 on are the branch rows on the way from the root to the leaf.

*The bound.* At a leaf, weak duality
bounds the objective by the multipliers' value plus twice the absolute residual in each coordinate, provided every coordinate
has absolute value at most 2. This box holds: by (21), |x_j| ≤ κ/A, which is < 0.67 for κ = 2 and < 1.01 for κ = 3, and by (19) u_j ≤ 1. Let 𝔅 be the largest of
the leaf values (the *certificate value*; it bounds the maximum). The program `code/verify_variation.py` rebuilds every
constraint in integers and fractions, checks every multiplier and every branch, and finds

  50·A·𝔅·(1−q)/(1−r̃^{24}) ≤ 82.083822284 < 82.09   for κ = 2 (50 leaves),      (22)
  50·A·𝔅·(1−q)/(1−r̃^{24}) ≤ 84.807700622 < 84.81   for κ = 3 (63 leaves).      (22′)

For an actual cell, (19)–(21) and the box hold up to O(1/L_0). Apply the leaf multipliers to the unnormalized
inequalities (weak duality with fixed multipliers): Σ_{j<24} |D(C_j)| ≤ bA𝔅·|C| + O(1) for every interval C with |C| ≥ L*, a
fixed constant large enough for the box; the multipliers and tree are fixed, so the O(1) is uniform. A cell with |C| < L* costs
Σ_{j<24} L_j = O(1).

**Summing.** Fix N and the partition, and let n_j = JʲN, I^j = (n_{j+1}, n_j] as in §4. For k = 0, 1, …, K−1 form the
*packet* of annuli I^{24k}, …, I^{24k+23}: push every partition cut interior to one of them up to I^{24k} by the appropriate
power of P, together with the end points, and cut I^{24k} into cells; as in §4 these are o(N) cells whose J-predecessors
tile the 24 annuli and contain every partition cut there as a cell boundary. Apply the one-cell bound to each cell and add:
the 24 annuli of the packet contribute at most bA𝔅·|I^{24k}| + o(N). By (14), |I^{24k}| ≤ (1−q)n_{24k} + o(N) and
n_{24k} ≤ r^{24k}N + o(N) ≤ r̃^{24k}N + o(N). Every block is a union of cells and of a piece of the inner prefix (0, n_{24K}],
so by the triangle inequality

  Σ_I |D(I)| ≤ bA𝔅(1−q)N Σ_{k<K} r̃^{24k} + r̃^{24K}N + o(N) ≤ bA𝔅(1−q)N/(1−r̃^{24}) + r̃^{24K}N + o(N).

With b·10⁶ = 50, (22), N → ∞ and then K → ∞: limsup V_N ≤ 82.083822284·10⁻⁶ < 82.09·10⁻⁶.
With κ = 3 and (22′) in place of (22) the bound is 84.807700622·10⁻⁶ < 84.81·10⁻⁶, and (S) is not used. ∎

*Provenance.* Both certificates were found with an LP solver (SciPy); checking them needs only the Python standard library.


## 6. Remarks

* **Units.** All constants are in discrepancy units. The block mean of |frequency of 2s − ½| is half of V_N: 41.05·10⁻⁶ (without (S): 42.41·10⁻⁶ by §5 and 43.96·10⁻⁶ by §4).
* **Signs per cell.** §4 sums each inequality over the cells first and then works with ℓ¹ norms of cell vectors; §5 keeps
  one signed sequence per cell and sums last. The finer problem has a smaller value: already with the same inputs (κ = 3), §5's 84.81 is below the ≈ 84.97 floor of
  the vector problem described in the next remark.
* **Not optimal (§4).** The method of §4 does not give exactly 87.92. The referee's independent solution of the linear program built from
  (17), (18) is 87.704 ppm, and the optimum of the underlying vector problem (over all cell vectors, truncated at 26 levels) is
  about 84.99 ppm; with the same inputs it cannot go below about 84.97 ppm. The dual certificate above is a rational certificate
  that is easy to check, not the best one. (These LP values were computed by the referee and are not reproduced by `check.sh`.)
* **How sharp §5 is.** For κ = 2 a floating-point solution of the problem (19)–(21) with 24 rows per packet has the value 82.0838 ppm, and 82.0828 ppm
  with 30 rows. So (22) is close to the best that these inequalities give. A clear improvement needs a new inequality or better inputs.
  (These values are not reproduced by `check.sh`.)
* **What the theorem does and does not say.** It bounds the *mean over blocks* of the absolute discrepancy. It does not change
  the signed prefix interval [0.499975, 0.500025] of the [density-bound](../density-bound/NOTE.md) result, and does not prove
  that the frequency of 2s exists.
* **Context.** The per-block bound (Lemma 3) is 100 ppm, or 150 ppm without (S); for the whole prefix the signed bound is 50 ppm; Theorem A lies between
  them, for the mean absolute value. A per-factor bound of this kind with a constant of about 160 ppm also
  follows from the published cycle-ratio bounds of Chvátal and Nilsson (Chvátal, *Notes on the Kolakoski sequence*, DIMACS
  Technical Report 93-84 (1993); Nilsson, *Letter frequencies in the Kolakoski sequence*, Acta Phys. Polon. A 126 (2014),
  549–552) by the flip automorphism, as a reading of those papers rather than a statement in them. We found no earlier
  treatment of block sums of |D(I)| over o(N)-cuttings, nor of subsequential limits of P(⌊Nx⌋)/N.
* **Consequences stated in the refereed source (not proved here).** For every locally uniform subsequential limit f of
  P(⌊Nx⌋)/N, ∫₀^X|2f′ − 3| ≤ 87.92·10⁻⁶ X (the source used the version-1 constant); and if f(f(x)) = 9x/4 every secant of f satisfies |2(f(y)−f(x))/(y−x) − 3| ≤ 77.36·10⁻⁶.

## References

* [density-bound](../density-bound/NOTE.md): the 50 ppm certificate (input (C)), the density bound (D), and Theorem C on all smooth words (input (S)).
* V. Chvátal, *Notes on the Kolakoski sequence*, DIMACS Technical Report 93-84 (1993).
* J. Nilsson, *Letter frequencies in the Kolakoski sequence*, Acta Phys. Polon. A 126 (2014), 549–552.
