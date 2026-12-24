# An average condition on the expansion tree of the Kolakoski sequence under which its 2s have a density

**Author:** Johnny Paglino

*Version 1.1 (24 December 2026). It adds Sections 8 and 9, on one sampling law and on conflicts, to version 1 of the same day.*

**Abstract.** Let K = 1221121221… be the Kolakoski sequence, which starts with 1 and equals its own run-length sequence. Whether the letter 2 has a density in K is open. Expand the second letter of K again and again inside K and cut each image into pieces of at most two letters, as in [OP]. Let γ̃_a² be the largest mean square difference between the biases (#2−#1)/length of the two parts of a cut after a more expansions, where the cuts are weighted by the number of letters below them at any later level. Suppose that Σ_a a^{3/2}γ̃_a² < ∞. **This is open for K; we do not even know whether γ̃_a → 0.** Then a random piece follows the bias of the whole prefix at all large heights at once, with probability close to 1, and 2 has a density d in K. If d ≠ 1/2, then for each ε > 0 all but a share ε of the cuts have columns in one finite set; this is weaker than morphicity. In a tree model the exponent 3/2 cannot be lowered in the main estimate. The density and the finite sets also follow from a second open condition, in which one samples and reads on the same level. If the mean square gaps of this kind decay exponentially and, at infinitely many lengths, a word that starts in K at cuts of both parities occurs early enough, then d = 1/2; both hypotheses are open. Without hypothesis, γ̃_a is not O(θ^a) for any θ < 0.666; this uses a computer-assisted bound of Chvátal.

**Status.** All results are proved here by hand, from the imports named. **The conditions (C), (D′), Σ_hΔ_h < ∞, (8.1) and both hypotheses of Theorem 8 below are open for K.** They are averages, but (C) and (D′) ask for faster decay than the worst-case condition of [OP]. Taken from our notes: the tree and its elementary properties [OP, §§1.2, 5] and the sign rule [OP, Lemma 9], re-proved where they are short. Proposition 5(i), (ii) is computer-assisted through [Ch] and uses [NA, Lemma 3.2]. Theorem 8(b) is by hand with the constant 5/3, and computer-assisted through [BD] with 1.500075. Remarks 4 and 5 after Theorem 8 use these two imports. No other proof uses a computation.
- *Sources.* Theorems 1(ii) and 2 were first proved with the weight a² in an unpublished write-up made with AI research tools. A second AI reader rebuilt both proofs, found no false step, gave the repair now in step 4 of Section 4, and lowered the weight to a^{3/2}. The weight a^{3/2} was found twice, independently, by this reader and by another AI tool, whose shorter proof is the model for Section 3; a third reader rebuilt it. Theorem 3 comes from a further AI write-up, read by a reader, who also proposed the condition (C). The model of Section 6 is from the second tool; a reader rebuilt it and gave one repair, included here. Proposition 5 is from a separate AI write-up; a second AI reader rebuilt it and gave the present form, with Hankel determinants, and the blind referee below read it again. Theorem 6 was found twice, independently: by an AI reader, under a stronger condition, and by a second AI tool, whose coupling proof is printed. Proposition 7 is from an AI write-up, repaired by two readers. Theorem 8 is from an AI write-up that builds on an earlier unpublished inequality; a second AI reader rebuilt it, proved the general criterion (a) and gave the present form.
- *Reading of version 1.* An independent blind AI referee read the whole text of version 1 line by line and rebuilt every proof in it, with most care the drift in Section 3 for all sampling levels, the laws used in each step, Theorem 3, the model of Section 6 and Proposition 5. The referee compared the statements quoted from our notes with their sources, but did not open [Ch], [DP] and [HM]. No false step was found in the proofs of Theorems 1 to 3. One sentence in the construction of Section 6 was wrong and is corrected, and in Proposition 5(i) the range −1 ≤ m ≤ 1 was missing and is added. These repairs, the cuts and the new wording were not read again.
- *Reading of Sections 8 and 9.* The blind AI referee of version 1 also read the new sections, by hand and without the earlier write-ups, and rebuilt the proofs of Theorem 6, Proposition 7 and Theorem 8, with most care the laws and levels in each step, the coupling, the finite set of types for all n ≥ j, and the constant in (9.2). No false step was found. The statements quoted from [EF], [CE] and [BD] were compared with their sources. None of the works outside this repository was opened by the referee. The referee's repairs concern wording, the description of the numbers, one credit, and the paragraph on (D′) after Theorem 8; they and the new abstract were not read again.
- *Numbers.* In the reading of version 1 the referee ran the check scripts of that version, tested the model on small blocks, and recomputed with a separate program the columns x_a, rms(s=1), "all" and "j ≥ 8" of the table in Section 7, the two fitted factors, the quotient 1.055, and the comparison of γ̃ with γ̄. The column "root" and the shares of random pieces were not recomputed. **No number of Section 8 was recomputed by the referee**, who only compared the table with the saved output. For the quotients up to level 55 the lengths were found in two ways, by jumps and directly on K, and the averages by one program; those of the levels 56 to 77 rest on the jumps alone. Neither long run was repeated by a reader. The shorter runs in `check.sh` give the same table for the ages 12 to 36. Up to level 38, 239 of the quotients agree to five decimals with an earlier separate program.

**Disclosure.** These results were discovered with AI research tools, directed by the author. For the checking of the proofs see the status.

---

## 1. Setting and results

### 1.1 The tree at cut 1

One *expansion* of a word over {1,2} replaces each letter by a run of that length, with 1s and 2s in turn; the first letter is free. E_h(u; y) is the word obtained from u by h expansions with first letters y₁, …, y_h. The *bias* is β(w) = (#2−#1)/|w|. K is its own expansion with first letter 1. Let P(x) = K₁+…+K_x; the *cut* x is the place after x letters. For U = K(p, q] its t-th image is U_t = K(P^t(p), P^t(q)] = E_t(U; c(p)), where c(p) = (K_{P^i(p)+1})_{i≥1} is the *column* of the cut p. Since the length of an expansion is the letter sum,

  |U_{t+1}| = |U_t|·(3+β(U_t))/2.                        (1.1)

*Sign rule:* changing only y_h replaces E_h(u; y) by its complement (1 ↔ 2), so the bias changes sign.

The tree [OP, §1.2]: a *piece* is an occurrence of 2, 11, 12 or 21; the root is K(1, 2] = K₂; the children of a piece U are the pieces of U₁: 2 → 11 or 2|2, 11 → 12 or 21, 12 → 12|2 or 2|11, 21 → 2|21 or 11|2. The pieces at depth j partition K(1, N_j], N_j = P^j(2), and the root is its own left child. Put A_j = N_j − 1. The *type* of a vertex is its word and the column of its left cut. For a vertex V with piece U let L_h(V) = |U_h| and F_h(V) = β(U_h); M_h = F_h(root) = β(K(1, N_h]). The type determines all L_h and F_h.

For a vertex v with two children (a *split*) let L, R be its parts, g(v, a) = β(L_a)−β(R_a), G(v, a) = |g(v, a)| and π_a(v) = |L_a|/(|L_a|+|R_a|), the share of the left part after a steps. For a vertex with one child put G = 0 and π = 1.

### 1.2 The laws and the averages

**Law Q_n** (n ≥ 0): a uniform letter of K(1, N_n]. For j ≤ n, V_j is the vertex at depth j whose (n−j)-th image contains it, so Q_n(V_j = v) = L_{n−j}(v)/A_n. Under Q_n, given V_j = v, V_{j+1} is the left child with probability π_{n−j−1}(v).

  γ̃_a² = sup { E_{Q_n} G(V_j, a)² : j ≥ 0, n ≥ j+1 },
  γ̄_a² = sup { E_{Q_n} G(V_j, a)² : j ≥ 0, j+1 ≤ n ≤ j+a+1 }.

**Change of law.** Both suprema are over the depth j of the split and over the sampling level n: for γ̃ every level below the split, for γ̄ only the levels up to the one at which the gap is read. So γ̄_a ≤ γ̃_a. The root is on every path, so γ̄_a ≥ G(root, a) = |M_a − m_a|, where m_a is the bias of the row K(N_a, N_{a+1}]. A fixed split v at depth j has Q_{j+1}(V_j = v) ≥ 1/A_{j+1}, so G(v, a) ≤ A_{j+1}^{1/2}γ̄_a.

Two conditions, both open for K:

  (C) Σ_{a≥0} (1+a)^{3/2}·γ̃_a² < ∞,  (D′) Σ_{a≥0} (1+a)^{3/2}·γ̄_a² < ∞.

(C) implies (D′), and each implies Σγ̄_a < ∞ by Cauchy–Schwarz.

### 1.3 Results

> **Theorem 1 (one random piece follows the root).** (i) Suppose (C). There are numbers θ(D) → 0, depending only on (γ̃_a), such that for all n ≥ w ≥ 0, D ≥ 1 and 0 < κ ≤ 1,
>
>   Q_n( |F_h(V_w) − M_{h+w}| > κ for some h ≥ D ) ≤ κ^{−2}θ(D).
>
> (ii) Under (D′) the same holds for n = w, with θ depending only on (γ̄_a).

> **Theorem 2.** Suppose (D′). Then 2 has the density (1+m)/2 in K, m = lim M_h. If m ≠ 0, then for every ε > 0 there is a finite set S_ε of columns such that for all large N at most εN of the cuts 1 ≤ x ≤ N have c(x) ∉ S_ε. So every limit law of the column of a uniform cut x ≤ N is purely atomic.

> **Theorem 3.** Suppose (C) and m ≠ 0, and let λ = (3+m)/2.
> - (a) For each δ > 0 one finite set T_δ of types carries V_w with Q_n-probability ≥ 1−δ, for all n ≥ w ≥ 0.
> - (b) A_h/λ^h tends to a limit in (0, ∞).
> - (c) For each ε > 0 there is C_ε such that for all n, N ≥ 1, for all but εN of the cuts 0 ≤ x < N the word K(x, x+n] occurs in K₁…K_{⌈C_εn⌉}.

> **Proposition 4 (a limit of the argument, in a model).** There is a tree with real masses that satisfies every identity used in the proof of Theorem 1, with M_h = 0 for all h and Σ(1+a)^pγ̃_a² < ∞ for every p < 3/2, in which the conclusion of Theorem 1 fails, already for n = w. See Section 6.

Theorem 6 and Proposition 7, on a condition with one sampling law, are in Section 8; Theorem 8, on conflicts and density 1/2, is in Section 9; Proposition 5, on how fast the gaps can decay, is in Section 10.

### 1.4 What this does not say

- **(C) and (D′) are not known for K**, not even γ̄_a → 0. Nor is the condition Σ_hΔ_h < ∞ of Theorem 6, or the inequality (8.1). In Theorem 8 both hypotheses are open, the decay of the averages and the early conflicts.
- *No density 1/2, no morphicity.* A morphic biased K is allowed. What separates Theorems 3 and 6 from morphicity is said in Section 10.
- *Not a gain in rate.* For γ̃_a ≍ a^{−q}, (C) needs q > 5/4, while the worst-case condition of [OP] needs x_t = o(1/t).
- *Not arbitrarily fast.* The averages γ̄_a cannot be O(θ^a) for any θ < 0.666 (Proposition 5). In the data of Section 7 they fall by a factor of about 0.78 per level.
- *Proposition 4 is not about K.* Its tree does not follow the rules of K. It says nothing about whether density needs (D′), nor about one exceptional path: it shows only that masses and mean squares alone cannot give Theorem 1 with an exponent below 3/2.
- *Numbers.* All numbers in Sections 7 and 8 are floating point. What was recomputed by a separate program, and what was not, is said in the status.

### 1.5 Credit

- The method of orthogonal increments for a uniform site is that of [OM, Theorem 1], with worst-case constants there and averages here. The tree, the shares and the sign rule are from [OP]. Theorem 2 has the plan of [OP, §6] and [RM, §6], without Theorem 2 of [OP] and with a weaker end.
- Purely atomic laws of types also occur in [BF, Proposition 4.1], for regular biased fixed laws; we know no example of such a law.
- Kolmogorov's maximal inequality is standard. So are Hadamard's inequality, Kronecker's criterion and Fatou's lemma, used in Proposition 5. In our own notes and in a short search of the literature (arXiv and web, 24 December 2026) we did not find Theorems 1–3 or Proposition 4; the nearest results we saw are the uniqueness of g-measures under square summable variations [JÖ], where the exponent 2 is sharp [BHS], and the convergence of Fⁿ/λⁿ for positive recurrent countable matrices F [BJS, Theorem 7.2], which has the form of Theorem 3(b) but takes recurrence as a hypothesis. Choosing a path with probability proportional to the mass below it is the standard size-biased path of branching processes and cascades [L, WW]. For Proposition 5 we searched only our own notes; for Theorems 6 and 8 and Proposition 7 we compared only with some of our own notes and made no search outside. Maximal couplings are standard. That early conflicts together with small gaps force density 1/2 is from [EF, Theorems 4 and 10]. New in Theorem 8 are the averages in place of the largest gaps, the trade between the power B and the decay, and that the lengths may be sparse.

## 2. Tools

**The path identity.** Let W = V_w, and let v be a split on the path at depth j, with *label* r = w−j−1. Then for h ≥ 0

  F_h(W) − M_{h+w} = Σ_{v on the path} (1_left(v) − π_{r+h}(v))·g(v, r+h),            (2.1)

where 1_left(v) = 1 if the path goes to the left child. Indeed the (r+h+1)-th image of v is the union of the (r+h)-th images of its parts, so passing to the part changes the bias by (1−π)g or −πg; vertices with one child change nothing [OP, (5.4)]. (Numerically the identity holds to 2·10⁻¹⁶ on 10⁶ letters for w = 8.)

**The shares.** For a split v and i ≥ 0,

  |π_{i+1}(v) − π_i(v)| ≤ G(v, i)/8.                       (2.2)

By (1.1), π_{i+1} − π_i = π_i(1−π_i)(β(L_i) − β(R_i))/(3+β̄), with β̄ the mean of the two biases weighted by π_i; and π(1−π) ≤ 1/4, 3+β̄ ≥ 2.

**Signs fix the type** [OP, Lemma 9]. If F_h(V) ≠ 0 has one sign σ for all h ≥ h₀ ≥ 1, the type of V is determined by its word, the first h₀−1 letters of its column and σ, by the sign rule. So such vertices have at most 4·2^{h₀−1} types for each σ.

## 3. Proof of Theorem 1

Fix n = w+s ≥ w; all expectations are under **Q_n**, W = V_w. For the split on the path at depth j put r = w−j−1 and g_{r,i} = G(V_j, r+i), i ≥ 0. As n ≥ j+1,

  E g_{r,i}² ≤ γ̃²_{r+i}  for all i ≥ 0,  and E g_{r,i}² ≤ γ̄²_{r+i} if s = 0,

the second because then j+1 ≤ n ≤ j+(r+i)+1. Write γ for γ̃ in (i) and for γ̄ in (ii), B_I = Σ_{a≥I}γ_a², z_I = I^{3/4}B_I^{1/2}, t_A = Σ_{a≥A}γ_a. Below H, I, R run over 1, 2, 4, … only. Since Σ_{I≤a<2I}γ_a ≤ I^{1/2}B_I^{1/2} = I^{−1/4}z_I, we have t_A ≤ Σ_{I≥A/2}I^{−1/4}z_I.

Under Q_n the path at V_j goes left with probability π_{r+s}(V_j). By (2.1), F_h(W) − M_{h+w} = Z(h) + R(h), where Z(h) has the factors 1_left − π_{r+s} and R(h) the factors π_{r+s} − π_{r+h}.

*The martingale part.* Given V_j, the term of depth j in Z(h) has conditional mean 0 and the earlier terms are functions of V_j. So E Z(h)² ≤ (1/4)Σ_r γ²_{r+h} ≤ B_h/4. By Chebyshev and a union over all h ≥ D,

  Q_n(|Z(h)| > κ/2 for some h ≥ D) ≤ κ^{−2}Σ_{h≥D}B_h ≤ κ^{−2}Σ_{a≥D}(1+a)γ_a².

*The drift on one block H ≤ h < 2H.* By (2.2), |π_{r+s} − π_{r+h}| ≤ (1/8)(X_r + X'_r) with X_r = Σ_{i<2H}g_{r,i} and X'_r = Σ_{i≥2H}g_{r,i}; if s < 2H, X'_r is not needed. Also g_{r,h} ≤ Y_r with Y_r² = Σ_{H≤k<2H}g_{r,k}². So for all h in the block at once

  |R(h)| ≤ (1/8)Σ_r (X_r + X'_r)·Y_r.

*Near part.* By Cauchy–Schwarz in r and then in probability, E Σ_rX_rY_r ≤ ‖(Σ_rX_r²)^{1/2}‖₂·(EΣ_rY_r²)^{1/2}. The second factor is at most (HB_H)^{1/2} = H^{−1/4}z_H. In L² of (path law) × (counting measure on r) the column i has norm at most B_i^{1/2}; the columns 0 and I ≤ i < 2I, I ≤ H, give ‖(Σ_rX_r²)^{1/2}‖₂ ≤ B_0^{1/2} + Σ_{I≤H}I·B_I^{1/2} = B_0^{1/2} + Σ_{I≤H}I^{1/4}z_I. So

  E Σ_rX_rY_r ≤ z_H·[H^{−1/4}B_0^{1/2} + Σ_{I≤H}(I/H)^{1/4}z_I].

*Far part* (only for s ≥ 2H). Here Minkowski is used for each r separately: ‖X'_r‖₂ ≤ t_{r+2H}, so E X'_rY_r ≤ t_{r+2H}‖Y_r‖₂. Group r by r+1 ∈ [R, 2R). Then r+2H ≥ max(R, H) =: M, every age r+k (H ≤ k < 2H) is ≥ M and occurs for at most min(R, H) pairs (r, k) of the group, so Σ_{r in the group}‖Y_r‖₂² ≤ min(R, H)·B_M, and by Cauchy–Schwarz the group contributes at most t_M·R^{1/2}·(min(R, H)·B_M)^{1/2}. Put ζ_A = Σ_{I≥A}(A/I)^{1/4}z_I for A = 1/2, 1, 2, 4, …, so that t_A ≤ 2A^{−1/4}ζ_{A/2}. The groups with R ≤ H give together at most 2H·t_H·H^{−3/4}z_H ≤ 4z_Hζ_{H/2}; a group with R > H gives at most (H/R)^{1/2}R^{1/4}t_Rz_R ≤ 2(H/R)^{1/2}z_Rζ_{R/2}. So

  E Σ_rX'_rY_r ≤ 4z_Hζ_{H/2} + 2Σ_{R>H}(H/R)^{1/2}z_Rζ_{R/2}.

*Summability.* Σ_Iz_I² = Σ_aγ_a²Σ_{I≤a}I^{3/2} ≤ 2Σ_a(1+a)^{3/2}γ_a² < ∞. The sequences H^{−1/4}, Σ_{I≤H}(I/H)^{1/4}z_I and ζ_{H/2} are square-summable over dyadic H (the last two are convolutions of (z_I) with the summable kernel 2^{−k/4}), so Σ_Hz_H[…] < ∞ by Cauchy–Schwarz; and Σ_HΣ_{R>H}(H/R)^{1/2}z_Rζ_{R/2} ≤ (√2−1)^{−1}Σ_Rz_Rζ_{R/2} < ∞.

*End.* Let b_H be (1/8) times the sum of the two right sides above. By Markov's inequality at κ/2, as κ ≤ 1, the drift exceeds κ/2 for some h ≥ D with probability at most (2/κ)Σ_{H≥D/2}b_H ≤ κ^{−2}·2Σ_{H≥D/2}b_H. So θ(D) = Σ_{a≥D}(1+a)γ_a² + 2Σ_{H≥D/2}b_H, the tails of convergent series. Nothing depends on w or s. ∎

*Where the weight comes from.* The martingale part alone needs (1+a)γ_a². The drift comes from drawing the path with the shares at level n while the gap at height h is weighted with those at level w+h. Section 6 shows that the extra half power cannot be removed using masses and mean squares alone.

## 4. Proof of Theorem 2

1. *The root.* M_{a+1} − M_a = (1−π_a(root))(m_a − M_a), so |M_{a+1}−M_a| ≤ γ̄_a → 0.
2. *M_h converges.* Choose D_ℓ, ℓ ≥ 1, with 4^ℓθ(D_ℓ) ≤ 2^{−ℓ−2}. By Theorem 1(ii) and a union over ℓ, for every j there is W_j at depth j with |F_h(W_j) − M_{h+j}| ≤ 2^{−ℓ} for all h ≥ D_ℓ and all ℓ ≥ 1 (Q_j-probability ≥ 3/4). Let m be a cluster value of (M_h) and M_j → m along a sequence of j. Pass to a subsequence along which the word u of W_j is constant and its column converges to y. For fixed h, F_h(W_j) = β(E_h(u; y)) for large j, and M_{h+j} → m by step 1. So |β(E_h(u; y)) − m| ≤ η_h with η_h → 0, and (u, y) determines m. Let κ > 0 and h_κ with η_h < κ for h ≥ h_κ. If |m| ≥ κ, the sign rule fixes y from u, its first h_κ−1 letters and the sign of m. So finitely many cluster values lie outside (−κ, κ). By step 1 the cluster set is an interval, so it is one point m.
3. *The density.* Let N_H < N ≤ N_{H+1} and k = ⌊(H+1)/4⌋. The k-th images of the vertices at depth H+1−k partition K(1, N_{H+1}]. Under **Q_{H+1}** the sampling level is the final height, so (2.1) has no drift, and E|F_k(V_{H+1−k}) − M_{H+1}|² ≤ (1/4)Σ_{a≥k}γ̄_a² (ages a = H−j, sampling level j+a+1). Hence the blocks inside K(1, N] differ from M_{H+1} in total by at most A_{H+1}(Σ_{a≥k}γ̄_a²/4)^{1/2} = o(N) letters of bias, as A_{H+1} ≤ 2N; the cut block has at most 2^{k+1} letters, o(N) as A_H ≥ (4/3)^{H−3}. So the bias of K₁…K_N tends to m. This step uses only Σγ̄_a² < ∞ and step 2.
4. *Columns.* Let d = |m| > 0 and ε > 0. Choose D₀ with |M_t − m| ≤ d/4 for t ≥ D₀ and (4/d)²θ(D₀) ≤ ε/3. Call V *good* if |F_h(V) − m| ≤ d/2 for all h ≥ D₀. By Theorem 1(ii) with κ = d/4, under Q_n the piece V_n is good with probability ≥ 1−ε/3, for every n. Good vertices have finitely many types; let S be the set of the columns of their left cuts, and S_ε = S ∪ g₁(S) ∪ g₂(S), where c(x+1) = g_c(c(x)) with c = K_{x+1} [RM, §2]; the cut before a letter of a piece is its left cut or the next cut. For N_n < N ≤ N_{n+1} at most (ε/3)A_{n+1} + 1 ≤ (2ε/3)N + 1 ≤ εN cuts x ≤ N have c(x) ∉ S_ε, for all large N. S_ε is finite, hence closed, so it has mass ≥ 1−ε in every limit law. ∎

## 5. Proof of Theorem 3

Assume (C) and m ≠ 0; Theorem 2 applies, as (C) implies (D′).

*(a).* Let d = |m|. Choose D₀ with |M_t − m| ≤ d/4 for t ≥ D₀ and (4/d)²θ(D₀) ≤ δ, with θ from Theorem 1(i). Good vertices (as in step 4) have finitely many types, and by Theorem 1(i) with κ = d/4, V_w is good with Q_n-probability ≥ 1−δ for all n ≥ w. Let T_δ be their types.

*Fixed vertices.* For a fixed vertex V at depth w, |F_h(V) − M_{h+w}| ≤ C_VΣ_{0≤i<w}γ̄_{h+i} by (2.1) and the bound for fixed splits in Section 1.2, and |M_{h+w} − M_h| ≤ Σ_{h≤i<h+w}γ̄_i. As Σγ̄ < ∞ and log(L_{h+1}(V)/A_{h+1}) − log(L_h(V)/A_h) = log(3+F_h(V)) − log(3+M_h), the limit ρ(V) = lim_h L_h(V)/A_h exists in (0, ∞) and depends only on the type.

*(b).* A_{h+1}/A_h = (3+M_h)/2 → λ. At depth w, Σ_V L_h(V) = A_{h+w}, so Σ_Vρ(V) = λ^w. By (a) under **Q_{w+h}**, the vertices of depth w with types in T_δ have Σ L_h(V)/A_h between (1−δ)A_{h+w}/A_h and A_{h+w}/A_h; letting h → ∞, Σρ(V) over them lies between (1−δ)λ^w and λ^w. On the finite set T_δ, L_h/(A_hρ) → 1 uniformly. Hence A_{h+w}/(λ^wA_h) lies between (1−δ)(1−o(1)) and (1+o(1))/(1−δ) as h → ∞, uniformly in w, and log(A_h/λ^h) is a Cauchy sequence.

*(c).* By (b), cλ^i ≤ A_i ≤ Cλ^i with c > 0. Let δ = ε/8, T_δ as in (a), J a depth by which all types of T_δ occur, and K* with (C/c)/K* ≤ ε/8. Given n, let h be least with λ^h ≥ K*n. The h-th images of the types in T_δ lie in K₁…K_{1+A_{J+h}}, since the level words are nested prefixes, and 1+A_{J+h} = O_ε(n). For N, let S be least with A_S ≥ N, so A_S ≤ 2N. If S ≥ h, cut level S into the h-th images of the vertices at depth S−h. At most δA_S letters lie in images of other types (law **Q_S**, (a) with w = S−h), and at most nA_{S−h} ≤ (ε/8)A_S cuts lie within n of the end of an image. Every other window K(x, x+n] lies in the h-th image of a type of T_δ. So at most εN/2 + 1 ≤ εN cuts x < N fail, for N ≥ 2/ε. Small N and S < h are absorbed by enlarging C_ε. ∎

## 6. A limit of the argument, in a model with real masses

This section is about an abstract tree, not about K, not about whether density needs (D′), and not about one exceptional path.

*The model.* A rooted tree in which every vertex has one or two children; every vertex V at depth j has a real *mass* L_i(V) > 0 at each level j+i, the masses of the children at level j+i add up to that of V at level j+i+1, and every growth L_{i+1}/L_i lies in [1, 2]. Put F_i(V) = 2L_{i+1}(V)/L_i(V) − 3 ∈ [−1, 1] and define Q_n, π, G, γ̃_a, γ̄_a and M_h as in Section 1. The identity (2.1) and the bound (2.2) hold by the same proofs, so **Theorem 1 holds in the model**.

*Statement.* There is such a tree with M_h = 0 for all h and γ̃_a² = O((1+a)^{−5/2}), so Σ(1+a)^pγ̃_a² < ∞ for every p < 3/2, and with κ = 10⁻⁴, for infinitely many pairs (w, H) with H → ∞,

  Q_w( max_{2H≤h<3H} |F_h(V_w) − M_{w+h}| > κ ) → 1.

So for no p < 3/2 does Σ(1+a)^pγ̃_a² < ∞ (or the same with γ̄) imply the conclusion of Theorem 1, already for n = w.

*Construction.* Blocks for H = 2, 4, 8, …, each starting where the last ended, at a level where all vertices have one initial mass in [1, 2). In a block every mass first grows by 3/2 per level (so M_h = 0), with one child if the new mass is below 2 and two equal children otherwise, through log₂H *selector* splits and then H *active* splits; let w be the depth reached, at most 2(log₂H + H) levels below the start of the block. Under Q_w all these bits are independent and fair. The selector bits choose T uniformly in {2H, …, 3H−1}. With α = 1/100, and f_i rising linearly from 0 to 1 on [H, 2H], equal to 1 on [2H, 3H+1] and falling back to 0 on [3H+1, 4H+1], put

  p_i = 1/2 + αH^{−1/4}f_i + αH^{−3/4}·1{i = T+1}.

For a vertex W at depth w whose active path has k left choices in j bits (j, k taken at the first bit with |k − j/2| ≥ H^{3/4}, if there is one, otherwise at the end), let R_i = (2p_i)^k(2−2p_i)^{j−k} and give W the total mass L_0(W)(3/2)^iR_i at level w+i, 0 ≤ i ≤ 4H+1. One more bit multiplies R by 2p or 2−2p, of mean 1. So the mass of an active prefix is proportional to (3/2)^iR_i, with R_i taken at this prefix, while every selector vertex and every vertex above the block keeps growth 3/2; in particular M_h = 0. All p_i lie in [1/2, 1/2+2αH^{−1/4}]; there |k−jp| ≤ H^{3/4}+1/2+2αH^{3/4}, so |∂_p log R| = |k−jp|/(p(1−p)) ≤ 11H^{3/4}, and as |p_{i+1}−p_i| ≤ αH^{−3/4} every ratio R_{i+1}/R_i lies in [e^{−.11}, e^{.11}] and every growth in [1, 2]. Below W the masses are realised by equal splitting; R_{4H+1} = 1 closes the block with one mass on its last level.

*Cost.* A gap is nonzero only at an active split and at an age at which p changes. There it equals 3(R_{i+1}/R_i)|p_{i+1}−p_i|/(p_i(1−p_i)), with R at the parent prefix: O(H^{−5/4}) on the ramps and O(H^{−3/4}) for the two values of T with a jump at that age. Every selector vertex has neutral growth at every level, so it has probability 1/H under every Q_n with n not less than its depth; the two exceptional values have probability at most 2/H under every such law, and the bounds on the gaps do not depend on the law. So every mean square, for every allowed n, is O(H^{−5/2}), at ages in [H, 6H); each age meets at most three blocks.

*Failure.* Under Q_w, by Kolmogorov's inequality, with probability at least 1 − α^{−2}H^{−1/2} every prefix of the H active bits has |k − j/2| ≤ (α/2)H^{3/4}. Then W was never stopped, and k − Hp ≤ −(α/2)H^{3/4} for p between p_T and p_{T+1}, so log(R_{T+1}/R_T) ≤ −2α² and F_T(W) = 3(R_{T+1}/R_T − 1) ≤ −3(1 − e^{−2α²}) < −α². As T ∈ [2H, 3H) and M = 0, this gives the statement. The jump time depends on the path; this is why it costs little in γ̃.

## 7. Data

Programs `code/gaps.py` and `code/follow.py`, first 10⁶ letters (`check.sh`) and 10⁷ letters (`long.sh`), floating point. Values are for these prefixes only. Only splits whose images fit are used, so x_a and all suprema are **finite lower estimates**: depths beyond the range are not seen. rms(s=1) is the root mean square gap at age a over the deepest depth j that fits, under Q_{j+1}; x_a is the largest gap over all fitting splits (the x_a of [OP]). "All" is the largest root mean square gap over all depths j and levels j+1 ≤ n ≤ j+a+1 that fit, "j ≥ 8" the same for these depths only, and "root" is |M_a − m_a|. All columns are for 10⁷ letters (levels up to 38).

| a | x_a | rms(s=1) | all | j ≥ 8 | root |
|---|---|---|---|---|---|
| 8 | .2217 | .0598 | .0893 | .0739 | .0196 |
| 10 | .1521 | .0326 | .0437 | .0386 | .0354 |
| 12 | .0940 | .0176 | .0236 | .0194 | .0236 |
| 14 | .0510 | .0091 | .0329 | .0128 | .0329 |
| 16 | .0391 | .0053 | .0058 | .0058 | .0031 |
| 18 | .0154 | .0032 | .0039 | .0039 | .0021 |
| 20 | .0082 | .0019 | .0027 | .0023 | .0026 |
| 22 | .0069 | .0014 | .0032 | .0017 | .0032 |
| 24 | .0031 | .0008 | .0015 | .0009 | .0015 |
| 26 | .0018 | .0005 | .0006 | .0006 | .0000 |
| 28 | .0010 | .0004 | .0005 | .0004 | .0004 |

- Longer runs, through 45 and 46 levels, not included here, give the same four decimals in the last three columns.
- Fitted on a logarithmic scale, the column "all" falls by a factor of about 0.78 per level from age 8 to 29, and "j ≥ 8" by about 0.80 from age 18 to 29. The values do not fall at every step: with depths j ≤ 7 only, the value at age 23 is 1.055 times the value at age 18. No rate and no bound for larger ages follows.
- At fixed age rms(s=1) agrees at 10⁶ and 10⁷ letters to within .0003 for ages 8 to 24, at depths six apart. The largest gaps still grow with the prefix (a = 13: .0624 and .0813; a = 16: .0232 and .0391).
- From age 8 to 24 the values rms(s=1) are 0.13 to 0.29 of the largest gaps. The data show no gain in rate over [OP]. They are compatible with (D′); this says nothing about the limit.
- *γ̃ against γ̄:* for depths j ≤ 24, ages a ≤ 25 and all levels that fit into 9·10⁶ letters, the supremum over all n ≥ j+1 equals the one over n ≤ j+a+1, to four decimals (separate programs, not in `check.sh`). This does not bound the limit.
- The root gives the maximum at some ages (in the table a = 12, 14, 22, 24).
- *Random pieces follow the root* (law Q_w; the same values at 10⁶ and 10⁷ letters). For heights 12 ≤ h ≤ (last that fits), the share of pieces V_w with max_h |F_h(V_w) − M_{h+w}| > .05 is 0, 0, .0017 for w = 6, 10, 14; above .02 it is .41, .21, .21. From height 8 on, the shares above .05 are .14, .38, .36.

## 8. One sampling law is enough

For h ≥ 0 let Δ_h = sup_{j≥0} E_{Q_{j+h}}|F_h(V_j) − M_{j+h}|. Here the letter is drawn from the level on which the bias is read.

> **Theorem 6.** Suppose Σ_h Δ_h < ∞. Then M_h → m for some m, and 2 has the density (1+m)/2 in K. If m ≠ 0, then for every δ > 0 one finite set of types carries V_j with Q_n-probability ≥ 1−δ, for all n ≥ j ≥ 0. Moreover, for all w ≥ 0, H ≥ 1, κ > 0 and n ≥ w+H,
>
>   Q_n( |F_h(V_w) − M_{w+h}| > κ for some h ≥ H ) ≤ (1/4 + 1/κ)·Σ_{h≥H}Δ_h.

The hypothesis is open. It is on averages read on one level; as far as we know it neither implies nor follows from (C) or (D′). We do not claim parts (b) and (c) of Theorem 3 under it.

*Proof.* *The root.* Its left child is K₂ again, with F_h = M_h, and under Q_{1+h} it has probability A_h/A_{h+1} = 2/(3+M_h) ≥ 1/2. So |M_{h+1} − M_h| ≤ 2Δ_h, and M_h converges.

*Density.* Consider the first N letters of K(1, ∞), that is K₂…K_{N+1}. Let A_{R−1} < N ≤ A_R, so A_R < 2N, and fix h; let R ≥ h. Cut K(1, N_R] into the h-th images of the vertices at depth R−h. Against M_R, the complete blocks in the first N letters have a total signed error of at most A_R·E_{Q_R}|F_h(V_{R−h}) − M_R| ≤ A_RΔ_h. The cut block, of at most 2^{h+1} letters, adds at most 2^{h+2}. So the bias of these N letters is within 2Δ_h + 2^{h+2}/N of M_R. Let N → ∞ and then h → ∞.

*Coupling.* Fix w and let p_h be the law of V_w under **Q_{w+h}**. By (1.1), p_{h+1}(v)/p_h(v) = (3+F_h(v))/(3+M_{w+h}), and 3+M ≥ 2, so the total variation distance of p_h and p_{h+1} is at most Δ_h/4. Depth w has finitely many vertices. Take a Markov chain (X_h)_{h≥H} with X_h ~ p_h whose steps are maximal couplings. It is constant with probability ≥ 1 − Σ_{h≥H}Δ_h/4. By Markov's inequality, |F_h(X_h) − M_{w+h}| ≤ κ for all h ≥ H, except with probability at most κ^{−1}Σ_{h≥H}Δ_h. Off both events X_{n−w}, which has the law of V_w under Q_n, satisfies the bound for all h ≥ H.

*Types.* Let d = |m| > 0. Choose H ≥ 1 with |M_t − m| ≤ d/4 for t ≥ H and (1/4 + 2/d)Σ_{h≥H}Δ_h ≤ δ. Use the last estimate with κ = d/2. With probability ≥ 1−δ, F_h(V_w) has the sign of m for all h ≥ H; such vertices have at most 4·2^{H−1} types (Section 2). This gives the claim for n ≥ w+H. For j ≥ H and j ≤ n < j+H use the ancestor V_{j−H} under the same Q_n, as n ≥ (j−H)+H, and its descendants H levels below, at most 2^H of them. Depths j < H have finitely many vertices. ∎

*Columns.* If m ≠ 0, step 4 of Section 4 gives the finite sets S_ε of Theorem 2 again, with the finite set of types for n = j in place of Theorem 1(ii).

*In terms of gaps.* Let ν_a² = sup_j E_{Q_{j+a+1}}G(V_j, a)², so ν_a ≤ γ̄_a. By (2.1) under Q_{j+h} there is no drift, and F_h(V_j) − M_{j+h} is a sum of orthogonal increments with conditional variances π(1−π)G² ≤ G²/4, each read on its own level, at ages ≥ h. So Δ_h ≤ ½(Σ_{a≥h}ν_a²)^{1/2}. For ν_a² = O(a^{−p}) this is summable if p > 3; for the density alone p > 2 is enough (Theorem 8(a)).

**A test from finite data.** For a vertex V_j, a ≥ 0, L ≥ 1 and R = j+a+L+1 let ξ = F_a(V_{j+L+1}) − F_{a+L+1}(V_j), under Q_R.

> **Proposition 7.** Suppose that for some L ≥ 1, 0 ≤ τ < 4/(L+1), C ≥ 0, a₀ ≥ 0 and 0 ≤ q < 1, for all j ≥ 0 and a ≥ a₀,
>
>   E_{Q_R}G(V_j, a+L)² ≤ τ·E_{Q_R}ξ² + Cq^a,  R = j+a+L+1.            (8.1)
>
> Then ν_a decays exponentially, so Σ_hΔ_h < ∞ and Theorem 6 applies.

*Proof.* Under Q_R the biases F_{R−i}(V_i), j ≤ i ≤ j+L+1, form a martingale whose increments have conditional variances π(1−π)G(V_i, R−i−1)², and Q_R is the level on which each of these gaps is read. The ages are a+L for i = j and a+L−1, …, a for the others. So E ξ² ≤ ¼E G(V_j, a+L)² + ¼Σ_{a≤b<a+L}ν_b². Insert this in (8.1) and take the supremum over j:

  ν²_{a+L} ≤ θ·max_{a≤b<a+L}ν_b² + 4Cq^a/(4−τ),  θ = τL/(4−τ) < 1.

Take r < 1 with r > q and r^L > θ, and B so large that ν_b² ≤ Br^b for a₀ ≤ b < a₀+L and 4C/(4−τ) ≤ B(r^L−θ). By induction ν²_{a+L} ≤ θBr^a + B(r^L−θ)r^a = Br^{a+L} for all a ≥ a₀. ∎

With π(1−π)G² in place of G² on the left of (8.1) and τ < 1/(L+1), the same proof gives exponential decay of sup_j E_{Q_{j+a+1}}[π(1−π)G(V_j, a)²]. This is enough for Σ_hΔ_h < ∞ and Theorem 6; we do not claim that ν_a itself decays then. Conversely, exponential decay of ν_a gives (8.1) with τ = 0. So (8.1) is not a weaker condition than exponential decay, but a form of it that can be tested level by level. **It is not proved, and no finite calculation proves it,** since it is asked for all large a.

*A finite test.* The table gives the largest quotients E_{Q_R}G(V_j, a+L)²/E_{Q_R}ξ² for K, for depths j ≤ 14, ages a+L ≥ 12 and levels R ≤ 77 (level 77 has 71,149,679,836,677 letters); the depth and the age of the maximum are in brackets. The two columns leave out the depths 6 and 7.

| L | needed: below 4/(L+1) | largest, j ≤ 5 | largest, j ≥ 8 |
|---|---|---|---|
| 8 | .444 | .356 (j = 0, age 40) | .103 (j = 8, age 48) |
| 10 | .364 | .151 (j = 0, age 54) | .044 (j = 8, age 48) |
| 12 | .308 | .069 (j = 0, age 40) | .019 (j = 8, age 48) |

For L = 10 and 12 no quotient exceeds .3 at any of the depths j ≤ 14, those two included (column `excess` of the file). For L = 6 the test fails: the largest quotient up to level 55 is .758, and .571 is needed. This does not refute (8.1) for L = 6, which is a statement about large a. The largest values are at the root, where nothing is averaged. A finite number of bad ages does no harm, since a₀ is free. For L = 8 a quotient above .3 occurs only at the ages 40 and 54. The levels up to 77 were computed by jumps, without storing K; for all 1,620 quotients for L = 8, 10, 12 up to level 55, lengths counted directly on K give the same 16 digits. The averages were formed by the same program in both cases. The table by age is in `expected/by_age_level77.txt`; the depths in brackets are printed by `code/by_age.py` but are not in that file; at the last ages fewer depths fit. **This is floating point on a finite range; it proves nothing for larger ages.** We saw nothing special to K: in shorter runs, not included here, at depth 14 and up to level 39, random and periodic columns in place of those of K gave the same quotients within their spread over the ages.

## 9. Conflicts and averages

A *conflict of length n* is a word of n letters that starts in K at two cuts of different parity. If there is one, L(n) is the least N such that K₁…K_N contains both occurrences for some conflict of length n [EF, §7]. Let Γ_k = Σ_{a≥k}ν_a², with ν_a as in Section 8, and let b_k be the largest number of letters in the k-th image of a piece.

> **Theorem 8.** (a) Suppose Σ_aν_a < ∞. Then 2 has a density in K. It is 1/2 if there are infinitely many n with a conflict of length n, and numbers k(n), such that along these n
>
>   b_{k(n)}/n → 0 and L(n)·Γ_{k(n)}/n → 0.            (9.1)
>
> (b) Suppose ν_a² ≤ C₀θ^a for all a, with 0 < θ < 1, and suppose that for infinitely many n there is a conflict of length n with L(n) ≤ Cn^B. If B < 1 + ln(1/θ)/ln(5/3), then 2 has density 1/2 in K. With [BD, Lemma 3(b)], which is computer-assisted, 5/3 can be replaced by 1.500075.

The ratios of the lengths n are not restricted. **Both hypotheses are open for K**, the decay of ν_a and the early conflicts.

The first hypothesis is weaker than (D′): ν_a ≤ γ̄_a, and (D′) implies Σγ̄_a < ∞ (Section 1.2). So for the density alone Theorem 8(a) asks less than Theorem 2; the finite sets of columns of Theorem 2 are not obtained from it. Under (D′), Γ_k = o(k^{−3/2}). Hence under (D′) the density is 1/2 if L(n) ≤ Cn(log n)^{3/2} for some C and infinitely many n. Both hypotheses of this last statement are open.

*Proof.* *The density.* As in step 1 of Section 4, |M_{a+1} − M_a| ≤ |M_a − m_a| = G(V₀, a) ≤ ν_a. So M_h → m. Also Δ_h ≤ ½Γ_h^{1/2} → 0, and the density step in the proof of Theorem 6 uses only M_h → m and Δ_h → 0. So 2 has the density (1+m)/2.

*The conflict.* Let n be as in (a), k = k(n), L = L(n), and let the word start at the cuts x and y. Its expansions after the cuts P(x) and P(y) are complementary words w, w′ of one length ℓ ≥ n in the first P(L) ≤ 2L letters. Let S be least with N_S ≥ P(L). Then A_S < N_S ≤ 2N_{S−1} < 4L. For large n we have k < S, since otherwise b_k ≥ A_S ≥ n−1. As β(w′) = −β(w), one of the two words, say w, has |β(w) − M_S| ≥ |M_S|.

Cut K(1, N_S] into the k-th images of the vertices at depth S−k. Under **Q_S** every gap is read on its own level, so E|F_k(V_{S−k}) − M_S|² ≤ Γ_k/4 (Section 8). The complete blocks in w have the share ≤ ℓ/A_S of the letters. By Cauchy–Schwarz they change #2−#1−M_Sℓ by at most ½(ℓA_SΓ_k)^{1/2}. The two cut blocks and the letter K₁ add at most 4b_k+2. Division by ℓ ≥ n gives

  |M_S| ≤ (L(n)Γ_k/n)^{1/2} + (4b_k+2)/n.            (9.2)

By (9.1) the right side tends to 0 along these n, and S → ∞. So m = 0.

*(b).* K has no factor 222, so a factor of r letters has letter sum at most (5r+2)/3, and b_k ≤ 3(5/3)^k. By [BD, Lemma 3(b)] the sum is at most 1.500075r + C, and b_k ≤ C′·1.500075^k. Let ρ be 5/3 or 1.500075, and k(n) = ⌊(1−ε)ln n/ln ρ⌋. Then b_k/n = O(n^{−ε}) and L(n)Γ_k/n = O(n^{B−1−(1−ε)ln(1/θ)/ln ρ}), and both tend to 0 if ε is small. ∎

*Remarks.*
1. If ν_a² = O(a^{−p}) with p > 2, conflicts with L(n) ≤ n(log n)^c for infinitely many n and one c < p−1 are enough.
2. A morphic K has no conflict of large length [PL, Theorem A]. So the hypothesis on L(n) contains that K is not morphic; the theorem does not prove it.
3. Theorems 4 and 10 of [EF] use the largest gaps, and heights or lengths with bounded ratios (for lengths, of their logarithms), and allow every power of n. Here averages are enough and the lengths may be sparse, but the power must match the decay. Neither statement contains the other.
4. Let b(n) be the number of words of n letters seen with both next letters before the first conflict, and n^{1+d_K+o(1)} the number of all words of n letters in K [CE, Theorem 1]. By [EF, Theorem 9], if K has a conflict of length n and b(n) ≤ β·log₂n, then L(n) ≤ n^{1+d_K+β+o(1)}. So with [BD], d_K + β < ln(1/θ)/ln 1.500075, for infinitely many such n, is enough.
5. As |M_a − m_a| ≤ ν_a, Proposition 5(ii) gives θ ≥ 1.50084^{−2}. So (b) can never be used with B > 3.01. This remark is computer-assisted through [Ch].

*For orientation only,* from [EF, §8]:

| n | 16 | 64 | 128 | 256 | 512 | 1024 | 2048 | 4096 |
|---|---|---|---|---|---|---|---|---|
| L(n) | 91 | 1201 | 3863 | 5339 | 19155 | 148999 | 174740 | 1237018 |
| b(n) | 1 | 2 | 6 | 1 | 0 | 4 | 1 | 2 |

Here ln L(n)/ln n lies between 1.54 and 1.72. If the factor 0.78 per level, fitted in Section 7 to the column "all" for ages 8 to 29, held for ν_a at all ages, then θ = 0.61 and B < 2.2 would be allowed. That is not known. These are finite ranges; they prove nothing for large n or large ages.

## 10. Comparison, and what separates this from morphicity

- **[OP] (one path).** Worst gap x_t over the splits of the same tree; if A(h; x) → 0 (for nonincreasing x: x_t = o(1/t)), then 2 has a density, and it is 1/2 if and only if K is not morphic. Here γ̄_a ≤ x_a, the condition is on averages, the rate is faster (q > 5/4 for powers) and the end is weaker. The proof here does not use Theorem 2 of [OP].
- **[OM] (one mean).** Σe_m² < ∞ on the worst columns gives one mean letter in almost every ergodic component of each limit law, and "the density exists iff the row biases converge", but no density. Under Σγ̄_a² < ∞ alone, step 3 of Section 4 gives the same "rows decide" statement for K; the extra weight is what gives convergence.
- **[RM, Theorem 3].** (K1), (K2) are suprema over K's own cuts and tiles; they give finitely many columns, hence morphicity [RM, Lemma 11]. Here only most cuts have columns in a finite set.
- Since γ̄_a ≤ x_a ≤ 13(e_{a−1}+e_a+e_{a+1}) [OP, Lemma 13], Σa^{3/2}e_a² < ∞ implies (D′), but also (F) of [RM], which gives more. (D′) adds something only where averages are much smaller than worst gaps.
- **"Finitely many columns for most cuts" is not "morphic".** K is morphic if and only if it has finitely many columns [RM, Lemma 11], [PL, Theorem A and §3]. Theorems 2, 3 and 6 give a finite list for all but a share ε, and the list may grow as ε → 0; cuts of share 0 may have columns in no list. What would suffice is the step of [OP, §6.3]: one finite list and one w such that *every* vertex has a vertex of a listed type w levels below it. The averages give this for most vertices only. We know no example of an atomic column law with infinitely many atoms. We claim nothing for other alphabets.

**A floor for the rate.** Let g_a = |M_a − m_a|, a ≥ 1; so g_a ≤ ν_a ≤ γ̄_a, since the root is one of the vertices in both suprema.

> **Proposition 5 (the gaps cannot decay too fast; (i) and (ii) computer-assisted through [Ch]).**
> (i) There is no m ∈ [−1, 1] with Σ_h λ^{2h}(M_h − m)² < ∞, where λ = (3+m)/2.
> (ii) limsup_a g_a^{1/a} ≥ 1/1.50084 > 0.666. If 2 has a density d in K, then limsup_a g_a^{1/a} ≥ 1/(1+d).
> (iii) If M_h → 0, then Σ_{a≥h} g_a ≥ 1/A_h for infinitely many h.

The same lower bounds hold for the worst gaps x_a of [OP] and for e_{a−1} of [RM], since both are at least g_a. Two facts are imported for (i) and (ii). In K the upper densities of 1 and of 2 are below 0.50084 [Ch], by computer. No Pisot number lies in [1.499, 1.501] [NA, Lemma 3.2]; this rests on the list of small Pisot numbers of [DP], in the form printed in [HM]. Part (iii) uses neither. We opened none of [Ch], [DP], [HM] for this note.

*Proof.* (iii) S_h = A_hM_h is the number of 2s minus the number of 1s in K(1, N_h], an integer, and A_{h+1} = (3A_h+S_h)/2. If S_h = 0 for all h ≥ h₀, then A_{h₀+n} = (3/2)ⁿA_{h₀}, so 2ⁿ divides A_{h₀} for every n, which is false. So |M_h| ≥ 1/A_h for infinitely many h. By step 1 of Section 4, |M_{a+1}−M_a| ≤ g_a, so |M_h| ≤ Σ_{a≥h}g_a if M_h → 0.

(i) Suppose there is such an m. As m ≥ −1, λ ≥ 1, so M_h → m. Along the prefixes K₁…K_{N_h} the share of 2s tends to (1+m)/2, so λ ∈ [1.49916, 1.50084] by [Ch]. By Cauchy–Schwarz Σ|M_h−m| < ∞, so A_h ≤ Cλ^h by (1.1). Hence η_h = A_{h+1}−λA_h = A_h(M_h−m)/2 is square summable. Let R_j = Σ_{h≥j}η_h² and D_n = det(A_{i+j})_{0≤i,j≤n}. Beginning with the last column, subtract from each column λ times the one before it. The column j ≥ 1 becomes (η_{i+j−1})_i, with norm at most R_{j−1}^{1/2}; the first column has norm at most C′λⁿ. By Hadamard's inequality |D_n| ≤ C′λⁿ·Π_{j<n}R_j^{1/2}, and this tends to 0, since R_j → 0. The D_n are integers, so D_n = 0 for all large n. By Kronecker's criterion f(z) = Σ_hA_hz^h is rational, and by Fatou's lemma f = p/q with coprime p, q ∈ ℤ[z], q(0) = 1. The function (1−λz)f(z) has square summable coefficients, so it has no pole in |z| ≤ 1. As A_h ≥ 1, f has a pole there; so this pole is 1/λ, and it is simple. Hence λ is a root of the monic polynomial z^{deg q}q(1/z), and all its other roots have modulus < 1. So λ is a Pisot number, against [NA, Lemma 3.2].

(ii) Suppose limsup g_a^{1/a} < θ < 1/1.50084. Then M_h converges to some m ∈ [−1, 1] with |M_h−m| = O(θ^h). By [Ch] λ ≤ 1.50084, so λθ < 1, against (i). If the density d exists, then m = 2d−1 and λ = 1+d, and the same argument works for θ < 1/(1+d). ∎

## 11. What is open

- Is γ̄_a → 0? Is (C) or (D′) true for K?
- Is Σ_hΔ_h < ∞? Does (8.1) hold for some L?
- Is Σ_aν_a < ∞? Is L(n) ≤ n^B for infinitely many n, with some fixed B? Is b(n) = O(log n) for infinitely many n?
- Can an argument that uses more than masses and mean squares, for instance the rules of K (a type fixes all future masses, one letter of a column changes the sign of a bias), go below the weight a^{3/2}?
- Under (D′) alone, do the conclusions of Theorem 3 hold for a biased K?
- Does an atomic column law with infinitely many atoms occur for a biased K?

## 12. Checks

`check.sh` (under 30 seconds, Python 3 with numpy) runs the two Python programs on 10⁶ letters and compares with `expected/`; `long.sh` does the same on 10⁷ letters (about a minute, under 1 GB). `code/gaps.py` gives x_a, the mean squares under several laws Q_{j+s} and the root split; `code/follow.py` checks the identity (2.1) and measures how far random pieces stray from the root. `code/split_ratio.cpp` computes the quotients of Section 8, directly on K or from the lengths that `code/jumps.cpp` finds by jumps, and `code/by_age.py` makes the table by age. `check.sh` compiles the first two, if there is a C++ compiler, and runs them up to level 38 directly and up to level 51 by jumps (a few seconds). The long run up to level 77 is not repeated there; the commands are in the README. No proof depends on these programs.

## References

- [BD] J. Paglino, *Block discrepancy of the Kolakoski sequence: any o(N) cutting has mean |#2 − #1| at most 82.09 ppm*, this repository, [density/block-discrepancy](../../density/block-discrepancy/NOTE.md).
- [BF] J. Paglino, *Regular biased fixed laws of the run-length derivative: a one-type criterion, and a three-edge lemma*, this repository, [measures/biased-fixed-laws](../../measures/biased-fixed-laws/NOTE.md).
- [BHS] N. Berger, C. Hoffman, V. Sidoravicius, *Nonuniqueness for specifications in ℓ^{2+ε}*, [arXiv:math/0312344](https://arxiv.org/abs/math/0312344).
- [BJS] S. Bezuglyi, P. Jorgensen, S. Sanadhya, *Invariant measures and generalized Bratteli diagrams for substitutions on infinite alphabets*, [arXiv:2203.14127](https://arxiv.org/abs/2203.14127).
- [CE] J. Paglino, *The complexity exponent of the Kolakoski sequence exists*, this repository, [structure/complexity-exponent](../complexity-exponent/NOTE.md).
- [Ch] V. Chvátal, *Notes on the Kolakoski sequence*, DIMACS Technical Report 93-84 (1993).
- [DP] J. Dufresnoy, C. Pisot, *Étude de certaines fonctions méromorphes bornées sur le cercle unité. Application à un ensemble fermé d'entiers algébriques*, Ann. Sci. École Norm. Sup. (3) 72 (1955), 69–92.
- [EF] J. Paglino, *Early splits of columns in the Kolakoski sequence and density 1/2*, this repository, [structure/early-forks](../early-forks/NOTE.md).
- [HM] K. G. Hare, M. J. Mossinghoff, *Negative Pisot and Salem numbers as roots of Newman polynomials*, Rocky Mountain J. Math. 44 (2014), 113–138.
- [JÖ] A. Johansson, A. Öberg, *Square summability of variations and convergence of the transfer operator*, [arXiv:math/0612131](https://arxiv.org/abs/math/0612131).
- [L] R. Lyons, *A simple path to Biggins' martingale convergence for branching random walk*, [arXiv:math/9803100](https://arxiv.org/abs/math/9803100).
- [NA] J. Paglino, *No affine trend for the Kolakoski sequence: local excursions about every line*, this repository, [discrepancy/no-affine-trend](../../discrepancy/no-affine-trend/NOTE.md).
- [OM] J. Paglino, *One mean letter in every limit law of the Kolakoski sequence, under a condition on cancellation*, this repository, [structure/one-mean](../one-mean/NOTE.md).
- [OP] J. Paglino, *One path for all future heights: a condition on the expansion tree of the Kolakoski sequence under which its 2s have a density*, this repository, [structure/one-path](../one-path/NOTE.md).
- [PL] J. Paglino, *Parity lock is equivalent to morphicity for the Kolakoski word*, this repository, [structure/parity-lock-morphicity](../parity-lock-morphicity/NOTE.md).
- [RM] J. Paglino, *Density 1/2 and morphicity of the Kolakoski sequence, under a rate of cancellation*, this repository, [structure/rate-and-morphicity](../rate-and-morphicity/NOTE.md).
- [WW] E. Waymire, S. Williams, *A general decomposition theory for random cascades*, Bull. Amer. Math. Soc. 31 (1994), 216–222, [arXiv:math/9410222](https://arxiv.org/abs/math/9410222).
