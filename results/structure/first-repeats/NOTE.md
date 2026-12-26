# First repeats and equal parity histories in the Kolakoski sequence

**Author:** Johnny Paglino

*Version 1 (26 December 2026).*

**Abstract.** The *column* of a cut x of the Kolakoski sequence K lists the parities of x, P(x), P²(x), …, P(x) the sum of the first x letters. Della Corte's Conjecture 1 says that no two different cuts have the same column; we call this (DC). **(DC) is open.** Let R(n) be the length of the shortest prefix of K containing some word of n letters twice, and L(n) of the shortest containing one word of n letters at two places of different parity (∞ if none). Without hypothesis: (DC) holds if and only if, for infinitely many t, the first pair of cuts whose columns agree in t digits agrees in exactly t digits; if L(n) is finite, L(n) ≤ n + P^{b(n)+1}(R(n) − n), b(n) counting the words of n letters seen with both next letters before the first conflict; and if (DC) fails, R(n) ≤ Cn^{1.0002} (computer-assisted; n^{1.2016} by hand). If P(N) = λN + o(N^τ) with τ = ln(13/9)/ln λ, **which is open**, then (DC), R(n)/n → ∞, "R(n) = L(n) infinitely often" and "b(n) bounded along infinitely many n with L(n) < ∞" are equivalent. Under an open condition on the expansion tree, R(n) = O(n) exactly when (DC) fails, and conflicts are never at linear distance.

**Status.** All proofs are by hand, from the imports named. The constants 1385, 2771, 2772, β₀ in Theorem 3 and its Corollary, and r = 1.49995 in Theorem 9, use one computer-assisted import, [DB, Theorem C]; the versions with 13/9, 14/9 do not. The remark λ > r uses [DB, Theorem B]. **(DC), "K is not morphic", Σ_aν_a < ∞, Σ_hΔ_h < ∞ and the rate (9.1) are open for K.**
- *Sources.* Theorems 1–3 are from an AI write-up, rebuilt by a second AI reader, who allowed the cut 0 in Theorem 1 and added 3(b); Lemmas 6, 7 and Theorem 5 from another AI tool, rebuilt by that reader. Proposition 8 is from that reader's report; its proof is given in full. Theorem 9 is from that tool, rebuilt by one reader, who dropped "K is not morphic" and used (∗). Theorem 4 is from another AI tool; one reader wrote the proof from a sketch and compared it with that tool's text, and a second reader checked it. The writer rebuilt all proofs.
- *Numbers.* Section 7; no proof uses them.
- *Reading.* An independent blind AI referee read the whole text once by hand and rebuilt every proof, with most care the constants of Theorem 3, the cuts in Theorem 4, the laws and sum in Lemma 6, the drifts in Lemma 7 and the chains in Theorem 9, and found no false step and no gap. Quotations from our notes and [DC] were compared with their sources; of [NR] only a summary of its abstract page was seen. No numerical program was run; the table was found consistent with the theorems, not recomputed. The referee's repairs, listed in the changelog, were entered afterwards, except one suggestion of style, and the text was shortened. The same referee compared the new text with the old and asked for a few further corrections of single sentences, among them one that a cut had made false. These last corrections were not read again.

**Disclosure.** These results were discovered with AI research tools, directed by the author. For the checking of the proofs see the status.

---

## 1. Setting

*Cuts and columns.* P(x) = K₁+…+K_x; the *cut* x is the place after x letters; K(x, y] = K_{x+1}…K_y. Its *column* is c(x) = (x, P(x), P²(x), …) mod 2, with first t digits c_t(x). The run at P(y) has the letter 1 + (y mod 2). So c(P(x)) is c(x) without its first digit; c(x+1) is a function of c(x) and K_{x+1} [EF, (6)]. For F(x) = P(x)+1, c(F(x)) is a function of c(x), F(0) = 1, and F(x) > x for x ≥ 1. K is morphic if and only if it has finitely many columns [PL, §3], and is not eventually periodic [DC, §1].

*Forks.* Two cuts *fork at t* if their columns agree in exactly t digits (once at most); f_t is the least f such that two cuts ≤ f fork at t (∞ if none), and

  ρ_t = the least q such that c_t(p) = c_t(q) for some 0 ≤ p < q.

So ρ_t ≤ min(2^t, f_t), and ρ_t does not decrease. B_t is the number of t-strings u with cuts 1 ≤ x, y < f_t, c_t(x) = c_t(y) = u and K_{x+1} ≠ K_{y+1}.

*Words.* R(n) and L(n) are as in the abstract; R is nondecreasing. A *conflict of length n* is a word of n letters at two cuts of different parity; there is one of every length if and only if K is not morphic [PL, Theorem A]. b(n) counts the words u of n letters with u1, u2 both in K₁…K_{L(n)−1} [EF, §7.1] (in all of K if L(n) = ∞). So R(n) ≤ L(n), and R(n) = L(n) gives b(n) = 0.

*The conjecture.* (DC): *no two different cuts of K have the same column.* For x < y, c(x) = c(y) exactly when w = K(x, y] and its iterated expansions inside K have even lengths: w is an ∞-regular subrow [DC, Definition 3]. "There are no ∞−regular subrows in SR(S)" is [DC, Conjecture 1], so it is (DC). [DC] derives it from the stronger Conjecture 2 there, and has no form by first repeats.

*The tree* [MS, §1.1]. *Pieces* are occurrences of 2, 11, 12, 21; the children of a piece are the pieces of its expansion. From the root K₂ the pieces at depth j fill row j, K(1, N_j], N_j = P^j(2), with A_j = N_j − 1 letters. (4/3)A_h ≤ A_{h+1} = A_h(3+M_h)/2 ≤ 2A_h [FC, (5.1)], where M_h is the bias (#2−#1)/length of row h. For v at depth j, q_h(v) = L_h(v)/A_{j+h} is the share in row j+h of its h-th image (L_h(v) letters, bias F_h(v)). For a split v with parts L, R, G(v, a) = |β(L_a) − β(R_a)|. Two **open** conditions [MS, §§8, 9]:

  ν_a² = sup_j E_{Q_{j+a+1}}G(V_j, a)²,  Δ_h = sup_j E_{Q_{j+h}}|F_h(V_j) − M_{j+h}|,

where under the *law Q_n* a site is uniform in row n and V_j is its ancestor at depth j, so Q_{j+h}(V_j = v) = q_h(v).

## 2. Results

> **Theorem 1 (no hypothesis).** (DC) holds if and only if ρ_t = f_t for infinitely many t. If ρ_t = f_t, the first repeated t-string is a fork at t; if ρ_t < f_t, ρ_{t+1} = ρ_t.

> **Theorem 2.** Let K be not morphic, 𝓘 the set of columns occurring at two cuts x, y ≥ 1 with K_{x+1} ≠ K_{y+1}, and I = |𝓘| ≤ ∞. Then liminf_t B_t = I, I is 0 or ∞, and I = 0 exactly under (DC). If (DC) fails, B_t → ∞.

Let r₋ = 1.49995, r₊ = 1.50005, C = 1385, C₂ = 2771, C₀ = 2772, β₀ = ln r₊/ln r₋ = 1.0001644…; by hand r₋ = 13/9, r₊ = 14/9, C = 5, C₂ = 12, C₀ = 11 and β = ln(14/9)/ln(13/9) < 1.2016.

> **Theorem 3 (words, no average).** (a) If R(n) < L(n) for n₀ ≤ n < n₁, n₀ > C₂, then R(n₁) ≤ r₊(R(n₀) + C₀)((n₁ − C₂)/(n₀ − C₂))^{β₀}. So R(n) = L(n) for infinitely many n, or R(n) ≤ C′n^{β₀} for all n ≥ 1, with a constant C′.
> (b) If (DC) fails, R(n) ≤ C′n^{β₀} for all n ≥ 1.
> By hand the same holds with β.

> **Corollary.** If R(n)/n^{β₀} is unbounded, (DC) holds, and R(n) = L(n), so b(n) = 0, for infinitely many n.

> **Theorem 4 (no hypothesis).** Let n ≥ 1 and L(n) < ∞. Then
>
>   L(n) ≤ n + P^{b(n)+1}(R(n) − n) ≤ (5/3)^{b(n)+1}·R(n).
>
> So b(n) ≥ log₂((L(n) − n)/(R(n) − n)) − 1, and b(n) → ∞ along lengths with L(n)/R(n) → ∞.

The +1 cannot be dropped: at n = 2, 3, b(n) = 0 but L(n) > R(n). The proof gives N − n < P^{s+1}(R(n) − n) whenever N ≥ R(n), K₁…K_N has no conflict of length n but K has, and s words of n letters have both next letters in K₁…K_N. The words of n+1 letters at the cuts below R(n)−n differ and end by R(n), so R(n) − n ≤ p(n+1, N), giving [EF, Theorem 9] for N ≥ R(n). For n+2 ≤ N < R(n) the N − n words of n+1 letters in K₁…K_N differ, and that bound is trivial. Theorem 4 gives [FC, Theorem 1] a rate: under ΣΔ_h < ∞, K not morphic, density ≠ 1/2, R(n) = O(n) [FC, Corollary 3(b)], L(n)/n → ∞ [FC, Lemma 7], and b(n) ≥ log₂(L(n)/n) − C.

> **Theorem 5 (under Σ_aν_a < ∞, which is open).** If (DC) fails, R(n) = O(n). If (DC) holds, R(n)/n → ∞.

> **Proposition 8 (conflicts are never at linear distance).** Suppose Σ_aν_a < ∞ or Σ_hΔ_h < ∞. Then L(n)/n → ∞. If moreover Σ_aν_a < ∞ and (DC) fails, then R(n) < L(n) for large n, and b(n) → ∞ along the n with L(n) < ∞.

[FC, Lemma 7] has this for density ≠ 1/2. Theorem 9 needs no condition on the tree.

> **Theorem 9 (under a rate for prefixes, which is open).** Let r = 13/9, or 1.49995 with [DB, Theorem C], and for some λ > r, with τ = ln r/ln λ,
>
>   P(N) = λN + o(N^τ).                (9.1)
>
> Then L(n)/n → ∞, and the following are equivalent: (i) (DC); (ii) R(n)/n → ∞; (iii) R(n) = L(n) for infinitely many n; (iv) b(n) = 0 for infinitely many n; (v) for some b₀, L(n) < ∞ and b(n) ≤ b₀ for infinitely many n. If (DC) fails, R(n) = O(n) and b(n) → ∞ along the n with L(n) < ∞.

Under Σ_aν_a < ∞, (v) implies (DC) by Proposition 8; the converse is open without a rate.

By [DB, Theorem B], λ ≥ 1.499975 > r if P(N)/N converges.

## 3. Proofs of Theorems 1 to 4

*Proof of Theorem 1.* If ρ_t < f_t, the pair p < ρ_t lies below f_t, so agrees in t+1 digits, and ρ_{t+1} = ρ_t. If this holds for all t ≥ t₀, ρ_t = q is constant, one p < q serves infinitely many t, and c(p) = c(q). Conversely, if c(p) = c(q), p < q, ρ_t ≤ q, while f_t > q for large t, as each pair forks once. If ρ_t = f_t, the t-strings below f_t are all different, so the string at f_t occurred at exactly one earlier cut, and this pair forks: it is the first repeated t-string. ∎

*Proof of Theorem 2.*
1. *liminf B_t ≥ I.* For finite k ≤ I and large t, k columns of 𝓘 at cuts below m have different t-strings, and f_t > m.
2. *liminf B_t ≤ I.* Let I < ∞ and B_t ≥ I+1 for t ≥ t₀. Let g_t be the least y such that some 1 ≤ x < y has K_{x+1} ≠ K_{y+1} and c_t(x) = c_t(y), a string that begins no column of 𝓘. Then g_t < f_t, the pair agrees in t+1 digits, g_{t+1} ≤ g_t. So one pair serves infinitely many t; its column is in 𝓘, a contradiction.
3. *I is 0 or ∞.* Let 1 ≤ I < ∞. Call y ≥ 1 *marked* if c(y) ≠ c(x) for all 1 ≤ x < y. If a later run of marked cuts begins at y, c(y−1) = c(x), 1 ≤ x < y−1, K_{x+1} ≠ K_y (else c(y) = c(x+1)); so c(y−1) ∈ 𝓘, and both its continuations are now old. So there are at most I+1 runs [EF, §5], the last infinite, as K has infinitely many columns. But a pair x < y with equal columns gives equal columns at F^j(x) < F^j(y) for all j.
4. *I = 0 ⟺ (DC).* Let c(x) = c(y), x < y; if x = 0 pass to 1 = F(0) < F(y). While K_{x+i} = K_{y+i} the columns at x+i, y+i stay equal; K is not eventually periodic, and the first difference gives a column of 𝓘.
5. If (DC) fails, I = ∞ and B_t → ∞ by step 1. ∎

**Lemma (lifting).** *Let R(n) < L(n), and let the first repeat be a word u at the cuts a < b, b + n = R(n). Put n⁺ = (letter sum of u) + 1. Then R(n⁺) ≤ F(R(n)).*

*Proof.* K₁…K_{R(n)} has no conflict of length n, so a ≡ b mod 2, and then a+n ≡ b+n. So the expansions of u at P(a) and P(b) are equal, with the next letters. These words of n⁺ letters end by P(b+n)+1 = F(R(n)). ∎

*Proof of Theorem 3.* By [DB, Theorem C] a factor of n letters has #2 − #1 = D, |D| ≤ 10⁻⁴n + 2769, so its letter sum (3n+D)/2 lies between r₋n − C and r₊n + C. By hand [LL, (1.4)]: in six consecutive complete runs each letter has a share in [4/9, 5/9]; a factor splits into such groups and at most 11 further letters (two cut runs of one letter, at most five complete runs of at most 9 letters), so its letter sum lies between 13n/9 − 5 and 14n/9 + 5.
(a) Lift from n₀ while n_k < n₁: n_{k+1} ≥ r₋n_k − C + 1, R(n_{k+1}) ≤ r₊R(n_k) + C + 1. As (r₋ − 1)C₂ ≥ C and (r₊ − 1)C₀ ≥ C + 1, n_k − C₂ ≥ r₋^k(n₀ − C₂) and R(n_k) + C₀ ≤ r₊^k(R(n₀) + C₀). At the first k with n_k ≥ n₁, r₋^{k−1} ≤ (n₁ − C₂)/(n₀ − C₂) and R(n₁) ≤ R(n_k). For the alternative take n₀ beyond all n with R(n) = L(n).
(b) Let c(p) = c(q), p < q, and W_j(x) = K(P^j(x), F^j(x)]. By [EF, Lemma 7] W_j(x) depends only on c_j(x), so W_j(p) = W_j(q), at the cuts P^j(p) < P^j(q). Its length has ℓ_{j+1} ≥ r₋ℓ_j − C + 1 and ℓ_j ≥ (4/3)^j − 1, so ℓ_j − C₂ ≥ r₋^{j−j₀} for a fixed j₀; and F^j(q) + C₀ ≤ r₊^j(q + C₀). Take the least j with ℓ_j ≥ n. ∎

The Corollary follows. ∎

**Lemma (pair).** *If (DC) fails, there are cuts 1 ≤ p < q with c(p) = c(q) and K_{p+1} ≠ K_{q+1}. For all j the equal words W_j(p) = W_j(q), which end at F^j(p) < F^j(q), are followed by different letters.*

*Proof.* The pair is from Theorem 2, step 4 (it uses only non-periodicity). The runs at P(p), P(q) have one letter and the lengths K_{p+1} ≠ K_{q+1}, so K_{F(p)+1} ≠ K_{F(q)+1}, and c(F(p)) = c(F(q)). Induction on j. ∎

*Proof of Theorem 4.* If R(n) = L(n), use P(x) ≥ x. Let R(n) < L(n), N = L(n) − 1, w_x = K(x, x+n]. For x ≤ N−n, w_x fixes the parity of x (no conflict in K₁…K_N): its *tag*. Such x is *old* if w_x = w_y for some y < x, else *new*.

*Step 1. If m ≥ 2 and P(m) ≤ N−n, then [m, P(m)) contains a new cut.* Suppose not. Then each cut below P(m) has the word of a cut below m: take the least cut with the same word. We show for M = P(m), P²(m), … that each w_x, x < M, is a word w_y, y < m, with the tag x mod 2. This holds for M = P(m). Given it for M, let x < M, w_x = w_y, y < m. Then x ≡ y mod 2, so the expansions at P(x) and P(y) are equal, with the next letters. For 0 ≤ r < K_{x+1}, at least n+1 equal letters remain after P(x)+r and P(y)+r. As P(y)+r < P(m), the word at P(x)+r is some w_{y′}, y′ < m; as P(y)+r+1 ≤ P(m) ≤ N−n, the words at P(y)+r and P(y)+r+1 have opposite tags. So tags change from z to z+1 for z < P(M); w₀ has the tag 0: the claim for P(M). As M → ∞, K has no conflict of length n, a contradiction.

*Step 2.* If m is old and P(m) ≤ N−n, P(m) is old: w_m = w_a, a < m, a ≡ m, and the expansions at P(a) < P(m) agree.

*Step 3.* The cut m₀ = R(n)−n is old, m₀ ≥ 2 as K₁ ≠ K₂. Put m_i = P^i(m₀), r the largest i with m_i ≤ N−n; m₀, …, m_r are old. For i < r let a be the first new cut in [m_i, m_{i+1}). Then a−1 is old, w_{a−1} = w_q with q < a−1, and w_a ≠ w_{q+1}; so w_{a−1} is followed by both letters in K₁…K_N and counted in b(n), for one i only, as both continuations are then old. So r ≤ b(n), and L(n)−1−n = N−n < P^{r+1}(m₀).

The second inequality follows from P(x)+1 ≤ (5/3)(x+1), as K has no 222. ∎

## 4. Proofs of Lemmas 6, 7 and Theorem 5

> **Lemma 6 (no vertex keeps a share).** Let v be a vertex at depth j and H ≥ 0.
> - (a) With T_H = Σ_{a≥H}ν_a: q_h(v) ≤ e·max(2^{H+1}/A_j, 200T_H²) for all h ≥ 0.
> - (b) q_h(v) ≤ 2^{H+1}/A_j + ¼Σ_{i≥H}Δ_i for all h ≥ 0.
>
> So if Σν_a < ∞ or ΣΔ_h < ∞, then for every ε > 0 there is B with q_h(v) < ε for all v at depth B and h ≥ 0.  (∗)

> **Lemma 7 (early repeats come from long agreements).** Suppose (∗) and let C₁ ≥ 1. There is B such that for all large n: if x ≠ y, x+n, y+n ≤ C₁n and K(x, x+n] = K(y, y+n], then there are cuts p ≠ q ≤ N_B whose columns agree in the first h = S − B digits, with P^h(p) − x = P^h(q) − y. Here A_S ≥ C₁n, S least. So L(n)/n → ∞ (L(n) = ∞ allowed), and under (DC) R(n)/n → ∞.

*Proof of Lemma 6.* Pieces have ≤ 2 letters, expansions at most double lengths, so q_h(v) ≤ 2^{h+1}/A_j, the bound for h ≤ H. Also q_{h+1}/q_h = (3+F_h)/(3+M_{j+h}) ≤ 2.

(b) So q_{h+1}(v) − q_h(v) = q_h(v)(F_h(v) − M_{j+h})/(3+M_{j+h}). Over the vertices at depth j these add up to 0, and their absolute values to at most Δ_h/2; so one term is at most Δ_h/4. Add from H on.

(a) Let v₀, …, v_j = v be the path from the root, u_i(h) the share of v_i in row j+h, p_i(h) = u_{i+1}(h)/u_i(h); vertices with one child (p_i = 1) are left out. The parts of the image of a split v_i grow by the factors (3+β)/2, β their biases. So the log odds λ_i(h) of the share of v_{i+1} change from h to h+1 by at most G(v_i, a)/2, a = j+h−i−1 ≥ h. The gap is read in row i+a+1 = j+h, as in the definition of ν_a, where V_i = v_i has probability u_i(h). So

  |λ_i(h+1) − λ_i(h)| ≤ ν_a/(2√u_i(h)).                      (4.1)

Let q_{h₀}(v) ≥ 100T_H², h₀ ≥ H, and u_i = u_i(h₀) ≥ 100T_H², p_i = p_i(h₀). *Claim: |log(u_i(h)/u_i)| < 1 for all h ≥ h₀ and i.* Else let h₁ be the first failure. Before h₁ all u_i(h) > u_i/e, and the ages in (4.1) differ and are ≥ H, so up to h₁ each λ_i moves by at most √e·T_H/(2√u_i) ≤ √e/20 < 1. On a unit interval of log odds, d(log p)/dλ = 1 − p ≤ e(1 − p_i). So for all l,

  |log(u_l(h₁)/u_l)| ≤ Σ_{i<l}(e^{3/2}/2)T_H(1 − p_i)/√u_i.

As 1 − s² ≤ 2(1 − s)/s for s = √p_i, (1 − p_i)/√u_i ≤ 2(u_{i+1}^{−1/2} − u_i^{−1/2}); the sum telescopes to at most e^{3/2}T_H·u_l^{−1/2} ≤ e^{3/2}/10 < 0.45, against the choice of h₁.

Let h₀ be the first h ≥ H with q_h(v) ≥ 100T_H², if any. Shares at most double per step, so q_{h₀}(v) ≤ max(2^{H+1}/A_j, 200T_H²), and later shares are at most e times this.

For (∗) fix H with T_H² < ε/(400e) (or ¼Σ_{i≥H}Δ_i < ε/2), then B with 2^{H+1}e/A_B < ε/2. ∎

*Proof of Lemma 7.* Take B from (∗) with ε = 1/(100C₁). As A_S < 2C₁n, each letter of row B has an h-th image of under n/50 letters (K₁ has the image K₁). Put d_i(z) = max{m : P^i(m) ≤ z}; d_i = d₁∘d_{i−1}, and d₁ is nondecreasing with steps ≤ 1. As images of under n/50 letters cover (x, x+n], d_i(x+n) − d_i(x) ≥ 48 for i ≤ h; the same for y.

Put w₀ = K(x, x+n] = K(y, y+n], l₀ = x, r₀ = x+n. Given w_i = K(l_i, r_i], put l_{i+1} = d₁(l_i) + 1 and r_{i+1} = d₁(r_i − 1). Then P(l_{i+1}), P(r_{i+1}) are the first and last run boundaries strictly inside (l_i, r_i), and w_{i+1} = K(l_{i+1}, r_{i+1}] lists the run lengths between them. These boundaries are where adjacent letters of w_i differ, so the same construction in the copy at y gives l′_i, r′_i with K(l′_i, r′_i] = w_i and P^i(l_i) − x = P^i(l′_i) − y (P maps the cuts l_{i+1}+s to places in (l_i, r_i) that depend only on w_i and s; use this i times).

*It does not stop.* By induction 0 ≤ l_i − d_i(x) ≤ 4 and 0 ≤ d_i(x+n) − r_i ≤ 4. With z = d_{i+1}(x): d_i(x) < P(z+1), so l_i < P(z+1) + 4 ≤ P(z+4) (three letters add up to ≥ 4), and z < l_{i+1} ≤ z+4. With z = d_{i+1}(x+n): P(z−4) ≤ P(z) − 5 ≤ r_i − 1 (four letters add up to ≥ 5), so z − 4 ≤ r_{i+1} ≤ z. So r_i − l_i ≥ 40 for i ≤ h.

Put p = l_h, q = l′_h. For k ≤ h, P^k(p) and P^k(q) lie at equal places, before the last letter, in the two copies of w_{h−k}, and K_{P^k(p)+1} = K_{P^k(q)+1}: the first h digits of c(p) and c(q) agree. P^h(p) − P^h(q) = x − y ≠ 0, so p ≠ q. As P^h(r_h) ≤ x+n ≤ N_S = P^h(N_B), p ≤ r_h ≤ N_B, and likewise q.

*Consequences.* Let L(n) ≤ C₁n for infinitely many n, the conflict at x ≢ y mod 2. Then P^h(p) − P^h(q) is odd, and p, q fork at exactly h. As n grows, h → ∞, but the finitely many pairs below N_B fork once each. If R(n) ≤ C₁n infinitely often, one pair below N_B agrees in unboundedly many digits, against (DC). ∎

*Proof of Theorem 5.* *If (DC) holds,* use Lemmas 6(a) and 7.

*If (DC) fails.* First inf_h q_h(v) > 0 for all v: along the path, if inf_h u_i(h) = c_i > 0, the increments of λ_i sum to at most Σ_aν_a/(2√c_i) by (4.1). Let c(p) = c(q), p < q, W_j as in Theorem 3(b). Fix J with |W_J(p)| ≥ 5; W_J(p) contains a piece v, and W_j(p) its (j−J)-th image, of at least cA_j letters. Both end by F^j(q) < P^j(q+3) (by induction F^j(q) + 3 ≤ P^j(q+3), as P(y) + 4 ≤ P(y+3)), below N_{j+m} ≤ 2^mA_j + 1 for a fixed m. Take the least j with cA_j ≥ n. ∎

## 5. Conflicts

*Proof of Proposition 8.* Lemmas 6 and 7 give L(n)/n → ∞. If Σν_a < ∞ and (DC) fails, R(n) = O(n) < L(n) by Theorem 5, and Theorem 4 gives b(n) ≥ log₂(L(n)/n) − C → ∞ along the n with L(n) < ∞. ∎

## 6. Proof of Theorem 9

Write P(N) = λN + E(N), |E(N)| ≤ C(1+N)^τ.

*Step 1.* For G = P or F, uniformly in x, h ≥ 0,

  |G^h(x) − λ^hx| ≤ Cλ^h(1+x)^τ.            (9.2)

Choose μ > λ with μ^τ < λ (τ < 1). Then G^i(x) ≤ Cμ^i(1+x), so |λ^{−i−1}G^{i+1}(x) − λ^{−i}G^i(x)| ≤ C(1+x)^τ(μ^τ/λ)^i. Add up.

*Step 2: (∗).* For v at depth B, (9.2) gives L_h(v) ≤ Cλ^h(1+N_B)^τ and A_{B+h} = P^h(N_B) − 1 ≥ λ^h(N_B − C(1+N_B)^τ) − 1, so q_h(v) → 0 as B → ∞, uniformly. By Lemma 7, L(n)/n → ∞, and (i) gives (ii).

*Step 3: chains.* Let u_j = K(e_j − n_j, e_j] be words with n_{j+1} = (letter sum of u_j) + 1, e_j ≤ Cλ^j and n₀ > C₃/(r−1), C₃ the constant C of Section 3. *Then n_j ≥ cλ^j, c > 0.* Factors of n letters have letter sums ≥ rn − C₃, so n_{j+1} ≥ rn_j − C₃ and n_j ≥ c′r^j. As the letter sum of u_j is P(e_j) − P(e_j − n_j),

  d_j := n_{j+1} − λn_j = E(e_j) − E(e_j − n_j) + 1 = o(λ^{jτ}) = o(r^j).

As r < λ, n_j/λ^j converges; a limit 0 would give n_j = −Σ_{i≥j}d_iλ^{j−1−i} = o(r^j).

*Step 4: (i) ⇒ (iii) ⇒ (iv) ⇒ (v).* Let R(n) < L(n) for all n ≥ n₀ (n₀ large), u_j the later copy of the first repeat of n_j letters, e_j = R(n_j), n_{j+1} = (letter sum of u_j) + 1. By the lifting lemma e_j ≤ F^j(e₀) ≤ Cλ^j. For n > n₀ and the least j with n_j ≥ n, Step 3 gives R(n) ≤ e_j ≤ Cλ^j ≤ C′n_{j−1} < C′n. By Step 2 (DC) fails; so (i) gives (iii), and (iii) gives (iv).

*Step 5: if (DC) fails.* With the pair lemma, u_j = W_j(q) and e_j = F^j(q) ≤ Cλ^j form a chain from a large j on, so F^j(q) ≤ C′|W_j| by Step 3. For large n and the least j with |W_j| ≥ n, the last n letters of W_j(p), W_j(q) are equal and followed by both letters within the first C″n letters. So R(n) = O(n), and (ii) fails. As L(n)/n → ∞, Theorem 4 gives b(n) → ∞ along the n with L(n) < ∞, so (v) fails. (iv) implies (v), as b(n) ≥ 1 if L(n) = ∞ (K is not eventually periodic). ∎

## 7. Finite data

Exact values for t ≤ 34, cut 0 allowed; orientation only. ρ_t = f_t, and B_t = 0, exactly at the 19 depths t = 1, 3, 5, 6, 7, 11, 13, 16, 18–23, 28, 30, 32–34. The other 15:

| t | 2 | 4 | 8 | 9 | 10 | 12 | 14 | 15 | 17 | 24 | 25 | 26 | 27 | 29 | 31 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| ρ_t | 3 | 11 | 61 | 61 | 61 | 98 | 265 | 265 | 839 | 24228 | 24228 | 24228 | 24228 | 48821 | 132267 |
| f_t | 4 | 14 | 64 | 99 | 70 | 146 | 595 | 396 | 1256 | 32475 | 31377 | 26316 | 36345 | 64899 | 198414 |
| B_t | 1 | 1 | 1 | 4 | 1 | 1 | 4 | 1 | 2 | 4 | 2 | 1 | 1 | 1 | 2 |

Each time ρ_{t+1} = ρ_t.
- *Who computed what.* An AI research tool computed the table to the cut 1,500,000, ρ_t over positive cuts (only ρ₁ = 3 differs); the writer recounted it with cut 0, by a separate small program to the cut 600,000: equal entries. f_t and B_t for even t from 8 to 30 are also in [EF, §8], with the same values. Neither program is included.
- **Finite values decide nothing here.**

## 8. What this does not say

Nothing here proves (DC), "K is not morphic", Σν_a < ∞, ΣΔ_h < ∞, (9.1) or density 1/2. Under (DC), "R(n) = L(n) infinitely often" is shown only if R(n)/n^{β₀} is unbounded or under (9.1).

*Credit and search.* Marked runs: [EF, §§5, 6]. Theorem 3(b) is essentially [FE, Theorem 3(c)]. W_j and its growth: [EF, Lemma 7], [FE, Lemma 8.1]; the tree: [MS]; prefixes: [PR], [DC, Lemma 8, Theorem 1]; spacing of equal columns: [MR]. Our notes and two web searches (24 December 2026, excerpts only) did not show Theorems 1, 2, 3(a), 4, 5 and 9 or Proposition 8. Theorem 4 refines [EF, Theorem 9] by the start at the first repeat, the propagation of old cuts, and words in place of edges. R(n) − n is the initial non-repetitive complexity of [NR]; R(n) in [PR] is the return of the prefix K₁…K_n, not the number used here.

**Open.** Is R(n)/n unbounded? Is R(n) = L(n) infinitely often? Does (9.1) hold? Without a rate, does b(n) → ∞ if (DC) fails?

## References

- [DB] J. Paglino, *The frequency of 2s in the Kolakoski sequence lies in [0.499975, 0.500025]*, [density/density-bound](../../density/density-bound/NOTE.md), Theorems B, C.
- [DC] A. Della Corte, *Kolakoski sequence: links between recurrence, symmetry and limit density*, Open J. Discrete Appl. Math. 4 (2021), 29–44; [arXiv:2002.08306](https://arxiv.org/abs/2002.08306) (version 7, read for this note).
- [EF] J. Paglino, *Early splits of columns in the Kolakoski sequence and density 1/2*, [structure/early-forks](../early-forks/NOTE.md).
- [FC] J. Paglino, *Repeats before the first parity conflict: a test for density 1/2 in the Kolakoski sequence, under a condition on averages*, [structure/first-conflict](../first-conflict/NOTE.md).
- [FE] J. Paglino, *How closely can a prefix of the Kolakoski sequence follow a biased trend?*, [discrepancy/fit-error-rate](../../discrepancy/fit-error-rate/NOTE.md), §8.
- [LL] J. Paglino, *Limit laws of the Kolakoski sequence and its minimal subsystems*, [structure/limit-laws](../limit-laws/NOTE.md), (1.4).
- [MR] J. Paglino, *Marked repetitions in smooth two-letter words*, [structure/marked-repetitions](../marked-repetitions/NOTE.md).
- [MS] J. Paglino, *An average condition on the expansion tree of the Kolakoski sequence under which its 2s have a density*, [structure/mean-square-gaps](../mean-square-gaps/NOTE.md).
- [NR] J. Nicholson, N. Rampersad, *Initial non-repetitive complexity of infinite words*, [arXiv:1507.08206](https://arxiv.org/abs/1507.08206) (abstract only seen).
- [PL] J. Paglino, *Parity lock is equivalent to morphicity for the Kolakoski word*, [structure/parity-lock-morphicity](../parity-lock-morphicity/NOTE.md).
- [PR] J. Paglino, *Exact prefix returns of the Kolakoski word*, [returns/prefix-returns](../../returns/prefix-returns/NOTE.md).
