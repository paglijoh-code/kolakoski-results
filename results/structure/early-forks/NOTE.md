# Early splits of columns in the Kolakoski sequence and density 1/2

**Author:** Johnny Paglino

*Version 1 (24 December 2026).*

**Abstract.** Let K = 1221121221… be the Kolakoski sequence, which starts with 1 and equals its own run-length sequence. The *column* of a cut of K lists the letters after the images of the cut under repeated expansion. Two cuts *fork at t* if their columns agree in exactly t digits. If K is not morphic, there is a fork at every t. We ask how early the first one occurs. Let D₀ = 1, and let D_{j+1} be one more than the sum of the first D_j letters.

1. If there is a fork at t anywhere in K, there is one among the cuts up to D_{2^t}. So for each t a finite test decides whether there is one.
2. The index 2^t can be replaced by r_t + O(t). Here r_t counts how often, before the first fork, a stretch of cuts with new strings of t digits begins. It is at most one more than B_t, the number of strings of t digits that are followed in K by both letters before the first fork.
3. One early fork at each scale would be enough for density 1/2: if there is one at or below D_{Ct} for some t in every interval [H, ΛH], and if certain bias gaps have block sums that tend to 0, then the letter 2 has density 1/2 in K.

Statements 1 and 2 have no hypothesis. **Both hypotheses in 3 are open**, and the first contains that K is not morphic. In exact data for t ≤ 30 the first fork occurs at or below D_{t+1}, and r_t ≤ 5.

**Status.** All results are proved here by hand; the data in Section 7 are separate, and no proof uses them. Taken from our notes: K is morphic if and only if it has finitely many columns ([RM, Lemma 11], [PL, end of §3]); a few elementary facts on lengths and on the expansion tree are quoted from [RM] and [OP] where they are used; they do not depend on the conditions studied there. *Reading.* The proofs follow source texts that a second AI reader has read. No false step was found, and the repairs and clauses asked for are included. The explicit inequality (5), Lemma 8 with its constants, and the remark at the end of Section 6 were written for this note. The present text was then read in full by a blind AI referee, who rebuilt every proof, including these three parts, compared the statements quoted from our notes with their sources, and reproduced the table of Section 7 with a separate program. The referee did not open [DC]. No false step was found. The repairs asked for concern one added reason, the wording of the data section, and the second half of the remark at the end of Section 6, which comes from the referee. They have not been read again.

**Disclosure.** These results were discovered with AI research tools, directed by the author.

---

## 1. Setting

Let P(x) = K₁ + … + K_x, P(0) = 0. The *cut* x ≥ 0 is the place after the first x letters, and K(p, q] = K_{p+1}…K_q. K equals its own run-length sequence, so letter number y+1 is the length of the run that starts at the cut P(y). The runs alternate and the first one consists of 1s. So for y ≥ 0

the letter after the cut P(y) is 1 if y is even and 2 if y is odd,  (1)

and for y ≥ 1 the letter before the cut P(y) is the other one. K contains no 111 and no 222.

The **column** of the cut p is the infinite list of digits

c(p) = (K_{P^i(p)+1})_{i≥1},

and c_t(p) is the string of its first t digits. By (1), digit number i tells the parity of P^{i−1}(p). The column of P(p) is c(p) without its first digit. Two cuts **fork at t** if their columns agree in exactly t digits.

Put F(m) = P(m) + 1, D₀ = 1 and D_{j+1} = F(D_j). So D_j = 1, 2, 4, 7, 11, 18, 28, …. Since three successive letters contain a 2, F(m) ≥ m + ⌊m/3⌋ + 1 ≥ 4m/3. Since letters are at most 2, F(m) ≤ 2m + 1. So

(4/3)^j ≤ D_j ≤ 2^{j+1} − 1.  (2)

If there is a fork at t, let f_t be the least cut f such that two of the cuts 0, …, f fork at t, and let J_t be the least j with f_t ≤ D_j. Thus J_t measures the place of the first fork on the scale of the expansion. The cuts 0 and 1 differ in the first digit, so J_t ≥ 1 for t ≥ 1.

*Morphic* means: the image, letter by letter, of a sequence generated from one letter by a substitution. K is morphic if and only if it has only finitely many columns [PL, end of §3], [RM, Lemma 11]. Whether K is morphic is open.

## 2. Results

> **Theorem 1 (a finite test).** Let t ≥ 1. If two cuts of K fork at t, then two of the cuts 0, …, D_{2^t} do. More exactly, J_t is at most the number of different strings c_t(p), 1 ≤ p ≤ D_{J_t−1}. If no two cuts of K fork at t, then the first t digits of a column determine the whole column, and K is morphic.

> **Corollary 2.** Suppose that K is not morphic. Then J_t ≤ 2^t is defined for every t ≥ 1. For H, k ≥ 1 let v_k(H) be the number of different strings c_k(p), 0 ≤ p ≤ D_H. Then
>
> v_k(H) ≥ min(k + 1, H + 1).  (3)

For the second bound let there be a fork at t. Call a cut p with 1 ≤ p < f_t *marked* if its string is new: c_t(p) ≠ c_t(q) for all 1 ≤ q < p. Let r_t be the number of *runs* of marked cuts, that is, of maximal sets of successive marked cuts. Let B_t be the number of strings u of t digits that are followed by both letters before the first fork: there are cuts 1 ≤ p, q < f_t with c_t(p) = c_t(q) = u and K_{p+1} ≠ K_{q+1}. This is a branching along the row. A fork is a branching down the column. Let L_t be the least j with D_j ≥ 2^t.

> **Theorem 3.** Let t ≥ 1, and suppose that there is a fork at t. Then
>
> J_t ≤ r_t + L_t, r_t ≤ B_t + 1, L_t ≤ ⌈t·log 2/log(4/3)⌉.  (4)

The last theorem uses the expansion tree of [OP, §1.2]. The *bias* β(w) of a word w is (#2 − #1)/length. The *pieces* are occurrences of the words 2, 11, 12, 21 in K. The root of the tree is the letter K₂. The children of a piece are the parts of its expansion inside K, which is cut as 2|2, 12|2, 2|11, 2|21 or 11|2, or is itself one piece (11, 12 or 21). Let N_j = P^j(2). The pieces at depth j, in order, fill K(1, N_j]. For i ≥ 1 let x_i be the supremum, over all these cuts of the tree, of the absolute difference between the biases of the two parts after i more expansions. Let M_h = β(K(1, N_h]).

> **Theorem 4 (one early fork at each scale).** Suppose that
> - (a) Σ_{h≤i<2h} x_i → 0 as h → ∞;
> - (b) there are constants C, Λ and heights t₁ < t₂ < … with t_{n+1} ≤ Λt_n such that for each n there is a fork at t_n, and J_{t_n} ≤ C·t_n.
>
> Then the letter 2 has density 1/2 in K. Without hypothesis, for every t ≥ 4 for which there is a fork at t,
>
> |M_t| ≤ 2·Σ_{⌊t/4⌋≤i≤J_t+t+1} x_i + 10·0.9^t.  (5)

> **Corollary 5.** In (b) it is enough that there is a fork at t_n (so K is not morphic) and that r_{t_n} ≤ C·t_n or B_{t_n} ≤ C·t_n.

Corollary 5 follows from (4).

**What this does not give.**
- *Hypothesis (a) is open*, even x_i → 0.
- *Hypothesis (b) is open.* It contains that K is not morphic: a morphic K has finitely many columns, so it has no forks at large t. So Theorem 4 does not help to prove that K is not morphic. If K is not morphic, Theorem 1 gives only J_t ≤ 2^t, one exponential away from (b), but see the remark at the end of Section 6.
- We have no bound for r_t and B_t but the trivial one, 2^t. By Theorem 3 a linear bound for r_t, for one t in every interval [H, ΛH], would give (b).
- Nothing follows for Keane's question whether the density is 1/2.

**Comparison with [OP, Theorem 1].** There a stronger condition on the same x_i is assumed: the block sums Σ_{bh≤i<(b+1)h} x_i, squared and added over all b ≥ 1, tend to 0. The conclusion is that 2 has a density, which is 1/2 if and only if K is not morphic. The stronger condition implies (a), and for sequences of numbers the converse is false [OP, §8]. So here less is asked of the x_i. The price is (b), a quantitative form of "K is not morphic". We do not know whether (a) alone gives the conclusion of [OP, Theorem 1].

## 3. Crossing a letter

For a letter b let b̄ = 3 − b. For letters a define maps on strings by g_a(∅) = ∅ and g_a(bv) = b̄·g_b^a(v), where g_b^a is g_b applied a times. By induction on the length, g₁ and g₂ are bijections on the strings of each length. For all p and t

c_t(p+1) = g_a(c_t(p)) with a = K_{p+1}.  (6)

Indeed, let b be the first digit of c(p). The run that starts at P(p) consists of a letters b. So from P(p) to P(p+1) = P(p) + a one crosses a letters b. The digits after the first follow by induction on t. The first digit changes, since p and p + 1 have different parities.

## 4. Proof of Theorem 1 and Corollary 2

> **Lemma 6 (closure).** Let t, m ≥ 1. Suppose that no two of the cuts 0, …, F(m) fork at t, and that every string c_t(p) with 1 ≤ p ≤ F(m) is equal to c_t(r) for some r with 1 ≤ r ≤ m. Then for all cuts p of K the string c_t(p) determines the whole column c(p).

*Proof.* Put M = F(m) ≥ 2.

*The map T.* For p ≤ M put T c_t(p) = c_t(P(p)). This string consists of the digits 2, …, t+1 of c(p). It depends only on c_t(p), since there is no fork at t among these cuts.

*Edges.* Let the *edge* at the cut p be the triple (c_t(p), K_{p+1}, c_t(p+1)), and let E be the set of the edges at the cuts 0 ≤ p < M. To an edge (u, a, v) in E we assign its *image*: the path of a edges from Tu to Tv in which each letter is the first digit of u, and the strings between follow by (6). For the edge at a cut p < M these are the edges at the cuts P(p), …, P(p+1) − 1.

*Claim: all edges of these images are in E.* The edge at the cut 0 is its own image. Let 1 ≤ p < M. The image has one or two edges, so each of them is the first or the last.

First edge: choose r ≤ m, r ≥ 1, with c_t(r) = c_t(p). The first edge starts at T c_t(p) = c_t(P(r)), and its letter is the first digit of c(p), which is that of c(r). So it is the edge at the cut P(r). And P(r) ≤ P(m) = M − 1.

Last edge: p + 1 ≤ M, so there is s with 1 ≤ s ≤ m and c_t(s) = c_t(p+1). The last edge ends at T c_t(p+1) = c_t(P(s)). Its letter stands before the cut P(p+1), so it is not the first digit of c(p+1), which is that of c(s). It is therefore also the letter before the cut P(s). As the maps g are bijections, the end and the letter determine the start. So it is the edge at the cut P(s) − 1, and 0 ≤ P(s) − 1 < M. This proves the claim.

*All of K.* Suppose that the edges at the cuts 0, …, n − 1 are in E, n ≥ 2. Their images, one after another, form a path that starts at T c_t(0) = c_t(0). Its letters are runs of the lengths K₁, …, K_n with the letters given by (1), that is, K₁…K_{P(n)}. By (6) the strings on a path are determined by its start and its letters. So the path consists of the edges at the cuts 0, …, P(n) − 1. By the claim they are in E. Also c_t(P(p)) = T c_t(p) for all p ≤ n. As P(n) > n for n ≥ 2, we reach all cuts, starting with n = M. So c_t(P(p)) = T c_t(p) for all p ≥ 0. Hence c_t(p) determines c_t(P^i(p)) for all i, and so all digits of c(p). ∎

The proof uses that a run has at most two letters.

*Proof of Theorem 1.* Let V_j be the set of the strings c_t(p), 1 ≤ p ≤ D_j. Let j ≥ 1. If there is no fork at t among the cuts 0, …, D_j, and V_j = V_{j−1}, then Lemma 6 with m = D_{j−1} shows that there is no fork at t in K. So if there is a fork at t, the inclusions V₀ ⊂ V₁ ⊂ … ⊂ V_{J_t−1} are all strict. As |V₀| = 1, J_t ≤ |V_{J_t−1}| ≤ 2^t. If there is no fork at t, then t digits of a column determine the next digit. Use this at p, P(p), P²(p), …: c_t(p) determines c(p) at all cuts. So K has at most 2^t columns, and it is morphic. ∎

*Proof of Corollary 2.* The first claim is Theorem 1. For (3) fix H ≥ 1. The cuts 0 and 1 give v₁(H) = 2, and v_t(H) does not decrease in t. Let t ≥ 1. If there is a fork at t among the cuts 0, …, D_H, then v_{t+1}(H) ≥ v_t(H) + 1. If not, the sets V₀, …, V_H of the last proof increase strictly, since there is a fork at t later, and so v_t(H) ≥ H + 1. If the first case holds for all t < k, then v_k(H) ≥ k + 1. Otherwise v_k(H) ≥ H + 1. ∎

## 5. Proof of Theorem 3

Let f = f_t and r = r_t. The cut 1 is marked, since f ≥ 2. Let the runs of marked cuts have the lengths ℓ₁, …, ℓ_r and the last elements e₁ < … < e_r. So e₁ = ℓ₁. Their number V = ℓ₁ + … + ℓ_r is at most 2^t.

*r ≤ B_t + 1.* Let a run after the first start at the cut p. Then p − 1 ≥ 1 is not marked. So there is q with 1 ≤ q < p − 1 and c_t(q) = c_t(p−1) =: u. The letters K_{q+1} and K_p are different. Otherwise (6) gives c_t(q+1) = c_t(p) with 1 ≤ q + 1 < p, and p is not marked. So u is counted in B_t. Two runs do not give the same u: when the second one starts at p′ > p, the string u at p′ − 1 has been followed before by both letters, at q and at p − 1. So c_t(p′) has occurred at q + 1 or at p, and p′ is not marked.

*Short gaps.* Let 1 ≤ m < f. If F(m) < f, some cut in (m, F(m)] is marked. Otherwise Lemma 6 applies to m, and there is no fork at t in K. With m = e_i this gives e_{i+1} ≤ F(e_i) + ℓ_{i+1} for i < r: the next run starts at or below F(e_i) (if F(e_i) ≥ f this is trivial). With m = e_r it gives f ≤ F(e_r).

*Adding up.* F(x + d) ≥ F(x) + d for d ≥ 0. So by induction e_i ≤ F^{i−1}(ℓ₁ + … + ℓ_i): indeed e_{i+1} ≤ F^i(ℓ₁ + … + ℓ_i) + ℓ_{i+1} ≤ F^i(ℓ₁ + … + ℓ_{i+1}). Hence f ≤ F^r(V). With L = L_t we have D_L ≥ 2^t ≥ V. So f ≤ F^r(D_L) = D_{L+r}, and J_t ≤ r + L. The bound for L_t follows from (2). ∎

## 6. Proof of Theorem 4

**Two complementary words.** For a cut p and j ≥ 0 let W_j(p) = K(P^j(p), F^j(p)].

> **Lemma 7** (compare [FE, Lemmas 8.1 and 8.2]). W_j(p) has at least (4/3)^j − 1 letters and is determined by the first j digits of c(p). If p and q fork at t, then W_{t+1}(q) arises from W_{t+1}(p) by exchange of 1 and 2.

*Proof.* W₀(p) is empty. Since F^{j+1}(p) = P(F^j(p)) + 1, the word W_{j+1}(p) consists of the complete runs whose lengths are the letters of W_j(p), and of the first letter of the next run. The runs alternate, and the first letter of W_{j+1}(p) stands after the cut P^{j+1}(p), so it is digit j + 1 of c(p). So W_j(p) and this digit determine W_{j+1}(p), and the other value of the digit gives the word with 1 and 2 exchanged. If W_j(p) has n letters, W_{j+1}(p) has at least n + ⌊n/3⌋ + 1 ≥ (4n + 1)/3 letters, that is, one more than the length grows at least by the factor 4/3 in each step. ∎

**Comparison with the root.** For an interval w = K(p, q] let Δ(w) = #2 − #1 in w.

> **Lemma 8.** Let 1 ≤ k ≤ S, and let w = K(p, q] with q ≤ N_S. Then
>
> |Δ(w) − M_S·|w|| ≤ |w|·Σ_{k≤i<S} x_i + 10·2^k.  (7)

*Proof.* The k-th images of the pieces at depth S − k fill K(1, N_S]. Each has at most 2^{k+1} letters. Passing from a piece to one of its parts changes the bias, after i more expansions, by at most x_i, since the bias of the whole is a weighted mean of those of the parts. Along the path from the root to a piece at depth S − k this gives a change of at most Σ_{k≤i<S} x_i [OP, (5.1)]. So the bias of each block is within this sum of M_S. The word w consists of complete blocks, of at most two parts of blocks, and perhaps of K₁. The parts and K₁ have together at most 2·2^{k+1} + 1 ≤ 5·2^k letters. Each letter contributes at most 2 to the left side of (7). ∎

**Proof of (5).** Let p, q ≤ D_J, J = J_t, be two cuts that fork at t, t ≥ 4. Let w = W_{t+1}(p) and w′ = W_{t+1}(q). By Lemma 7, β(w′) = −β(w), and w and w′ have the same length ℓ ≥ (4/3)^{t+1} − 1 ≥ (4/3)^t. They end at or before D_{J+t+1}. For i ≥ 1, D_i + 3 ≤ N_{i+1}. This holds for i = 1 (5 ≤ 5), and three letters have a sum of at least 4, so N_{i+2} ≥ P(D_i + 3) ≥ P(D_i) + 4 = D_{i+1} + 3. So w and w′ lie in the first N_S letters, S = J + t + 2. Use (7) for both words, with k = ⌊t/4⌋, and divide by ℓ. The numbers β(w) and −β(w) are both within

Σ_{k≤i<S} x_i + 10·2^{t/4}·(3/4)^t ≤ Σ_{k≤i<S} x_i + 10·0.9^t

of M_S. So |M_S| is at most this number. The root expands to 22, and its left child carries the root's piece again. So |M_{h+1} − M_h| ≤ x_h for h ≥ 1 [OP, (5.2)], and |M_t − M_S| ≤ Σ_{t≤i<S} x_i. This gives (5).

**The density.** Assume (a) and (b). For each constant c ≥ 1, Σ_{h≤i≤ch} x_i → 0 as h → ∞, since [h, ch] is covered by a bounded number of intervals [n, 2n) with n ≥ h. In (5) with t = t_n the sum runs over ⌊t/4⌋ ≤ i ≤ (C+1)t + 1. So M_{t_n} → 0. For t_n ≤ h ≤ t_{n+1} ≤ Λt_n we have |M_h − M_{t_n}| ≤ Σ_{t_n≤i<h} x_i → 0. So M_h → 0.

Now let N_h < N ≤ N_{h+1}, h ≥ 4. Use (7) for w = K(0, N] with S = h + 1 and k = ⌊h/4⌋, and divide by N. Since P(x) − 2 ≥ (4/3)(x − 2) [RM, Lemma 1(c)] and N₁ = 3, we have N > N_h ≥ (4/3)^{h−1}. So

|β(K(0, N])| ≤ |M_{h+1}| + Σ_{⌊h/4⌋≤i≤h} x_i + 10·2^{h/4}·(3/4)^{h−1} → 0.

So 2 has density 1/2. ∎

**Remark (without the bound on t_{n+1}/t_n).** Suppose that (a) holds, and that for some sequence t_n → ∞ there is a fork at t_n and J_{t_n} ≤ C·t_n. Then (5) still gives M_{t_n} → 0. So 2 has density 1/2 *if it has a density*. Such a sequence exists if no two cuts of K have the same column, which is a conjecture of Della Corte (see [FE, §8.4]). Indeed, for D ≥ 1 two of the 2^D + 1 cuts 0, …, 2^D have the same first D digits. So they fork at some t ≥ D, and J_t ≤ L_D ≤ 2.41·D + 1 ≤ 3.41·t. This choice of cuts is that of [FE, §8.3(b)]. It does not give (b), since nothing bounds t in terms of D.

## 7. Data

The table and the list below it are exact counts on K (quotients and means are rounded). `code/forks.py` finds them for all t ≤ 30. The blind referee found the same f_t, J_t, r_t and B_t for all t ≤ 30 with a separate program, which is not included here. Both programs use (6), and both were compared with the parities of P^i(p) where these numbers are in reach. The data prove nothing for large t.

| t | 8 | 10 | 12 | 14 | 16 | 18 | 20 | 22 | 24 | 26 | 28 | 30 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| first cut f_t | 64 | 70 | 146 | 595 | 265 | 839 | 4521 | 6934 | 32475 | 26316 | 24228 | 48821 |
| J_t | 8 | 9 | 10 | 14 | 12 | 15 | 19 | 20 | 24 | 23 | 23 | 25 |
| r_t | 2 | 2 | 2 | 5 | 1 | 1 | 1 | 1 | 5 | 2 | 1 | 1 |
| B_t | 1 | 1 | 1 | 4 | 0 | 0 | 0 | 0 | 4 | 1 | 0 | 0 |

- For all t ≤ 30, J_t ≤ t + 1, 0.67 ≤ J_t/t ≤ 1.25, r_t ≤ 5 and B_t ≤ 4. The means over these t are 1.77 for r_t and 0.83 for B_t. The largest quotient J_t/t for t ≥ 9 is 1.
- The bounds of Theorems 1 and 3 are far from sharp here: at t = 24 they are 2²⁴ and, with the last estimate in (4), 63, and J₂₄ = 24.
- The 8743 cuts 0, …, D₂₀ have 8726 different strings of 20 digits; (3) gives 21.

**Heuristic, not a proof.** Suppose that the digits of the columns were independent fair coin tosses. Then the expected number of forks at t among n cuts is about n²/2^{t+2}. So one expects the first fork at a cut of order 2^{t/2}. In the data f_t/2^{t/2} lies between 1.0 and 8. If moreover D_j grows like (3/2)^j, this gives J_t ≈ t·log 2/(2 log 1.5) ≈ 0.85·t, close to the table. The same count for pairs of cuts with equal strings and different next letters suggests that B_t is bounded on average. So (b) is to be expected. But the digits of K are not random, and we have no proof.

## 8. Earlier work

- *The closure argument.* The Finite lemma of [FE, §2] has the same idea for windows of n letters in place of strings of digits: if one expansion step gives no new pair of neighbouring windows, the system is closed, and no later conflict occurs. Lemma 6 is the version for columns. The bounds of Theorem 1, (3) and Theorem 3 are not in our earlier notes.
- *Crossing.* The maps g_a and the rule (6) are in [RM, §2 and (6.1)] and [PC, (2)].
- *Counting columns anywhere in K.* If K is not morphic, the number V(k) of strings of k digits with which columns begin satisfies V(k+1) − V(k) ≥ 4096 for k ≥ 12 [PC, Theorem 1; computer-assisted]. So at least 4096 strings of length k continue in both ways. That is far more than (3) in number, but it does not say where in K the forks are.
- *Complementary words.* Lemma 7 is contained in [FE, Lemmas 8.1 and 8.2], in another notation. The columns are the "histories of parity" of Della Corte [DC, Definition 7].
- *The tree*, the numbers x_i and the steps from M_h to the density are from [OP]; the plan goes back to [RM, §6].
- We did not find Theorems 1, 3 and 4 in a short web search on 24 December 2026; no database was used.

## 9. Checks

`check.sh` (about 10 seconds, Python 3 with numpy) runs two programs and compares with `expected/`. No proof depends on them.
- `code/forks.py`: the columns of the cuts up to 70,000 to 31 digits, by (6); the data of Section 7; Theorem 1, (3) and Theorem 3 on these data, with the runs of Section 5; the claim in the proof of Lemma 6 for t ≤ 14.
- `code/criterion.py`: Lemma 7 for cuts below 400 and t ≤ 10, the tree to depth 16, and Lemma 8 there with the largest measured gaps, in exact fractions.

They do not test the hypotheses (a) and (b).

## References

- [DC] A. Della Corte, *Kolakoski sequence: links between recurrence, symmetry and limit density*, Open J. Discrete Appl. Math. 4 (2021), 29–44; arXiv:2002.08306.
- [FE] J. Paglino, *How closely can a prefix of the Kolakoski sequence follow a biased trend?*, this repository, [discrepancy/fit-error-rate](../../discrepancy/fit-error-rate/NOTE.md).
- [OP] J. Paglino, *One path for all future heights: a condition on the expansion tree of the Kolakoski sequence under which its 2s have a density*, this repository, [structure/one-path](../one-path/NOTE.md).
- [PC] J. Paglino, *The first 340 letters of the Kolakoski sequence occur in every long smooth word, and the number of its parity columns*, this repository, [structure/parity-columns](../parity-columns/NOTE.md).
- [PL] J. Paglino, *Parity lock is equivalent to morphicity for the Kolakoski word*, this repository, [structure/parity-lock-morphicity](../parity-lock-morphicity/NOTE.md).
- [RM] J. Paglino, *Density 1/2 and morphicity of the Kolakoski sequence, under a rate of cancellation*, this repository, [structure/rate-and-morphicity](../rate-and-morphicity/NOTE.md).
