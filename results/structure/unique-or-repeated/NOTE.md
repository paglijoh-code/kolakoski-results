# Unique or repeated? The full history of a typical place in iterated run-length expansions

**Author:** Johnny Paglino

**Abstract.** Expand a row of 1s and 2s again and again: each letter becomes a run of that length, runs alternate, and the first letter of each new row is free. The *history* of a place is its letter together with the first letters of the pieces below it in all later rows. (1) Either almost every history occurs only once in its row, or almost every one occurs infinitely often on both sides. Which case holds is open. (2) In the second case typical windows return after linear time, in a logarithmic mean, and first repeats occur at every large height with positive probability. (3) In both cases the first repeat of a finite history is recent: with probability above 0.96 the repeated stretch fits into a piece at most 15 rows lower than the piece in which the repeat is met. Nothing follows for the frequency of 2s in the Kolakoski sequence.

**Status.** Proved by hand, except Theorem 3(c) and the certificate in Lemma 6, which are finite computations rerun by `check.sh`. Results of our notes [DL], [FC], [SR] are used where cited. Read in full by one independent blind AI referee, who checked every proof line by line, tested the statements with separate programs and found no gap in the results. The repair to the proof of Proposition 4 and the changes of wording in Theorem 6, in the proof of Theorem 5(a) and in the credits are applied and were not read again. Theorem 6 was found, with its proof, by a second AI tool that worked in parallel.

**Disclosure.** This result was discovered with AI research tools, directed by the author.

---

## 1. Setting and results

**Expansions and columns.** Letters are 1 and 2, c̄ = 3 − c, q = 3/2, and logarithms are natural. For a word V and a letter c let I_c(V) be the word whose run lengths are the letters of V, whose first letter is c, and whose letters alternate from run to run: I₂(12) = 211. A *column* is an infinite sequence s = s₁s₂… of letters. Put W₀ = V and W_m = I_{s_m}(W_{m−1}). If a row contains V and s lists the first letters of the pieces below the first letter of V, one for each later row, then the column at the place after V is g_V(s), where g_V is a bijection of columns that changes s_{m+1} if and only if |W_m| is odd [FC, §1]. So

V *fixes* s (g_V(s) = s) if and only if |W₀|, |W₁|, |W₂|, … are all even.  (1)

Let ℓ_m(c; s) be the length of the m-fold expansion of the letter c along s. It depends on c, s₁, …, s_{m−1} only, ℓ₀ = 1 and ℓ₁ = c. As I₁(w) and I₂(w) are complementary,

ℓ_{n+1}(c; s₁…s_{n−1}1) + ℓ_{n+1}(c; s₁…s_{n−1}2) = 3ℓ_n(c; s₁…s_{n−1}) for n ≥ 1.  (2)

**Cells and types.** X is the space of *smooth* two-sided sequences x: the sequence Δx of run lengths, that of Δx, and so on, are all over {1,2}. The run that contains site 0 has index 0 in Δx. No x ∈ X contains 111 or 222. The *h-cell* of a site of x is the set of sites that lie below the same letter of Δ^h x. Its *h-type* is this letter with the first letters of the cell in the h rows below it. L_h is the length of the h-cell of site 0. An h-fold expansion of one letter is a *tile* of height h. In a row with columns, the *infinite type* of a site is its letter together with its column. This is the "history" of the abstract. For n ≤ ∞ let the *n-type* of a site be its letter with the first n letters of its column. So the n-cells of x are the sites of the row Δⁿx, with their n-types.

**Two laws.** Dekking's law ν [De] is the shift-invariant probability on X: for each h, the h-type T of site 0 has probability ℓ_h(T)/(2·3^h), and given T site 0 is uniform in its cell [SR, (1.5)]. The second law describes a typical place seen from far below. Let D_i = (a_i, j_i), i ∈ ℤ, be independent and uniform on {(1,0), (2,0), (2,1)}. Consider rows x^{(i)}, i ∈ ℤ, with Δx^{(i)} = x^{(i+1)}, in which the marked site of row i lies in a run of length a_i at offset j_i. So a_i is the letter of the marked site of row i + 1. Almost surely these data define all rows [DL, Lemma 2.1]. Take row 0 with its marked site as site 0; the rows below it give the columns. **Q** is this law. Let X_i be the infinite type of the marked site of row i. It is a function of the D_k with k < i. X_{i+1} is a function of X_i and D_i, and D_i and X_{i+1} determine X_i. Moving up one row is the shift of the independent sequence (D_i). So it preserves Q and is ergodic. *Moving along the row does not preserve Q:* site 0 has the letter 2 with probability 2/3, the next site with probability 4/9.

Count the strings of digits that lead to a given type. With n letters of the column kept,

- under Q, (row 0, s₁…s_n) has the density ℓ_{n+1}/q^{n+1} against ν ⊗ fair letters;
- under ν, (Δⁿx, the n letters below its site 0) has the density ℓ_n/qⁿ against the same law.  (3)

**(4) Exchange of laws.** *For 1 ≤ n < ∞, let an event depend only on the letters of the row and on which sites have the same n-type as site 0. Then it has the same probability under both laws in (3).* Indeed it does not change if the last letter is exchanged in all columns at once, and by (2) the mean of the first density over s_n is the second one.

**(5) Means.** *For each j ∈ ℤ the mean under ν of (length of the j-th h-cell to the right of the h-cell of site 0)/L_h is 1.* By (3) it is q^{−h} times the mean length under ν ⊗ fair letters, a law that is invariant under moving along the row; for j = 0 the value is 1.

Let γ = lim (1/h) log L_h, in probability under ν and in mean. This limit exists, and γ ≥ log(3/2) [DL, Theorem 6.1]. For n < ∞ let τ_n be the number of steps from site 0 to the next site on the right with the same n-type (under ν: from the n-cell of x to the next n-cell of its type). For h ≥ 0 let M_h be the number of sites of infinite type X₀ in the h-cell of site 0 in row 0.

> **Proposition 1 (zero–one law).** Q-almost surely (1/h) log M_h → h_*, a constant with 0 ≤ h_* ≤ γ.
> (a) If h_* = 0, almost every infinite type occurs only once in its row (**Case U**, unique). If h_* > 0, almost every one occurs infinitely often on both sides of the site (**Case R**, repeated).
> (b) In Case U, ν(τ_n ≤ C) → 0 as n → ∞ for every C. In Case R, lim_{C→∞} lim_{n→∞} ν(τ_n ≤ C) = 1.
> (c) In Case R the hypotheses of [SR, Theorem R(b) and Corollary R(d)] fail. So these two criteria for the existence of a *balanced* ergodic law (one invariant under the exchange of 1 and 2) can succeed only in Case U.

**Which case holds is open.** For x ∈ X let r_n(x) be the least t ≥ 1 with x[t, t+n) = x[0, n), and Λ_N(C) = (1/log N) Σ_{n≤N} (1/n)·ν(r_n > Cn).

> **Theorem 2 (return of windows).** In Case U, Λ_N(C) → 1 as N → ∞ for every C. In Case R, lim_{C→∞} limsup_N Λ_N(C) = 0.

This states the alternative without columns. In particular, if inf_C limsup_N Λ_N(C) > 0, then Case U holds.

The *birth height* of a word is the least height of a tile that contains it. Let λ_r be the Q-probability that the r-cell of site 0, but not the (r−1)-cell, contains a second site of type X₀. Let β_h be the Q-probability that a next copy of X₀ on the right exists and that the word from site 0 to this copy, both ends included, has birth height h.

> **Theorem 3 (every large height is charged).** (a) Σ_r λ_r = Σ_h β_h, and this is 0 in Case U and 1 in Case R.
> (b) If λ_r = 0 for one r, then λ_s = 0 for all s ≤ r. The same holds for β. So in Case R all λ_r are positive from some r on, with no gap, and so are the β_h.
> (c) (computation) λ_r = β_r = 0 for r ≤ 6.

*Remark (one mismatch).* Case U holds if and only if Q-almost surely no other site of type X₀ has a digit D₀ (letter above, offset in its run) different from that of site 0. The proof is in Section 4.

> **Proposition 4 (growth).** In Case R, h_* = γ or Σ_h β_h(5/3)^h = ∞. So if h_* < γ, then β_h ≥ (3/5)^h/h² for infinitely many h.

Two sites i ≠ j with equal infinite types form a *return*. Its *window* is the largest interval A ∋ 0 with x_{i+k} = x_{j+k} for all k ∈ A. A return is *short* if its window has at most two letters.

> **Theorem 5 (short windows).** (a) Let the row have the law ν and the column at site 0 be fair and independent of it. Then almost surely site 0 lies in no return if and only if almost surely it lies in no short return.
> (b) In Case R, with positive Q-probability at least one of the seven sites at distance ≤ 3 from site 0 lies in a short return.

The next theorem is the only result on repeats here that assumes neither case. For 1 ≤ n ≤ ∞ let S be the least r such that the r-cell of site 0 contains the next site on the right with the same n-type (S = ∞ if there is none), and let b be the birth height of the word from site 0 to this site, both ends included. So b ≤ S.

> **Theorem 6 (first repeats are recent).** Let 1 ≤ n ≤ ∞, R ≥ 1, k ≥ 0 and θ_k = (1/3)(4(2/3)^k − (1/3)^k). Then
> Q(S ≤ R and S − b ≥ 7 + k) ≤ θ_k·Q(S ≤ R).
> For n < ∞ the law may be replaced by ν. If S is replaced by the first height at which *any* second site of the same n-type appears, and b by the birth height of the word between site 0 and the nearest such site in that cell, both ends included, the bound holds with 2θ_k.

The bound does not depend on n or R. As θ₉ < 0.035, given S ≤ R the difference S − b is at most 15 with probability above 0.96. How often *new* words of a large height repeat is not controlled.

> **Proposition 7 (forced choices).** Let V be a word. For a column s fixed by V call m *forced* if V fixes no column that begins with s₁…s_{m−1}s̄_m.
> (a) Let a law on columns give each letter, given the letters before it, probability at most p < 1. Then the columns that are fixed by V and have at least F forced places have mass at most p^F.
> (b) If, for every word V, every column fixed by V has infinitely many forced places, then Case U holds, and for fair letters every word fixes a set of columns of measure 0.

**Question.** Does every column fixed by a word have infinitely many forced places? This is open.

**Not claimed.** Nothing here decides between the cases. Nothing here gives a balanced ergodic law, the ergodicity of ν, or anything about the frequency of 2s in the Kolakoski sequence K (Section 8).

## 2. Proof of Proposition 1

The sites of type X₀ in the h-cell of site 0 correspond one to one to the digit strings (D₀,…,D_{h−1}) that lead from X₀ to X_h. All strings have equal probability. So

given X₀ and X_h, site 0 is uniform among the M_h copies.  (6)

*Limit.* Let T be the shift of (D_i). Every copy of X_h in the (h+l)-cell carries the same h-cell with its columns. So M_{h+l} ≥ M_h·(M_l∘T^h). As 0 ≤ log M_h ≤ h log 2, Kingman's theorem gives log M_h/h → h_* almost surely, with h_* = sup_h E log M_h/h. M_h is at most the number of sites of the h-cell. By (3) row 0 has a density at most 4/3 against ν. So h_* ≤ γ.

*(a)* The left end of the h-cells stays bounded only if j_i = 0 for all large i, the right end only if D_i ≠ (2,0) for all large i. Both have probability 0, so the h-cells grow to the whole row on both sides. If h_* = 0, then E log M_h = 0, so M_h = 1 almost surely, for all h. If h_* > 0, then M_h → ∞ almost surely, and by (6) the probability of at most k copies to the right of site 0 in the h-cell is at most E min(1, (k+1)/M_h) → 0. The same holds on the left.

*(b)* The events {τ_n ≤ C} decrease in n. If all of them occur, one of the C distances occurs for all n. So by (4) lim_n ν(τ_n ≤ C) is the Q-probability that X₀ has a copy among the next C sites. Use (a).

*(c)* In Case R, by (b), ν(τ_n > e^{δn}) → 0 for every δ > 0, which contradicts the hypothesis of [SR, Theorem R(b)]. Let U(n,r) be the ν-probability that the n-type of site 0 occurs only once in its (n+r)-cell. By (4), U(n,r) ≤ Q(M_r = 1), which tends to 0 as r → ∞. So U(n,⌈θn⌉) → 0 for every θ > 0, and the hypothesis of [SR, Corollary R(d)] fails. ∎

## 3. Proof of Theorem 2

All probabilities in this section are under ν. Let R_h = L_h/L_{h−1}.

**Lemma 1.** (i) ν(R_h > r) ≤ 1/r for r ≥ 2. (ii) ν(L_h ≤ l) ≤ l(2/3)^h. (iii) Fix κ > 0 and let H(n) be the least h ≥ 1 with κL_h ≥ n. Let B_h be events with ν(B_h) ≤ η ≤ 1/2 for h ≥ h₀. Then limsup_N (1/log N) Σ_{n≤N} (1/n)ν(B_{H(n)}) ≤ 4η(2 + log(1/η)).

*Proof.* (i) Given the h-type, site 0 is uniform. At most one half of the cell is shorter than L_h/r, and its share is less than 1/r. (ii) There are 2^{h+1} types, each of mass L_h/(2·3^h). (iii) For h ≥ 2, H(n) = h means κL_{h−1} < n ≤ κL_h, so these n have total weight Σ1/n ≤ 1 + log R_h. By (i), E[log R_h; B_h] ≤ ∫₀^∞ min(η, e^{−t})dt = η log(1/η) + η. So the heights h₀ ≤ h ≤ 4 log N contribute at most 4 log N·η(2 + log(1/η)), and the heights below h₀ contribute O(1). For h > 4 log N, (ii) gives ν(κL_{h−1} < N) ≤ (N/κ)(2/3)^{h−1}. As 4 log(3/2) > 1.6, these heights contribute o(1), also with the weight 1 + log R_h. ∎

*Case R.* Let 0 < η ≤ 1/6 and κ = η. By Proposition 1(a) and (4) there is C₁ such that for every h ≥ 1, outside an event of probability η, the h-type of site 0 has a copy among the next C₁ h-cells. By (5) and Markov's inequality this copy starts at most (C₁/η)L_h sites to the right, outside a further event of probability η. By (i), R_h ≤ 1/η outside a further one. Let B_h be the union of these three events. Let h = H(n); here h ≥ 2, since κL₁ < 1. If B_h does not occur and the window x[0,n) lies in the h-cell, then r_n ≤ (C₁/η)L_h ≤ (C₁/η²)L_{h−1} < C₁η^{−3}n. If H(n) = h, then n ≤ ηL_h. Given the h-type, the window leaves the h-cell with probability at most n/L_h, and Σ_{n≤ηL_h}(1/n)(n/L_h) ≤ η. So this costs at most η for each height h ≤ 4 log N, and o(1) for the others, as in Lemma 1. Altogether limsup_N Λ_N(C) ≤ 12η(2 + log(1/(3η))) + 4η for C ≥ C₁η^{−3}. Let η → 0.

**Lemma 2 (cells grow).** For all K, η > 0 there are k and h₀ with ν(L_{h+k} < K·L_h) ≤ η for h ≥ h₀.

*Proof.* By [DL, proof of Theorem 6.1, Steps 2 and 3], log(L_i/L_{i−1}) = Φ_i∘θ^i with θ an ergodic shift, 0 ≤ Φ_i → Φ_∞ almost surely, and EΦ_∞ = γ > 0. For fixed k the difference between log(L_{h+k}/L_h) and Σ_{h<i≤h+k} Φ_∞∘θ^i tends to 0 in probability as h → ∞. The law of this sum does not depend on h, and by Birkhoff's theorem the sum tends to ∞ in probability as k → ∞. ∎

*Case U.* Fix C ≥ 1, let 0 < η ≤ 1/40 and κ = η^{−2}. Let p = ⌊n/2⌋. The row seen from p has the law ν too, and L_h, H(n) are now taken at p. Put h = H(n). If n is large, then h ≥ 2 and L_{h−1} < η²n. Take k and h₀ from Lemma 2 with K = Cκ/η. Let B_h be the union of the following events, each of probability at most η for all large h:

- the nine (h−1)-cells around p, with numbers −4 to 4, have total length above (9/η)L_{h−1} (use (5));
- L_{h+k} < (Cκ/η)L_h;
- p is among the last ηL_{h+k} sites of its (h+k)-cell;
- the (h−1)-type of p occurs again among the next 2^{k+1} cells of height h−1 (Proposition 1(b)).

Suppose r_n = t ≤ Cn and the first three do not occur. The nine cells have length less than 9ηn < n/2 − 1, so they lie in the window. By the decoding lemma [DL, Lemma 6.2], for which three cells on each side are enough, x[0,n) = x[t,t+n) implies that p and p + t have the same (h−1)-type and the same position in their (h−1)-cells. As L_h ≥ n/κ, we have L_{h+k} ≥ Cn/η. So p + t is in the same (h+k)-cell, which has at most 2^{k+1} cells of height h−1. So the fourth event occurs. Hence ν(r_n ≤ Cn) ≤ ν(B_{H(n)}) for large n, and by Lemma 1(iii) limsup_N (1 − Λ_N(C)) ≤ 16η(2 + log(1/(4η))). Let η → 0. ∎

## 4. Heights: proofs of Theorem 3 and Proposition 4

**Lemma 3.** Let 𝒱 be a finite set of words. There is a finite string p such that no word of 𝒱 fixes a column that begins with p.

*Proof.* No word fixes all columns that begin with a given string [FC, Lemma 3 and the consequences after it]. This rests on the identity |W_{i+2}| + |W′_{i+2}| = 9|W_i|/2 for the two choices of s_i, for even |W_i|: the exponent of 2 falls for one of them. So if V fixes some column that begins with the present string, the string can be prolonged until some |W_m| is odd. Then V fixes no column beyond, by (1). Treat the words of 𝒱 one after the other. ∎

*Proof of Theorem 3.* (a) is Proposition 1(a), since the h-cells exhaust the row. (b) Let J_i be the first height above row i at which X_i has a second copy in the cell, and b_i the birth height of the word from the marked site of row i to the next copy of X_i on the right (∞ if there is none). A copy of X₁ carries the whole expanded cell. So it gives a copy of X₀ whose common cell with site 0 is one step higher, and the word from site 0 to that copy lies in the expansion of the word in row 1. The next copy of X₀ on the right is not farther. The expansion of an h-tile is an (h+1)-tile. Hence

J₀ ≤ J₁ + 1, b₀ ≤ b₁ + 1.  (7)

By (7) and stationarity, {J₁ ≤ r−1} ⊆ {J₀ ≤ r}, and the difference has probability Q(J ≤ r) − Q(J ≤ r−1) = λ_r. Let λ_r = 0. Then, up to null sets, {J₀ ≤ r−1} ⊆ {J₀ ≤ r} = {J₁ ≤ r−1}, and the first and the last event have the same probability. So {J₀ ≤ r−1} is invariant under the shift, and its probability is 0 or 1. It is not 1: if J₀ ≤ r−1, then the column of site 0 is fixed by one of finitely many words, those between two sites of a tile of height ≤ r−1. (For a copy on the left, the word fixes the column of the copy, which is the same column.) By Lemma 3 this is impossible for the columns that begin with some string p, and by (3) these have positive Q-probability, given any row. So Q(J₀ ≤ r−1) = 0, and with λ_r = 0 also Q(J₀ ≤ r) = 0. For β the proof is the same, with b in place of J.

(c) If J₀ ≤ 6 or b₀ ≤ 6, then a word V between two sites of one tile of height ≤ 6 fixes an infinite column, where the letters at both sites are equal. `check.sh` lists these words, 268 of even length, and expands them along all columns: none fixes a string of 27 letters. Two of them, 2211212212112112 and 2211211212212112, fix one of 26. ∎

*Proof of Proposition 4.* Let n < ∞. Under ν ⊗ fair letters, moving along the row preserves the law. So moving to the next site of the same n-type preserves the law conditioned on an n-type, and by (3) Q has a constant density on each n-type. So under Q the successive gaps between the copies of the n-type of site 0 to its right form a stationary sequence. In Case R let n → ∞. For each j the position of the j-th copy to the right does not decrease with n, and it is at most the position of the j-th copy of X₀. So it is constant from some n on. Its final value is a site of type X₀, and no copy of X₀ is ever skipped, so it is the j-th copy of X₀. Hence the gaps converge almost surely to the gaps G₁, G₂, … between the copies of X₀, and these are stationary under Q. Suppose E_Q G₁ < ∞. By Birkhoff's theorem (G₁ + … + G_j)/j has a finite limit, so among the t sites to the right of site 0 at least a positive (random) share are copies, for large t. With probability tending to 1 at least e^{(γ−ε)h} sites of the h-cell are to the right of site 0, as the length of the cell is e^{γh+o(h)} and site 0 is uniform in it up to a factor 2. So M_h ≥ e^{(γ−2ε)h} with probability tending to 1, and h_* = γ. If E_Q G₁ = ∞, use that a word of birth height h has at most 4(5/3)^h letters [SR, (1.4)]: ∞ = E_Q G₁ ≤ 4Σβ_h(5/3)^h. ∎

*Proof of the remark on one mismatch.* In Case U there is no other copy. In Case R let another site have the type X₀. Go up from both sites as long as the types and the digits agree. X_{i+1} is a function of X_i and D_i, so the types agree one row higher too. The two lines meet at the children of one letter 2, and there the offsets differ. So the process stops at some row k ≥ 0, with equal types and different digits. For some k this has positive probability. By stationarity it has the same probability at row 0. ∎

## 5. Short windows: proof of Theorem 5

Let (i, j) be a return. Crossing equal letters from equal columns gives equal columns, in both directions. So all pairs (i+k, j+k), k in the window, are returns. A window may be infinite for all we use.

*Lifting.* Let i be in the interior of the window: x_{i−1} = x_{j−1} and x_{i+1} = x_{j+1}. As runs have length at most 2, these letters fix the length of the run of i and the offset in it, and they are the same for j. So the parents of i and j are a return in the row above. *The distance falls.* Let d = |j − i| and let d′ be the distance of the parents, that is, the number of run starts in (i, j] (for i < j). By (1) d is even, so d ≥ 2. If d′ = d, then all sites of (i, j] are run starts, so j has offset 0, hence so has i. So the runs of i, …, j−1 have length 1, and so has that of j. This gives 1^{d+1} in the row above, which is impossible. So d′ < d.

*Process.* Given a return whose window has at least three letters: if the site is not interior, move both sites by one place to the inside. Then lift. Repeat. As the distances fall, the process ends after finitely many steps at a short return.

(a) Let N be the event that site 0 lies in a short return, and let N be null. Moving site 0 along the row by one place preserves ν ⊗ fair letters, in both directions. Moving up maps this law to one with density y₀/q against it, where y is the new row: by [DL, Lemma 2.1(d)] Δx has this density, and the new column is x₀, the letter of the run of site 0, followed by the column at the start of this run. By the same lemma x₀ is fair given Δx and the offset. Given x, the column at the start of the run is the image of the old column under a bijection that preserves fair letters. So the new column is fair and independent of Δx. So the preimage of a null set under each of the three moves is null. The event that site 0 lies in a return is contained in the union of the preimages of N under the countably many finite sequences of moves. So it is null. The converse is clear.

(b) In Case R site 0 has a next copy on the right, almost surely. Apply the process to this pair, moving to the right at a left end of the window and to the left at a right end. So all choices are measurable. Let e be the distance between the present site and the ancestor of site 0 in the same row. One move is enough before each lift, and it gives at most e + 1. A lift replaces the distance by the number of run starts among as many consecutive sites, and four consecutive sites are not all run starts, since the row above has no 111. So e ≤ 3 after every lift. Hence for some k, with positive probability, a site within 3 places of the marked site of row k lies in a short return. By stationarity the same probability holds for row 0. ∎

We do not know whether site 0 itself can be taken in (b), because Q is not invariant along the row.

## 6. Recent repeats: proof of Theorem 6

**Lemma 4 (fringes).** Let a word w occur in two rows y, y′ ∈ X. Delete the first and the last run of w; the other runs are complete in both rows, and their lengths form a word w₁ that occurs in Δy and in Δy′. Continue with w₁. As long as this is possible, call a letter of Δ^k y *touched* if it has a descendant in the occurrence of w. Then at most 4 touched letters lie to the left of w_k, and at most 4 to the right.

*Proof.* For k = 0 there are none. Suppose it holds for k, and let P₁, …, P_e be the touched letters of Δ^{k+1}y up to and including the parent of the first run of w_k. If e ≥ 5, then the runs below P₂, P₃, P₄ consist of touched letters to the left of w_k, and so does at least one letter below P₁. As P₂P₃P₄ ≠ 111, these are at least 1 + 4 = 5 letters, a contradiction. The same holds on the right. ∎

**Lemma 5 (eight cells).** If a word of birth height at most h occurs in a row y ∈ X, the occurrence touches at most eight h-cells.

*Proof.* Compare it with an occurrence inside one h-tile of some row y′. There only one letter of Δ^h y′ is touched. If w_h existed and h ≥ 1, then the parents of the first and of the last run of w_{h−1} and a letter of w_h would be three touched letters. So for some k < h the word w_k has at most two runs. By the proof of Lemma 4 the touched letters of Δ^{k+1}y up to the parent of the first run of w_k are at most 4, and those from the parent of the last run on are at most 4. So at most 8 letters are touched in row k + 1, and not more in higher rows. ∎

**Pairs.** Let n < ∞. By (4) and (3) we may use ν and the row Δⁿx. A site i of a tile of height r below the letter 2, with n further letters below, is site 0 with probability ℓ_n(i)/(2·3^{n+r}), where ℓ_n(i) is the length of the n-cell below i. So Q(S = r) is the sum of this weight over all pairs (i, j) in such tiles, where i is in the first half, j in the second, and j is the next site with the n-type of i. Whether this is so depends only on the word from i to j and the column at i. Let B_{h,d} be the part of the sum for r = h + d from the pairs whose word has birth height h.

**Lemma 6 (transfer).** For all n < ∞ and h ≥ 1

B_{h,d+2} = B_{h,d+1} − (2/9)B_{h,d} for d ≥ 7, and (2/3)B_{h,7} ≤ B_{h,8} ≤ B_{h,7}.  (8)

*Proof.* Expand the letter 2 along d letters and mark the cut between the halves. For nonempty words u, v with |u| + |v| ≤ 8 let N_d(u,v) be the number of the 2^d strings for which u stands directly to the left of the cut and v directly to the right. A pair (i, j) with a word of birth height h crosses the cut and touches at most eight h-cells, by Lemma 5. Let u and v be the letters above these cells on the two sides. Given them, the remaining h + n letters can be read at the left end of u instead of the left end of the tile, since crossing is a bijection. The word uv and these letters decide which i in the first cell and j in the last cell form a pair of the required kind, and with what weight. So

B_{h,d} = Σ_{u,v} N_d(u,v)·W(u,v)/(2·3^{n+h+d}), where W ≥ 0 does not depend on d.

N_{d+1} arises from N_d by a linear map with nonnegative coefficients that does not depend on d: each context one row lower lies below a unique shortest context, and for each string the new first letter and the new letter at the cut determine each other. The program finds, for all contexts,

N₉ = 3N₈ − 2N₇ and 2N₇ ≤ N₈ ≤ 3N₇.

Applying the linear map repeatedly gives N_{d+2} = 3N_{d+1} − 2N_d for all d ≥ 7. Insert this in the formula for B. ∎

*Proof of Theorem 6.* Let n < ∞. Fix h and let B₇ = B_{h,7} > 0 (otherwise B_{h,d} = 0 for all d ≥ 7). The roots of λ² = λ − 2/9 are 2/3 and 1/3. So with z = 3B_{h,8}/B₇ − 1 ∈ [1,2]

B_{h,7+t} = B₇[z(2/3)^t + (1 − z)(1/3)^t], t ≥ 0.

The part t ≥ k of the sum over all t ≥ 0 is the fraction [2z(2/3)^k + (1−z)(1/3)^k]/(1+z). It increases with z, and for z = 2 it is θ_k. Leaving out the terms with h + 7 + t > R, or adding those with d < 7, does not increase the share of the terms with t ≥ k. Sum over h. This is the first claim. By (4) it holds for ν and Q.

*n = ∞.* The next copy of the n-type moves to the right as n grows. It is constant from some n on, or leaves every bounded set. For the last claim, the first height does not decrease with n. If it stays ≤ R it is constant from some n on, and then so is the finite list of copies in that cell. So the indicators of {S ≤ R} and of {S ≤ R, S − b ≥ 7 + k} converge almost surely, and the bound passes to the limit.

*Any second site.* Let r ≤ R be the first height at which a second site of the n-type appears. Then site 0 is alone in its half of the r-cell, and all copies in this cell are in the other half. Take the nearest one. The two are neighbours in the list of copies, so they are a pair as above, read from the left or from the right. Both ends of a pair have the same weight. So the probability in question is at most twice that of the first claim, which is at most 2θ_k·Q(S ≤ R), and S ≤ R implies that a second site has appeared. ∎

## 7. Forced choices: proof of Proposition 7

(a) Let P be the law. For a string w = s₁…s_m let Z(w) = 0 if V fixes no column that begins with w. Otherwise let Z(w) be the product, over the forced places i ≤ m of w, of 1/P(s_i | s₁…s_{i−1}). (Whether i is forced depends only on s₁…s_i, given that V fixes some column beyond.) If only one next letter is possible, Z is divided by the conditional probability of this letter and is 0 for the other one, so its conditional mean does not change. If both are possible, Z does not change. So Z is a martingale with mean at most 1. On the columns fixed by V with at least F forced places, Z ≥ p^{−F} from some m on. By Fatou's lemma their mass is at most p^F.

(b) Under the hypothesis (a) holds for all F, so Fix(g_V) has mass 0 for every law as in (a). Fair letters have p = 1/2. Under Q, given row 0, by (2) and (3) the letter s_n has the conditional probability ℓ_{n+1}(c; s₁…s_n)/(3ℓ_n(c; s₁…s_{n−1})) ≤ 2/3. There are countably many words. So Q-almost surely no word fixes the column of site 0, and X₀ has no second copy. ∎

*Remarks.* 1. For fair letters, "almost every fixed column of every word has infinitely many forced places" is equivalent to "every word fixes a set of measure 0", the open statement (E) of [FC]. So the question replaces "almost every" by "every". 2. By (1), m is forced for s if and only if the word W_m that belongs to s₁…s_{m−1}s̄_m fixes no column at all. We do not know a word that fixes any column [FC]. If there is none, the answer is yes for an empty reason.

## 8. What is open, and what does not follow

- **No balanced law, no ergodicity.** By Proposition 1(c) Case U is necessary for two criteria of [SR]. It is not known to be sufficient: they need returns that are late at an exponential rate. In Case R they fail, but it would not follow that no balanced ergodic law exists or that ν is not ergodic.
- **Nothing about K.** The Kolakoski sequence K with its columns is one point, of Q-measure 0. Della Corte conjectures that two different cuts of K never have the same column [DC, Conjecture 1]. This has the form of Case U for K; we do not know an implication in either direction.
- **Control {1,3}.** There every word of even length fixes every column [FC, §8]. So a row has at most four infinite types, and the analogue of Case R holds. Lemma 3 is false there. A proof of Case U over {1,2} must use that one letter is even.
- **Control {1,8}.** Lemma 3 holds there with the same proof, but the words 1⁸ and 8⁸ fix the column 1818… [FC, §8]. So the word 1⁸8⁸, followed by a 1, joins two sites of equal infinite type. A proof that no infinite type ever repeats must therefore separate {1,2} from {1,8}; for Case U this is not needed.

## 9. Prior work

That columns are histories of parities is due to Della Corte [DC]; the maps g_V go back to Shen [Sh], see [FC]. Types, cells, U(n,r), τ_n and the criteria in Proposition 1(c) are from [SR], which treats finite types at the exponential scale; the zero–one law and the linear scale are new here. A site with its infinite type is a marked letter in the sense of [MR]. The digits D_i, the growth of L_h and the decoding lemma are from [DL]. Its Section 8 bounds the exponent of the return times of windows; Theorem 2 is not contained in it. [FC] asks which columns one word fixes, for fair letters. Its open statement (E) and Case U concern different laws, and we do not know whether one implies the other. [MR] proves that two cuts of one row with equal columns are at least 16 apart (computer-assisted); Theorem 3(c) speaks of heights. The lifting of returns in Section 5 is the decoding of marked words in [MR, Section 5.1]; new here are the probability statements of Theorem 5. The count in Lemma 4 (three consecutive letters have at least four children) is the one used in the decoding lemma of [DL]. That a fixed set without interior need not have measure 0 is well known for groups acting on trees, see [FC].

We did not find the results of Section 1 in the literature or in our earlier public notes. The search was short: a keyword search of our list of about 100 papers on the Kolakoski sequence and of our own notes, and a reading of the 21 titles that arXiv lists for "Kolakoski" (December 2026). Review databases were not searched.

## 10. Checks

`check.sh` (about 5 seconds, Python 3, standard library) reruns `code/check.py` and compares the output with `expected/check.expected`. Two parts are used in proofs: the vectors N_d of Lemma 6 (by the linear map and, for d ≤ 9, by full expansion) and the words of Theorem 3(c). Both were computed before by separate programs, with the same results. The other parts test small cases: Lemma 6, the first claim of Theorem 6 and (4) for n = 1, 2 and r ≤ 12, exactly; Lemma 1(i), (ii) for h ≤ 12; Lemma 5 for h ≤ 7 (largest value seen: 4); lifting in Section 5 for 3-types in tiles of height ≤ 9 (letters, offsets and distances of the parents, not their columns); Proposition 7(a) for strings of 7 letters. No finite table can decide between the cases.

## References

- [DC] A. Della Corte, *Kolakoski sequence: links between recurrence, symmetry and limit density*, Open J. Discrete Appl. Math. 4 (2021), 29–44; arXiv:2002.08306.
- [De] F. M. Dekking, *What is the long range order in the Kolakoski sequence?*, in: The Mathematics of Long-Range Aperiodic Order, Kluwer, 1997, 115–125. (Quoted from [SR].)
- [DL] J. Paglino, *The size of windows under Dekking's law on smooth words*, in this repository, `results/measures/dekking-law`. (Its law μ is our ν.)
- [FC] J. Paglino, *Which columns does a word fix?*, in this repository, `results/structure/fixed-columns`.
- [MR] J. Paglino, *Marked repetitions in smooth two-letter words*, in this repository, `results/structure/marked-repetitions`.
- [Sh] B. Shen, *The Kolakoski sequence and related conjectures about orbits*, Exp. Math. 29 (2020), 54–65; arXiv:1702.08156v2. (Quoted from [FC].)
- [SR] J. Paglino, *Without balanced ergodic laws, short words keep returning*, in this repository, `results/structure/short-returns`, version 1.1.
