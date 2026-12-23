# If Dekking's law has no balanced components, typical columns are fixed by exponentially many new words at every large height

**Author:** Johnny Paglino

*Version 1 (23 December 2026).*

**Abstract.** Expand a letter 1 or 2 again and again: each letter becomes a run of that length, runs alternate, and the first letter of each new row is free. The list of these first letters is a *column*. A word *fixes* the first m letters of a column if it has even length in each of the first m rows, counted from the word itself. Dekking's law is a natural shift-invariant probability on the sequences that arise in this way; whether some of its ergodic components are balanced, that is, symmetric under exchange of 1 and 2, is open. We prove: if none is (up to total mass 0), then for every λ > 0 and large d a typical column has exponentially many different words that fix its first λd letters and that, together with the letter that follows them, appear for the first time exactly at height d. In other words, and with constants: a shortage of such words, on a fixed share of columns and for infinitely many d, gives an explicit lower bound for the mass of the balanced components. No such shortage is proved. Nothing follows for the Kolakoski sequence.

**Status.** Proved by hand, except one inequality between two numbers, (1) in Section 3, which is a finite computation in integers; two independent programs give the same integers. Results of our notes [SR] and [DL] are used where cited. *Reading.* The theorem, in the form of the source text, was confirmed line by line by one AI reader, who was not blind and who wrote the second program. The finite estimates behind Lemmas 2 and 5 had been confirmed before by another reading; it corrected one step (the position of the mark in Section 4). In writing this note several things were changed: everything is stated under Dekking's law itself, without a second law for infinite columns; the proof of Lemma 2 goes directly to the numbers A_m and ε_m of [SR]; and the proof of α ≥ log₂(3/2), the paragraph "How many is this?", the values for other numbers of levels in Section 5 and the joint proof of both parts of Theorem 1 are new. An independent blind AI referee then read the whole note, rebuilt all proofs, compared the statements quoted from [SR] and [DL] with their sources, and recomputed the integers in (1) with a third program; no gap was found. The parts just listed have had only this reader besides the writer. The changes of wording asked for were not read again. The paragraph "Literature" in Section 5 was written after this reading; the referee has not read it.

**Credits.** Theorem 1 and its proof were found by one AI research assistant, together with the entropy estimates that it needs. The way to compare two occurrences of a word through its interior runs (Lemma 3(a)), the count of placements at the first height, and the use of forced letters come from a second AI research assistant.

**Disclosure.** This result was discovered with AI research tools, directed by the author.

---

## 1. Setting and result

All logarithms are to the base 2. Letters are 1 and 2, c̄ = 3 − c, and C exchanges the letters. h₂ is the binary entropy, H(·|·) is conditional entropy.

**Words and columns.** For a word w and a letter s let I_s(w) be the word whose run lengths are the letters of w, whose first letter is s, and whose letters alternate from run to run. For a word V and first letters s₁, s₂, … put W₀ = V, W_i = I_{s_i}(W_{i−1}) and L_i(V) = |W_i|. L_i(V) depends on s₁, …, s_{i−1} only. If the rows below V begin with s₁, s₂, … at the left end of V, then at its right end the next first letter number i is s_i if L_{i−1}(V) is even, and the other letter if it is odd. So for fixed V this *crossing* permutes the strings of m letters. V **fixes** (s₁, …, s_m) if L₀(V), …, L_{m−1}(V) are even.

**Tiles.** The *tile* of height n and type (c; s₁, …, s_n) is W_n for V = c. The letter c is its *root*. The change of s_n replaces the tile by its complement. There are 2^{n+1} types, and the lengths of their tiles add up to 2·3ⁿ [SR, (1.3)]. A tile of height n is part of one of height n + 1: take the root 1. For a word w that occurs in tiles, the least height of a tile that contains w is called the height at which w **is born**. So a word born at height d occurs in tiles of all heights ≥ d and of no smaller height.

**Sequences.** X is the space of two-sided sequences x over {1,2} whose sequence of run lengths Δx is again over {1,2}, and so on without end. For x ∈ X the *n-cell* of site 0 is the piece of x below the letter (Δⁿx)₀. It is a tile; T_n is its type, L_n its length and j_n the number of its sites to the left of site 0. An H-cell is a chain of n-cells for n ≤ H, and its type determines theirs.

**Dekking's law** ν [De] is the shift-invariant probability on X under which, for every n, (T_n, j_n) is uniform on all 2·3ⁿ pairs of a type and a position in it [SR, (1.5)]. **All probabilities and means in this note are under ν.** 𝔟 is the ν-mass of the ergodic components that are invariant under C (*balanced* components). Whether 𝔟 > 0 is open. If ν is ergodic, then 𝔟 = 1.

**Growth.** There is a constant α with (1/n) log L_n → α in probability and in mean [DL, Theorem 6.1(a)], see also [SR, (5.9)]. As T_n = v has the probability L_n(v)/(2·3ⁿ) and there are 2^{n+1} types, H(T_n) = log(2·3ⁿ) − 𝔼 log L_n ≤ n + 1. So α ≥ log(3/2) = 0.58496….

**The words that are counted.** Let 0 < ε, λ and let d ≥ 1 with m = ⌊λd⌋ ≥ 1. Draw x from ν, and let (c; s₁, …, s_m) = T_m. This is a random letter with a random column of m letters below it. We call s_i *forced* for a word V that fixes the column if no string that begins with s₁, …, s_{i−1}, s̄_i and has m letters is fixed by V. Let 𝒱_d be the set of all words V such that

- (i) V begins with c, and the closed word Vc is born at height d;
- (ii) V fixes (s₁, …, s_m);
- (iii) 2^{(α−ε)d} ≤ |V| ≤ 2^{(α+ε)d};
- (iv) at most εd of the letters s₁, …, s_m are forced for V.

> **Theorem 1.** Let λ, ε > 0, and let p = limsup_{d→∞} ν(|𝒱_d| < 2^{(log 3 + α − ε)d}). Then
>
> 𝔟 ≥ min{ ε·log(3/2)/λ, p/(600(1 + λ)) }.
>
> In particular, if 𝔟 = 0, then for all λ, ε > 0 the probability that at least 2^{(log 3 + α − ε)d} words V have the properties (i)–(iv) tends to 1 as d → ∞.

**How many is this?** Tiles of height d have 2·3^d sites in all. So at most 2·3^d·2^{(α+ε)d} words satisfy (i) and (iii). If 𝔟 = 0, then up to a factor 2^{o(d)} a typical column is fixed, to the depth λd, by as many words as there are at all. For a word whose lengths L_i had independent fair parities the chance to fix a given column to the depth m would be 2^{−m}. We do not know how to exclude the large number. To exclude it would prove 𝔟 > 0. The other direction is not claimed: there may be as many words also if 𝔟 > 0.

**What the theorem does not give.**

- *No starting height.* We have no bound for the d from which on the statement holds. So no finite table can test it.
- *No infinite column.* The words fix ⌊λd⌋ letters, and they may change with d. We do not get one word that fixes an infinite column, nor a word that fixes a positive share of columns; see [FC] for these questions. For each d the exceptional columns may be others; we do not claim that almost every infinite column has these words for all large d.
- *No decision.* 𝔟 > 0 remains open. A proof that |𝒱_d| is smaller on a share p > 0 of the columns for infinitely many d would prove 𝔟 > 0, and with it the existence of a balanced ergodic law. We have no such bound. As p ≤ 1, the theorem never gives more than 𝔟 ≥ 1/600, and if 𝔟 ≥ 1/600, it says nothing about the number of words.
- *Nothing about K.* The Kolakoski sequence need not be typical for ν.
- *Other alphabets* are not treated.

**Idea.** Look at the tile of height H = m + d around the site and at the copies of the m-cell of the site in it. If 𝔟 = 0, these copies are spread so evenly that the last 12 of the d steps up from the m-cell to the big tile keep almost all their uncertainty, 12α bits. But two copies whose distance is a word born before height d are close to each other, in the sense that they lie in a short interval of the row 12 levels below the top. If almost all pairs were of this kind, the uncertainty would be at most 12·log(3/2) − 1/50 bits. This last number is the computation (1).

## 2. The digits and the copies

Let D_i = (a, j), where a = (Δ^{i+1}x)₀ and j is the number of sites of the run of site 0 in Δⁱx to the left of site 0. We call D_i the *digit* number i. It takes the values (1,0), (2,0), (2,1).

**Lemma 1.** (a) T_{i+1} is a function of T_i and D_i. The digits D_m, D_{m+1}, … are independent, uniform on the three values, and independent of T_m.
(b) Let H = m + d. The digits D_{H−1}, …, D_{H−k} and the root and the first k − 1 letters of T_H, together with the place of the (H−k)-cell of site 0 in the H-cell, determine each other, 1 ≤ k ≤ d.

*Proof.* (a) Given T_i and D_i, go back over the j siblings to the start of the run; crossing them backwards gives the first letters of the (i+1)-cell. So (T_i, j_i, D_i) determines (T_{i+1}, j_{i+1}), and conversely. Both range over 2·3^{i+1} values and the second is uniform. So D_i is uniform and independent of (T_i, j_i), hence of T_m, D_m, …, D_{i−1} for i ≥ m, which are functions of (T_i, j_i).
(b) D_{H−1} gives the root and the place of the child. If the root, the first k − 1 letters and the place in the row H − k are known, D_{H−k−1} gives the letter at this place; as the number of runs before it is known, this gives the first letter of the row H − k, and with the offset the place in the row H − k − 1. The converse is clear. ∎

Fix m ≥ 0, d ≥ 0 and H = m + d. Let K_{m,d} be the number of m-cells of type T_m in the H-cell of site 0, and B(m,d) = 𝔼 log K_{m,d}. Given T_m and T_H, the digits D_m, …, D_{H−1} are uniform over these K_{m,d} copies, since all of them have the same length. Put

X(m,d) = H(D_{H−1} | T_m, T_H), Y(m,d) = H(D_m | T_m, T_H) for d ≥ 1.

By [SR, Theorem 1(a), Proposition 6] there are numbers A_m and ε_m = A_{m+1} − A_m such that H(T_m | T_H) ≤ A_m for all H ≥ m, A_m/m → 𝔟, and ε_m = H(x₀ | Ξ, T_m(Δx), j_m(Δx)) → 𝔟, where Ξ is the ergodic component of x.

**Lemma 2.** (a) X(m,d) = B(m,d) − B(m,d−1), and Y(m,d) = B(m,d) − B(m+1,d−1) does not decrease in d.
(b) 0 ≤ B(m,d) − B(m+1,d) ≤ ε_m.
(c) X(m,d) ≥ B(m,d)/d − ε_m. If m/d → λ > 0, then liminf X(m,d) ≥ α − (1 + λ)𝔟.

*Proof.* (a) T_H and D_{H−1} determine T_{H−1}, and T_{H−1} and D_{H−1} determine T_H. Given T_m and T_{H−1}, the lower digits are uniform over K_{m,d−1} copies, and D_{H−1} is independent of all this. So after D_{H−1} is revealed the entropy B(m,d−1) is left. T_m and D_m determine T_{m+1}, and each (m+1)-cell of this type contains one m-cell at the place given by D_m. So after D_m is revealed B(m+1,d−1) is left. Given T_m, the variables D_m, T_H, T_{H+1} form a Markov chain in this order, since T_{H+1} is a function of T_H and the independent digit D_H. So H(D_m | T_m, T_{H+1}) ≥ H(D_m | T_m, T_H).

(b) Put y = Δx. The (H+1)-cell of x lies below the H-cell of y. Among the K_{m,d}(y) copies of T_m(y) in it, those that give a copy of T_{m+1}(x) are the ones whose run has the same first letter. So, given T_{H+1}(x), T_m(y) and j_m(y), the conditional probability of the observed letter x₀ is K_{m+1,d}(x)/K_{m,d}(y): the site is uniform in the (H+1)-cell, and the length of its run is given by the place j_m(y). Hence

𝔼 log K_{m,d}(Δx) − B(m+1,d) = H(x₀ | T_{H+1}(x), T_m(y), j_m(y)).

Under ν, Δx has the density y₀/(3/2) with respect to ν. As K_{m,d} does not change under C, ν is invariant under C, and y₀ + (3 − y₀) = 3, the first term is B(m,d). Given T_{H+1}(x), the site is uniform in its cell also conditionally on Ξ. So x₀, T_m(y), j_m(y) are independent of Ξ given T_{H+1}(x), and the right side does not change if Ξ is added to the conditions. Now drop T_{H+1}(x).

(c) By (a) and (b), for i ≤ d, X(m,i) ≤ Y(m,i) ≤ Y(m,d) = X(m,d) + B(m,d−1) − B(m+1,d−1) ≤ X(m,d) + ε_m; the first step is (b) once more. Add over i = 1, …, d; the sum of X(m,i) is B(m,d) because B(m,0) = 0. The type T_m has the share K_{m,d}L_m/L_H of the sites of the H-cell. So H(T_m | T_H) = 𝔼 log L_H − 𝔼 log L_m − B(m,d) ≤ A_m. Hence B(m,d)/d ≥ (𝔼 log L_{m+d} − 𝔼 log L_m − A_m)/d → α − λ𝔟, and ε_m → 𝔟. ∎

*Remark (one height).* The difference H(D_{H−1} | T_H) − X(m,d) is the information that the type T_m gives on the child of the H-cell in which the site lies. By Lemma 5(a) below its first term tends to α. So for H = ⌈Rm⌉, R > 1, this information has limsup at most R𝔟/(R − 1) as m → ∞. A positive lower bound at infinitely many heights would prove 𝔟 > 0.

## 3. Words that are born early lie in few blocks

For a word w let w′ be the word of the lengths of its interior runs, that is, of all runs except the first and the last. Put w₀ = w and w_{i+1} = w_i′ as long as w_i has at least three runs. Let w_p be the last of these words. It has one or two runs and at most 4 letters.

**Lemma 3.** Let w occur at some place in a tile t of height n. For i ≤ n let A_i be the interval of those letters of the row i levels above t below which this place has a letter.
(a) For i ≤ min(p, n) the word w_i occurs inside A_i, with at most 4 letters of A_i on each side. Moreover p ≤ n, and for p < i ≤ n A_i has at most 8 letters.
(b) Let n = d > 12, h = d − 12, and let U be the row h levels above t; it is a tile of height 12. If w also occurs in a tile of height d − 1, then |A_h| ≤ M(U) := min(|U|, k(U) + 8), where k(U) is the greatest length of a common factor of U and any tile of height 11.

*Proof.* (a) For i = 0 this is clear. Let it hold for i, and let i + 1 ≤ n. The interior runs of w_i are complete runs of the row i. So the letters above them form the word w_{i+1}, if i < p. Consider the letters of A_{i+1} strictly to the left of the parent of the first run of w_i. If there were four or more, the four nearest ones would have at least one letter of A_i below the first of them and complete runs below the other three. The row i + 1 is a single letter or has runs of length at most 2, so three consecutive letters of it have a sum ≥ 4. This would give at least 5 letters of A_i to the left of w_i, a contradiction. So there are at most 3 such letters, and at most 3 on the right. If i < p, then together with the parents of the first and the last run there are at most 4 letters of A_{i+1} on each side of w_{i+1}. If i = p, then A_{p+1} has at most 3 + 2 + 3 letters. After that |A_i| cannot increase. Finally p ≤ n: otherwise w_n would have at least three runs and occur in the one letter of the row n.

(b) If p < h, then |A_h| ≤ 8, and |A_h| ≤ |U| always. If p ≥ h, then w_h occurs in U. By the first step of (a), applied to the tile of height d − 1, it also occurs in the row h levels above that tile, which is a tile of height 11. So |w_h| ≤ k(U), and |A_h| ≤ |w_h| + 8. ∎

**Lemma 4.** There is a constant N such that for every d every word born at height d occurs at most N times, counted with all places, in all tiles of height d together.

*Proof.* Let w occur in a tile t of height d. By Lemma 3(a) p ≤ d, and A_p has at most 12 letters. Let J be the greatest height at which a word of at most 12 letters is born (among the words that occur in tiles). Put the word on A_p into a tile of height at most J. Crossing the letters before it permutes the strings of p letters. So we can choose p further first letters such that the rows below begin at this word as they do in t. The result is a tile of height at most J + p that contains w. So d ≤ J + p. The row p levels above t is a tile of height d − p ≤ J, and there are at most 3^{J+1} pairs of such a tile and a place in it (p, and so the height d − p, is the same for all places of w). The tile and the place of w_p determine t and the place of w: if the row i + 1 and the place of w_{i+1} are known, w_i shows the letter of its first interior run, so the row i and the place of this run are determined, and w_i begins earlier by the length of its first run. ∎

(A computation by the second assistant gives N = 14. We do not use it.)

**The number W.** For a tile U of height 12 put F(U) = log|U| − 2(|U| − M(U))/|U|, and

W = Σ_U |U|·F(U)/(2·3¹²), the sum over all 2¹³ types.

> W < 12·log(3/2) − 1/50.  (1)

This is checked by `check.sh` in integers: with upper bounds for log|U| and a lower bound for log(3/2),

W ≤ 7615211976/1088391168 < 12·(9584/16384) − 1/50.

(W = 6.99621…, and the right side of (1) is 6.99955….)

**Lemma 5.** Let H = m + d with d > 12. Let S be an event that depends on T_m only, ν(S) > 0, and let H_S be the entropy under ν(· | S).
(a) G_l := H(D_{l−1} | T_l) decreases to α as l → ∞, and H_S(D_{H−1}, …, D_{H−12} | T_m, T_H) ≤ Σ_{j=0}^{11} G_{d−j}.
(b) Let U be the row 12 levels below the root of the H-cell, I the place, counted from 0, of the letter of U above site 0, and R = I mod M(U). Then H_S(R | T_m, T_H) ≤ W.

*Proof.* (a) Given T_l the site is uniform in the l-cell, so G_l = 𝔼 log L_l − 𝔼 log L_{l−1}. The last first letter of T_l does not change the lengths of the children. So G_l is the entropy of the last digit given the root and the first l − 1 letters of T_l. By Lemma 1(b) these data are one function f_l of the last l digits, the same for all heights. In particular G_{l+1} ≤ G_l, since for l + 1 one more letter is given. As the mean of G₁, …, G_n tends to α, so does G_l. For the second claim use the chain rule from the top. Given D_{H−1}, …, D_{H−j}, the type T_{H−j} is known. So the term number j is at most the entropy of D_{H−j−1} given the root and the first d − j − 1 letters of T_{H−j}. All this is a function of D_m, …, D_{H−1}, and these digits are independent of S. So this entropy is the same as without S, and it is G_{d−j}.

(b) By Lemma 1(b) the last 12 digits and the pair ({U, CU}, I) determine each other, as the last first letter of U decides between U and CU. The set of all tiles of height 11 is invariant under C. So M(CU) = M(U), and R is a function of the last 12 digits, which are independent of S. There are 3¹² values of these digits. So {U, CU} has the probability |U|/3¹², and given it I is uniform on |U| places. Let the residues modulo M(U) have n₁, n₂, … ≥ 1 places; there are M(U) of them. As n·log n ≥ 2(n − 1) for all integers n ≥ 1, H(R | {U, CU} = {U₀, CU₀}) = log|U₀| − Σ n_r log n_r/|U₀| ≤ F(U₀). The mean of this is W. ∎

## 4. Proof of Theorem 1

If λ𝔟 ≥ ε·log(3/2) or p = 0, there is nothing to prove. Let λ𝔟 < ε·log(3/2) and p > 0. Then also λ𝔟 < ε. Let S = S_d be the event |𝒱_d| < 2^{(log 3 + α − ε)d}. It depends on T_m only. Take a sequence of d with ν(S_d) → p. All limits are taken along it; *with high probability* means: outside an event whose probability tends to 0. As ν(S_d) → p > 0, the conditional probability of such an event given S_d tends to 0 as well. Fix t > 0 with t < α, 3t < ε·log(3/2) − λ𝔟 and 3t < ε − λ𝔟.

The m-cells in the H-cell of site 0 are the letters of the tile of height d formed by the row m levels above x. Call this tile t_d, and *mark* the letter of site 0 in it.

**Step 1: many copies.** With high probability K = K_{m,d} ≥ 2^{(α−λ𝔟−t)d}. Let f_m(v; ξ) be the frequency of the type v among the m-cells under the ergodic law ξ [SR, (5.1)], and ϱ = K L_m/L_H the share of the type T_m in the H-cell. Given T_H and Ξ the site is uniform in the H-cell. So the conditional mean of f_m(T_m; Ξ)/ϱ is the sum of f_m(v; Ξ) over the types v in the H-cell, and it is at most 1. By Markov's inequality −log ϱ ≤ −log f_m(T_m; Ξ) + td/4 with high probability. And −(1/m) log f_m(T_m; Ξ) → 𝔟 almost surely [SR, Corollary R(a)]. Use this and the growth of L_H and L_m in K = ϱL_H/L_m.

**Step 2: new partners.** Two copies of T_m in the H-cell are two letters c of t_d. Let V be the word of t_d from the first one up to but not including the second. As both have the column (s₁, …, s_m), V fixes this column. We call the two copies a *new pair* if Vc is born at height d. Otherwise it is born earlier. A new pair lies in different children of t_d, since the children are tiles of height d − 1. We claim: under ν(· | S), the number of copies that form a new pair with the marked one, divided by K, tends to 0 in probability.

*Length.* The tile t_d and the marked letter have the probability c/(3·3^d) by Lemma 1(a), as T_m has the root c with probability c/3. For a d-cell with its site under ν this probability is 1/(2·3^d). The ratio is at most 4/3. So by the growth of L_d, 2^{(α−t/2)d} ≤ |t_d| ≤ 2^{(α+t)d} with high probability. Given t_d, each letter is marked with a probability proportional to its value, hence at most 2/|t_d|. So the marked letter has a distance less than 2^{(α−t)d} from the cut between the two children with probability at most 4·2^{(α−t)d}/|t_d| + o(1) → 0. For a new partner the word V crosses this cut. So with high probability V satisfies (iii) for all new partners.

*Forced letters.* Given t_d and the mark, T_m has its law given the root c. Under it s_i has, given s₁, …, s_{i−1}, a conditional probability in [1/3, 2/3]: for i < m the two values have weights proportional to the letter sums of W_i (for V = c). The two sums add up to 3|W_i|, each is at least |W_i|, and |W_i| does not depend on s_i. For i = m both values have the probability 1/2. Fix another letter c of t_d, and let V be the word between it and the mark. For the strings (s₁, …, s_m) fixed by V compare their probability with the product in which the factors of forced letters are replaced by 1. The sum of these products is at most 1, by induction from the last letter. So the probability that V fixes the column and more than εd letters are forced is at most (2/3)^{εd}. The mean number of such partners is at most 2^{(α+t)d}(2/3)^{εd} on the event |t_d| ≤ 2^{(α+t)d}. As 3t < ε log(3/2) − λ𝔟, it is o(2^{(α−λ𝔟−t)d}). By Markov's inequality and Step 1 their number is o(K) in probability.

*The rest.* All other new partners have V ∈ 𝒱_d. Given T_m, each string of digits D_m, …, D_{H−1} has the probability 3^{−d}. It corresponds to one pair of a tile of height d and a marked letter c in it. By Lemma 4 the words Vc with V ∈ 𝒱_d have at most N|𝒱_d| places in these tiles, and the mark is at one of the two ends. So on S the conditional mean of the number of these partners given T_m is at most 2N|𝒱_d|·3^{−d} ≤ 2N·2^{(α−ε)d}. As 3t < ε − λ𝔟, this is again o(2^{(α−λ𝔟−t)d}), and the number is o(K) in probability under ν(· | S).

**Step 3: the last 12 digits are almost known from R.** Given T_m and T_H, the marked copy is uniform among the K copies. For a second, independent uniform copy, Step 2 shows: under ν(· | S) the probability that the two form a new pair, given T_m and T_H, tends to 0 in mean. Let p_i be the conditional probability of I = i given T_m and T_H. If two copies lie below the letters i and j of U with |i − j| + 1 > M(U), then the word Vc between them has letters below |i − j| + 1 letters of U, and by Lemma 3(b) it is not contained in a tile of height d − 1; so they form a new pair. Hence

Q := Σ_{|i−j|+1 > M(U)} p_i p_j → 0 in mean under ν(· | S).

Let 0 < a ≤ 2^{−13}. If Q < a², then all i with p_i ≥ a lie in one interval of M(U) places, and on this interval R determines I. The other i have together the probability at most η = 2¹²a ≤ 1/2, since |U| ≤ 2¹². So in this case the entropy of I given R, T_m, T_H is at most h₂(η) + 12η. In the other case, whose probability tends to 0, it is at most 12. Let first d → ∞ and then a → 0. So H_S(I | R, T_m, T_H) → 0. Given T_H, I and the last 12 digits determine each other. With Lemma 5(b)

limsup H_S(D_{H−1}, …, D_{H−12} | T_m, T_H) ≤ W.

**Step 4: the balance.** Put Z = H(D_{H−1}, …, D_{H−12} | T_m, T_H). By Lemma 2(a), Z = B(m,d) − B(m,d−12) = Σ_{j=0}^{11} X(m,d−j). As m/(d − j) → λ, Lemma 2(c) gives liminf Z ≥ 12(α − (1 + λ)𝔟). On the other hand S depends on T_m only. So Z is the mean of the entropies under ν(· | S) and under ν(· | not S), with the weights ν(S) and 1 − ν(S). For the first use Step 3, for the second Lemma 5(a) (if ν(S) = 1, there is no second term). By (1) and α ≥ log(3/2)

limsup Z ≤ p·W + (1 − p)·12α ≤ 12α − p/50.

Together 12(1 + λ)𝔟 ≥ p/50, that is, 𝔟 ≥ p/(600(1 + λ)). ∎

## 5. Relation to earlier work

**Our notes.** [SR] shows that if 𝔟 = 0 then copies of typical types return after subexponential times, and bounds 𝔟 from below by the entropy in finite tiles. Lemma 2 rests on two results from there. In [SR] the information of a type on the child is bounded in the mean over heights; the remark after Lemma 2 is a form for one height. New here are the count of different words, the exact height at which they are born, and the bound for 𝔟 by a shortage of them. [FC] treats the columns fixed by one word, for independent fair letters. It has no statement for the law used here. If ν is not ergodic, then 𝔟 ≤ 81/202 [FL]; this is not used.

**Unused strength.** With W = 6.99621… in place of (1), 600 could be replaced by 515. For n levels in place of 12 the number that corresponds to W is larger than n·log(3/2) for n = 5, …, 10, and smaller for n = 11, 12, 13 (floating-point values from `code/width.cpp`; only n = 12 is used).

**Literature.** A word that fixes a column is a closed walk in the graph on the strings of m letters studied by Shen [S] and, as an accelerated Schreier graph, by Mitchell, Walton and Whittaker [MWW]. Both prove that this graph is strongly connected; neither counts closed walks. We know of no earlier count of words by the height at which they first appear, and we did not find Theorem 1. The search was short (web and arXiv, December 2026), and thin for the entropy method. Of [S] only Section 2 was read, of [MWW] Sections 4 and 5 in part. Work on words that act trivially in small finite quotients or on many levels of a tree was seen mostly as abstracts or search extracts. [De] was not opened.

## 6. Checks

`./check.sh` (about 10 seconds with the compilation; Python 3, standard library, and a C++17 compiler) compares the output of three programs with `expected/`.

- `code/certificate.py` proves (1) in integers. It sorts the suffixes of all tiles of height 11 and finds k(U) for every tile U of height 12.
- `code/width.cpp`, written independently, computes k(U) with a suffix automaton. It gives the same numerator 7615211976, with logarithms from the floating-point library rounded up, so it is a comparison and not a second proof. It also tests Lemma 3(b) itself, with 8, 9 and 12 levels in place of 12 and tiles of height 12 to 14: no violation.
- `code/identities.py` tests Lemma 2(a) and the monotonicity of G_l for all heights up to 9, and counts the places in Lemma 4 up to height 8, for words that begin and end with the same letter (at most 9). No proof uses it.

## References

- [De] F. M. Dekking, *What is the long range order in the Kolakoski sequence?*, in: The Mathematics of Long-Range Aperiodic Order, Kluwer, 1997, 115–125. (Quoted from [SR].)
- [DL] J. Paglino, *The size of windows under Dekking's law on smooth words*, in this repository, `results/measures/dekking-law`.
- [FC] J. Paglino, *Which columns does a word fix? Almost every word fixes none, and what one word with a positive share would imply*, in this repository, `results/structure/fixed-columns`.
- [FL] J. Paglino, *If Dekking's law is not ergodic, its balanced components have mass at most 27/67*, in this repository, `results/structure/free-levels`, version 1.2. (The title keeps an older bound.)
- [MWW] A. C. Mitchell, J. J. Walton, M. F. Whittaker, *Self-similarity and chain mixing of the full Kolakoski shift*, arXiv:2611.06878v2 (preprint).
- [S] B. Shen, *A uniformness conjecture of the Kolakoski sequence, graph connectivity, and correlations*, arXiv:1703.00180v3 (preprint).
- [SR] J. Paglino, *Without balanced ergodic laws, short words keep returning*, in this repository, `results/structure/short-returns`, version 1.2.
