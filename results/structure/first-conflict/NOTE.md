# Repeats before the first parity conflict: a test for density 1/2 in the Kolakoski sequence, under a condition on averages

**Author:** Johnny Paglino

*Version 1 (24 December 2026).*

**Abstract.** Let K = 1221121221… be the Kolakoski sequence, which starts with 1 and equals its own run-length sequence. Whether the letter 2 has a density in K is open. In an earlier note we showed that it has one if certain averages Δ_h on the expansion tree of K are summable. **That condition is open.** It can be stated without the tree: Σ_kW(k) < ∞, where W(k) is the supremum over N ≥ 2^k of the mean absolute difference between the bias of the 2^k letters of K that begin at a uniform random one of the first N places and the bias of the first N letters; here the bias of a word is (#2−#1)/length. We assume this condition and ask when the density is 1/2. Call it a conflict of length n if one word of n letters starts in K at two places of different parity. If K is not morphic, there is a conflict of every length. Let b(n) be the number of words of n letters that are seen with both possible next letters before the first conflict of length n. We prove: if the condition holds, K is not morphic, and b(n) does not tend to infinity, then 2 has density 1/2. For example, under the same condition it is enough that for infinitely many n the first repeated word of n letters starts at places of different parity. The reason is that, if the density is not 1/2, then, still under the condition, the first N letters contain only o(N) different words of n letters when N/n is large. We also show that in this case some column (the parity history of a place) has positive upper density, and some piece other than the first one, K₂ at its place, has a descendant of its own type. All hypotheses are open for K, and a biased morphic K is not excluded.

**Status.** All proofs are by hand, from the imports named. **The condition Σ_hΔ_h < ∞, "K is not morphic", "b(n) does not tend to infinity", and the second hypotheses in Corollaries 2, 3 and 5 are open for K.**
- *Sources.* Theorem 1 was found by an AI reader of an unpublished write-up, made with another AI tool, that bounds the number of words in prefixes. The short proof printed here, with Lemmas 6 and 7, is by a second AI reader, who had seen a few lines of the first proof. Theorem 4(a) is from an AI write-up, corrected by a reader. Theorem 4(b) is from another AI write-up, checked by one reader. The writer of this note rebuilt all proofs and supplied the inequality (5.1). Proposition 8 is from a write-up made with another AI tool. One second AI reader rebuilt it by hand, gave the constants and the text of Section 6, and replaced the proof of its last statement by a direct one.
- *Numbers.* The table in Section 7 is from one program, which was not rerun; its values at the eight lengths that are also in [EF, §8] agree with those there. No proof uses it.
- *Reading of this text.* An independent blind AI referee read the whole text, without Section 6, by hand and rebuilt every proof in it, with most care the choice of the depths and the law in Lemma 6, the two complementary expansions in Lemma 7, the use of [EF, Theorem 9], the count in Theorem 4(b), and Corollary 5(ii), (iii). No false step was found. The statements quoted from our notes were compared with their sources; [DC] was not opened. The referee ran no program and recomputed no value of b(n). The repairs concern the abstract, the credit to [MS], [EF] and [FE], one reason after Corollary 5, one reference and the notation. Section 6 was added after this reading, with the sentences on it in the abstract and in Section 1. The same referee then read these by hand, rebuilt both bounds of Proposition 8 with their constants and the statement on one mean in each limit, found no false step, compared the credit with [OM, §5], and checked that the earlier repairs were entered. The repairs from this second reading (the word "absolute" in the abstract, the credit to [OM], two small clarifications and this status) were not read again.

**Disclosure.** These results were discovered with AI research tools, directed by the author. For the checking of the proofs see the status.

---

## 1. Setting

*Cuts and columns.* P(x) = K₁+…+K_x, the *cut* x is the place after x letters, and K(x, y] = K_{x+1}…K_y. The *column* of a cut x is c(x) = (K_{P^i(x)+1})_{i≥1}. Since K_{P(x)+1} = 1 + (x mod 2), it is the list of the parities of x, P(x), P²(x), …. K is morphic if and only if only finitely many columns occur [PL, §3], [RM, Lemma 11].

*The tree* [MS, §1.1]. A *piece* is an occurrence of 2, 11, 12 or 21 in K. The root is K₂ = 2, and the children of a piece are the one or two pieces of its expansion inside K. The pieces at depth j fill K(1, N_j], N_j = P^j(2). This is *row j*, with A_j = N_j−1 letters, its *sites*. So A₀ = 1 and A_{j+1} ≤ 2A_j. The *type* of a vertex is its word and the column of its left cut. The type fixes all images of the vertex. It also fixes the column of every cut inside an image from the place of the cut there, since K_{x+1} and c(x) determine c(x+1) [RM, (6.1)]. The *bias* of a word is (#2−#1)/length. F_h(V) is the bias of the h-th image of V, and M_h is F_h of the root.

*The law Q_S:* a uniform site of row S; V_j is its ancestor at depth j ≤ S. Put

  Δ_h = sup_{j≥0} E_{Q_{j+h}}|F_h(V_j) − M_{j+h}|.

The letter is drawn from the row on which the bias is read. **The hypothesis of this note is Σ_hΔ_h < ∞. It is open for K.** Section 6 states it without the tree. Under it 2 has a density (1+m)/2 in K, and if m ≠ 0, then [MS, Theorem 6]

  (F) for every ε > 0 there is a finite set T of types with Q_S(V_j has a type in T) ≥ 1−ε for all S ≥ j ≥ 0.

The proofs of the results in Section 2 use only the density, (F), and the finite sets of columns that [MS] derives from (F). So the results also hold under the condition (C) of [MS], by Theorems 2 and 3(a) there; (C) is open too.

*Words.* p(n, N) is the number of different words K(x, x+n], 0 ≤ x < N. They may end after the first N letters. col(N) is the number of different columns of the cuts 0, …, N−1 (called Q(N) in [FE, §8.1]).

*Conflicts* [EF, §7.1]. A *conflict of length n* is a word of n letters that starts in K at two cuts of different parity. There is one of every length if and only if K is not morphic [PL, Theorem A]. If there is one, L(n) is the least N such that K₁…K_N contains both occurrences for some conflict of length n, and b(n) is the number of words u of n letters such that u1 and u2 both occur in the first L(n)−1 letters. The *first repeat* R(n) is the least N such that K₁…K_N contains one word of n letters at two different cuts. So R(n) ≤ L(n).

## 2. Results

> **Theorem 1.** Suppose that Σ_hΔ_h < ∞ and that K is not morphic. If b(n) does not tend to infinity, then 2 has density 1/2 in K.

If R(n) = L(n), no word of n letters occurs twice in the first L(n)−1 letters, so b(n) = 0. This gives the simplest case.

> **Corollary 2.** Suppose Σ_hΔ_h < ∞. If for infinitely many n the first repeated word of n letters starts at two cuts of different parity, that is, R(n) = L(n) < ∞, then 2 has density 1/2 in K.

Here "K is not morphic" is contained in the hypothesis, since a conflict of length n contains one of each smaller length.

> **Corollary 3.** Suppose Σ_hΔ_h < ∞.
> - (a) If there are c > 0 and pairs (n, N) with N/n arbitrarily large and p(n, N) ≥ cN, then 2 has density 1/2. In particular this holds if R(n)/n is unbounded.
> - (b) If the density is not 1/2, there is C such that for every n ≥ 1 two cuts 1 ≤ x < y ≤ Cn begin equal words of n letters *and have equal columns*. Moreover col(N) = o(N).

So in a biased K under this condition words repeat early, with their whole parity history, and conflicts, if K is not morphic, come late: L(n)/n → ∞ (Lemma 7).

> **Theorem 4.** Suppose Σ_hΔ_h < ∞, and that the density of 2 is not 1/2.
> - (a) There are a column y and a number s ≥ 1 with #{1 ≤ x ≤ N : c(x) = y} ≥ N/(2s) for infinitely many N.
> - (b) Let s be the size of a set T as in (F) for ε = 1/4. Some vertex u of the tree, not the piece K₂ at its place at cut 1, has a proper descendant v of the same type, less than (4/3)(s+4) levels below it.

> **Corollary 5.** Suppose Σ_hΔ_h < ∞. Then 2 has density 1/2 in K if one of the following holds.
> - (i) For every column y the set of the cuts with column y has upper density 0.
> - (ii) No piece except K₂ at cut 1 has a proper descendant of its own type.
> - (iii) No two cuts of K have equal columns.
> - (iv) For some sequence N → ∞, the column of a uniform cut x ≤ N has a limit law with a part without atoms.

(iii) implies (i) and (ii). It is Conjecture 1 of Della Corte [DC], in the form of [FE, §8.4]. Each of (i)–(iv) implies that K is not morphic. A morphic K has finitely many columns, so one of them has positive upper density, all limit laws are finite sums of atoms, and there are finitely many types; so every infinite path that leaves the first piece meets some type twice.

**Comparison.** The count behind Theorem 1 is [EF, Theorem 9]. [EF, Theorem 10(i)] has the conclusion of Theorem 1 with b(n) = O(log n) in place of bounded, but under a condition on the largest gaps in the tree, and for lengths with bounded ratios of their logarithms. Here averages are enough and the lengths may be sparse. Neither statement contains the other. In [MS, Theorem 8] an early conflict must come at a rate that matches the decay of the averages; here no rate is needed. [FE, Theorem 3] also links Conjecture 1 with density 1/2: if no two cuts have equal columns, the number of 2s cannot follow βx with an error O(x^θ), θ ≤ 0.369, unless β = 1/2. The hypothesis there is a rate for the letter counts, here it is Σ_hΔ_h < ∞. As far as we know, neither hypothesis implies the other.

## 3. Few words in prefixes

> **Lemma 6.** Assume (F). For every ε > 0 there is C_ε such that for all n ≥ 1 and N ≥ C_εn the cuts 0, …, N−1 carry at most εN different pairs (word of n letters after the cut, column of the cut). In particular p(n, N) ≤ εN and col(N) ≤ εN.

*Proof.* Let 0 < ε < 1, T as in (F), and J such that each type of T that occurs in the tree occurs at a depth ≤ J. Let S be least with A_S ≥ N+n. As A_S ≤ 2A_{S−1}, A_S < 2(N+n) ≤ 4N for N ≥ n. Every word K(x, x+n], 1 ≤ x < N, lies in row S. If N ≥ n/ε, then nA₀ = n ≤ εA_S. Let j be the largest depth with nA_j ≤ εA_S; then j < S. Put k = S−j ≥ 1, and cut row S into the k-th images of the vertices at depth j.
- *Images with a type not in T* contain at most εA_S sites, by (F) under **Q_S**. All sites are counted, so no other law is used.
- *Words that leave the image in which they start:* fewer than n for each image, so at most nA_j ≤ εA_S.
- *All other words:* the type and the place in the image fix the word and the column. A type of T occurs at a depth ≤ J, so its k-th image has at most A_{J+k} letters. This gives at most |T|·A_{J+k} pairs.

By the choice of j, 2^{j+1} ≥ A_{j+1} > εA_S/n ≥ εN/n. So j is as large as we like if N/n is large. By (5.1) below, A_{J+k} ≤ (3/4)^{j−J}A_S for j ≥ J. So for N/n ≥ C, with C large and depending on ε only, |T|·A_{J+k} ≤ εA_S and 1 ≤ εN. With the cut 0 there are at most 1+3εA_S ≤ 13εN pairs. As ε was arbitrary, this proves the lemma, with ε/13 in place of ε. ∎

## 4. Conflicts are not at linear distance

> **Lemma 7.** Suppose that K is not morphic and that 2 has a density in K, not equal to 1/2. Then L(n)/n → ∞.

*Proof.* Let the density be (1+m)/2, and suppose L(n) ≤ Cn for infinitely many n. For such an n let the word of the conflict start at the cuts x and y, with x+n, y+n ≤ L(n). The parities of x and y differ. So the expansions of the two occurrences, after the cuts P(x) and P(y), have the same run lengths and opposite first letters. They are complementary words of one length ℓ ≥ n, in the first P(L(n)) ≤ 2Cn letters. By the density, #2−#1 = mt+o(t) in the first t letters. So #2−#1 = mℓ+o(n) in each of the two words. The two numbers are opposite, and ℓ ≥ n. So m = 0, a contradiction. ∎

*Proof of Theorem 1.* The density (1+m)/2 exists. Suppose m ≠ 0, and b(n) ≤ b₀ for infinitely many n. Put N = L(n)−1. By Lemma 7, N/(n+1) → ∞ along these n; so N ≥ 2n+2 for large n. K₁…K_N has no conflict of length n. So [EF, Theorem 9] applies, for n ≥ 3. With Lemma 6 for the length n+1 it gives

  N/2 ≤ N−n < 2^{b₀+1}·p(n+1, N) ≤ 2^{b₀+1}·εN

for every ε > 0 and all large n of the sequence. For ε = 2^{−b₀−2} this is false. ([EF] counts only the words inside K₁…K_N, so its number is at most ours.) ∎

*Proof of Corollary 3.* (a) If m ≠ 0, Lemma 6 contradicts the hypothesis. If R(n) > N+n, the words at the cuts 0, …, N−1 are all different, so p(n, N) = N. (b) Take ε = 1/3 in Lemma 6, with C_ε ≥ 3, and N = ⌈C_εn⌉. The N−1 ≥ 2N/3 cuts 1, …, N−1 carry at most N/3 pairs. So two of them carry the same pair. The last claim is Lemma 6 for n = 1. ∎

## 5. Columns and types

*Growth.* For all h ≥ 0,

  A_{h+1} ≥ (4/3)·A_h.              (5.1)

For h = 0 this is 2 ≥ 4/3. For h ≥ 1 row h has A = A_h ≥ 2 letters and starts with K₂K₃ = 22. As K has no factor 111, the other A−2 letters have a sum of at least (A−2) + (A−4)/3. So A_{h+1}, which is the letter sum of row h, is at least 4 + (A−2) + (A−4)/3 = (4A+2)/3.

*Proof of Theorem 4.* *(a).* By the paragraph "Columns" after [MS, Theorem 6] there is a finite set S of columns such that for all large N at most N/2 of the cuts 1 ≤ x ≤ N have c(x) ∉ S. Let s = |S|. For each large N one of the s columns has at least N/(2s) of these cuts. So one of them does for infinitely many N. (Under (C) use [MS, Theorem 2].)

*(b).* Let r be the least integer with r+1 ≥ (4/3)(s+4). Under **Q_r** the expected number of depths j ≤ r at which V_j has a type in T is at least (3/4)(r+1) ≥ s+4, by (F). The root is its own left child. V_j is K₂ at its place at cut 1 with probability A_{r−j}/A_r ≤ (3/4)^j, by (5.1). The expected number of these j is less than 4. So on some path more than s of the other vertices have a type in T. Two of them, u above v, have the same type, and v is at most r < (4/3)(s+4) levels below u. ∎

*Proof of Corollary 5.* If the density is not 1/2, (i) contradicts Theorem 4(a) and (ii) contradicts Theorem 4(b). (iii) implies (i). It also implies (ii): let u and v be as in Theorem 4(b), v lying k ≥ 1 levels lower, and let x_u, x_v be their left cuts. In every row only the first piece starts at cut 1, and this is K₂ at its place. So x_u ≥ 2, and x_v ≥ P^k(x_u) > x_u. So two different cuts have equal columns. (iv) Let c > 0 be the mass of the part without atoms, and ε < c. By the source used in (a), a finite set of columns misses at most εN of the cuts x ≤ N, for all large N. A finite set is closed. So along the N that give the limit law, its share is at most 1−c+o(1), a contradiction. ∎

We do not claim one column of positive *lower* density in (a). In (iv) the atoms of a limit law can be limits of other columns, so (i) and (iv) are different hypotheses. We know no way back from two cuts with equal columns to a column of positive upper density, or from there to "K is morphic".

## 6. The condition in ordinary windows

Let β(x, y] be the bias of K(x, y], and for k ≥ 0 let

  W(k) = sup_{N≥2^k} (1/N)·Σ_{0≤x<N} |β(x, x+2^k] − β(0, N]|.

The windows may end after the first N letters. No expansion and no column occurs in W(k).

> **Proposition 8.** For all h, k ≥ 0, W(k) ≤ 8Δ_{⌊k/2⌋} + 16·2^{−k/2} and Δ_h ≤ W(⌊h/4⌋) + 5·(9/10)^h. So Σ_hΔ_h < ∞ if and only if Σ_kW(k) < ∞, and Δ_h → 0 if and only if W(k) → 0.

*Proof.* Let n = 2^k. For R ≥ h the h-th images of the vertices at depth R−h cut row R into *blocks* B of at most 2^{h+1} letters. By (5.1) there are at most A_{R−h} ≤ (3/4)^hA_R of them. Under **Q_R**, Σ_B|B|·|β(B)−M_R| = A_R·E|F_h(V_{R−h})−M_R| ≤ A_RΔ_h, and Δ_h is the supremum of these means over R ≥ h.

*First bound.* Let h = ⌊k/2⌋, N ≥ n, and R least with N_R ≥ N+n. Then A_R < N_R ≤ 4N, and 2^{R+1} ≥ N_R ≥ 2n gives R ≥ k ≥ h. Compare the windows with M_R. In one window the at most two cut blocks change #2−#1 by at most 2·2·2^{h+1}, and K₁, which is only in the window at x = 0, by at most 2. A complete block lies in at most n of the windows. So the mean of |β(x, x+n]−M_R| over x < N is at most 4Δ_h + 2^{h+3}/n + 2/(nN). In the same way |β(0, N]−M_R| ≤ 4Δ_h + (2^{h+2}+2)/N. The sum is at most 8Δ_h + 2^{h+4}/n.

*Second bound.* Let k = ⌊h/4⌋ and R ≥ h. If a block B is moved by i < n places, its sum of signs changes by at most 2i. The mean over i gives |B|·|β(B)−M_R| ≤ Σ|β(x, x+n]−M_R| + n, where x+1 runs over the sites of B. Sum over the blocks and divide by A_R: E_{Q_R}|F_h(V_{R−h})−M_R| is at most the mean of |β(x, x+n]−M_R| over 1 ≤ x < N_R, plus n(3/4)^h. As n ≤ 2^{h/4} ≤ (4/3)^h ≤ A_R < N_R, we may use W(k) with N = N_R. The letter K₁ and the cut 0 change the mean by at most 4/A_R ≤ 4(3/4)^h. And n(3/4)^h ≤ (9/10)^h. ∎

*One mean in each limit.* W(k) → 0 if and only if in every weak limit λ of the laws of K_{x+1}K_{x+2}…, x uniform in {0, …, N−1} and N → ∞, almost all ergodic components have the mean letter of λ. *Proof.* Let w_n(λ) be the λ-mean of |bias of the first n letters − mean bias of λ|. For fixed k, N → ∞ gives w_{2^k}(λ) ≤ W(k); let k → ∞ and use the ergodic theorem. Conversely, w_{2^l} is continuous in λ and decreases in l to 0 on the compact set of all λ, so uniformly (Dini). Hence for ε > 0 there is l such that the mean in the definition of W, for windows of 2^l letters and any large N, is below ε. Let k ≥ l and N ≥ 2^k. Split a window of 2^k letters into windows of 2^l letters, and compare all of them and β(0, N] with β(0, 2N]. This gives W(k) ≤ 4ε + 2^{l−k} for large k. ∎

So Δ_h → 0 says that almost all components of one limit have the same mean. Different limits may still have different means; the summability excludes this. **Neither Δ_h → 0 nor Σ_kW(k) < ∞ is proved for K.** The first bound, from images of pieces to windows, is partly in [OM, (5.2), (5.3)], for mean squares and under a worst-case condition. One mean in each limit of prefixes is the conclusion of [OM, Theorem 2(a)] under that condition, Σe_m² < ∞, which is open too. So under it Δ_h → 0. In our notes we did not find the second bound or the equivalence.

## 7. Finite data

For orientation only. The values of b(n) at n = ⌊2^{r/2}⌋, r = 8, …, 33:

| n | 16 | 22 | 32 | 45 | 64 | 90 | 128 | 181 | 256 | 362 | 512 | 724 | 1024 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| b(n) | 1 | 0 | 0 | 0 | 2 | 2 | 6 | 2 | 1 | 0 | 0 | 0 | 4 |

| n | 1448 | 2048 | 2896 | 4096 | 5792 | 8192 | 11585 | 16384 | 23170 | 32768 | 46340 | 65536 | 92681 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| b(n) | 1 | 1 | 0 | 2 | 0 | 0 | 0 | 2 | 0 | 0 | 0 | 4 | 3 |

In the 13 cases with b(n) = 0 the same program found R(n) = L(n), the case of Corollary 2.

- *Who computed what.* The table was computed by an AI research tool with an exact program, which compares all matching stretches letter by letter. For n ≤ 724 the tool compared it with a direct count. The program is not included here, and we have not rerun it. The values at n = 16, 64, 128, 256, 512, 1024, 2048 and 4096 are also in [EF, §8]. There other programs give b(n) ≤ 6 for all n from 3 to 2100.
- **These are 26 lengths. They do not show that b(n) = 0 for infinitely many n, or that b(n) stays bounded.** They say nothing about Σ_hΔ_h.

## 8. What this does not say

- **Σ_hΔ_h < ∞ is open for K.** We do not even know whether Δ_h → 0.
- **A biased morphic K is allowed.** It has finitely many columns, which agrees with Theorem 4, and no conflicts of large length, so Theorem 1 says nothing about it. Only if K is not morphic is b(n) defined for every n. We do not know whether a biased morphic K would satisfy the hypothesis.
- *No converse.* Few words in prefixes, or early repeats with equal columns, are not shown to imply a biased density or morphicity.
- *Prefixes only.* p(n, N) is about beginnings of K. It does not bound the number of all words of n letters in K.
- *Credit and search.* The tree and (F) are from [MS], the numbers L(n) and b(n) and the count of runs from [EF]. Theorem 4(a) and Corollary 5(i), (iii), (iv) follow at once from the finite sets of columns in [MS, Theorems 2 and 6]; (iv) is only another form of what is said there. Under the condition (C), [MS, Theorem 3(c)] already gives p(n, N) ≤ C_εn + εN; new in Lemma 6 are the weaker input (F) alone and the count of words together with columns. The complementary expansions in Lemma 7 are from [EF, §7.3]. In our own notes and in a short web search (24 December 2026, three queries, results seen as excerpts only) we did not find Theorem 1, Corollaries 2 and 3, or Theorem 4(b). For Proposition 8 we compared only with our own notes. Counting factors and repeats in prefixes of an infinite word is standard.

**Open.** Is Σ_hΔ_h < ∞? Is b(n) bounded along some sequence of lengths? Is R(n) = L(n) for infinitely many n? Is R(n)/n unbounded? Has some piece away from cut 1 a proper descendant of its own type?

## References

- [DC] A. Della Corte, *Kolakoski sequence: links between recurrence, symmetry and limit density*, Open J. Discrete Appl. Math. 4 (2021), 29–44; [arXiv:2002.08306](https://arxiv.org/abs/2002.08306). Not opened for this note; Conjecture 1 is quoted as in [FE].
- [EF] J. Paglino, *Early splits of columns in the Kolakoski sequence and density 1/2*, version 1.1, this repository, [structure/early-forks](../early-forks/NOTE.md).
- [FE] J. Paglino, *How closely can a prefix of the Kolakoski sequence follow a biased trend?*, this repository, [discrepancy/fit-error-rate](../../discrepancy/fit-error-rate/NOTE.md).
- [MS] J. Paglino, *An average condition on the expansion tree of the Kolakoski sequence under which its 2s have a density*, version 1.1, this repository, [structure/mean-square-gaps](../mean-square-gaps/NOTE.md).
- [OM] J. Paglino, *One mean letter in every limit law of the Kolakoski sequence, under a condition on cancellation*, this repository, [structure/one-mean](../one-mean/NOTE.md).
- [PL] J. Paglino, *Parity lock is equivalent to morphicity for the Kolakoski word*, this repository, [structure/parity-lock-morphicity](../parity-lock-morphicity/NOTE.md).
- [RM] J. Paglino, *Density 1/2 and morphicity of the Kolakoski sequence, under a rate of cancellation*, this repository, [structure/rate-and-morphicity](../rate-and-morphicity/NOTE.md).
