# Repeats before the first parity conflict: a test for density 1/2 in the Kolakoski sequence, under a condition on averages

**Author:** Johnny Paglino

*Version 2 (26 December 2026). New: a rate in Theorem 1, with a new proof, and Section 7. See the changelog.*

**Abstract.** Whether the letter 2 has a density in the Kolakoski sequence K = 1221121221… is open. By an earlier note it has one if certain averages on the expansion tree of K are summable. **That condition is open.** It says that Σ_kW(k) < ∞, where W(k) is the supremum over N ≥ 2^k of the mean absolute difference between the bias (#2−#1)/length of the 2^k letters that begin at a uniform random one of the first N places and the bias of the first N letters. A conflict of length n is a word of n letters that starts in K at two places of different parity. L(n) is the length of the shortest beginning of K that contains one, and b(n) is the number of words of n letters seen with both possible next letters before that. We prove: if the condition holds, K is not morphic and the density is not 1/2, then b(n) ≥ log₂(L(n)/n) − C → ∞. So, under the condition, the density is 1/2 if for infinitely many n the first repeated word of n letters starts at places of different parity. We also give tests by returns of parity histories. All hypotheses are open, and a biased morphic K is not excluded.

**Status.** All proofs are by hand, from the imports named. **The condition Σ_hΔ_h < ∞, "K is not morphic", "b(n) does not tend to infinity", and the second hypotheses in Corollaries 2, 3, 5 and 10 are open for K.**
- *Sources.* The results come from write-ups made with several AI tools; AI readers rebuilt them, gave the proof of Theorem 1 printed here, Lemmas 6, 7 and 11(b) and the constants in Proposition 8, and added test (b). [FR, Theorem 4] is proved in that note. The writer of this note rebuilt all proofs printed here.
- *Reading.* Version 1 was read by an independent blind AI referee, by hand, who rebuilt every proof and found no false step. A blind AI referee then read version 2, by hand, and rebuilt what is new: Theorem 1 with its rate, Lemma 11, the proofs of Corollary 3 and Theorem 4, Section 7, and the proof of [FR, Theorem 4]. The referee compared the statements quoted from our notes with their sources, but did not open [DC] and [VJ]. No false step was found. The referee read the text before the repairs and cuts. These concern this status, one credit, the wording and the length. The same referee then checked them by hand and found one wrong sentence, on the search in Section 8. It is corrected; this correction was not read again.

**Disclosure.** These results were discovered with AI research tools, directed by the author. For the checking of the proofs see the status.

---

## 1. Setting

*Cuts and columns.* P(x) = K₁+…+K_x, the *cut* x is the place after x letters, and K(x, y] = K_{x+1}…K_y. The *column* of a cut x is c(x) = (K_{P^i(x)+1})_{i≥1}. Since K_{P(x)+1} = 1 + (x mod 2), it is the list of the parities of x, P(x), P²(x), …. K is morphic if and only if only finitely many columns occur [PL, §3], [RM, Lemma 11].

*The tree* [MS, §1.1]. A *piece* is an occurrence of 2, 11, 12 or 21 in K. The root is K₂ = 2, and the children of a piece are the one or two pieces of its expansion inside K. The pieces at depth j fill K(1, N_j], N_j = P^j(2). This is *row j*, with A_j = N_j−1 letters, its *sites*. So A₀ = 1 and A_{j+1} ≤ 2A_j. The *type* of a vertex is its word and the column of its left cut. The type fixes all images of the vertex. It also fixes the column of every cut inside an image from the place of the cut there, since K_{x+1} and c(x) determine c(x+1) [RM, (6.1)]. The *bias* of a word is (#2−#1)/length. F_h(V) is the bias of the h-th image of V, and M_h is F_h of the root.

*The law Q_S:* a uniform site of row S; V_j is its ancestor at depth j ≤ S. Put

  Δ_h = sup_{j≥0} E_{Q_{j+h}}|F_h(V_j) − M_{j+h}|.

The letter is drawn from the row on which the bias is read. **The hypothesis of this note is Σ_hΔ_h < ∞. It is open for K.** Section 6 states it without the tree. Under it 2 has a density (1+m)/2 in K, and if m ≠ 0, then [MS, Theorem 6]

  (F) for every ε > 0 there is a finite set T of types with Q_S(V_j has a type in T) ≥ 1−ε for all S ≥ j ≥ 0.

The proofs of the results in Sections 2 and 7 use only the density, (F), the finite sets of columns that [MS] derives from (F), and, for Theorem 1, [FR, Theorem 4], which has no hypothesis on averages. So the results also hold under the condition (C) of [MS], by Theorems 2 and 3(a) there; (C) is open too.

*Words.* p(n, N) is the number of different words K(x, x+n], 0 ≤ x < N. They may end after the first N letters. col(N) is the number of different columns of the cuts 0, …, N−1.

*Conflicts* [EF, §7.1]. A *conflict of length n* is a word of n letters that starts in K at two cuts of different parity. There is one of every length if and only if K is not morphic [PL, Theorem A]. If there is one, L(n) is the least N such that K₁…K_N contains both occurrences for some conflict of length n, and b(n) is the number of words u of n letters such that u1 and u2 both occur in the first L(n)−1 letters. The *first repeat* R(n) is the least N such that K₁…K_N contains one word of n letters at two different cuts. So R(n) ≤ L(n).

## 2. Results

> **Theorem 1.** Suppose that Σ_hΔ_h < ∞ and that K is not morphic. If b(n) does not tend to infinity, then 2 has density 1/2 in K. More exactly, if the density is not 1/2, then L(n)/n → ∞, and there is C with b(n) ≥ log₂(L(n)/n) − C for all n ≥ 1.

If R(n) = L(n), no word of n letters occurs twice in the first L(n)−1 letters, so b(n) = 0. This gives the simplest case.

> **Corollary 2.** Suppose Σ_hΔ_h < ∞. If for infinitely many n the first repeated word of n letters starts at two cuts of different parity, that is, R(n) = L(n) < ∞, then 2 has density 1/2 in K.

Here "K is not morphic" is contained in the hypothesis, since a conflict of length n contains one of each smaller length.

> **Corollary 3.** Suppose Σ_hΔ_h < ∞.
> - (a) If there are c > 0 and pairs (n, N) with N/n arbitrarily large and p(n, N) ≥ cN, then 2 has density 1/2. The density is also 1/2 if R(n)/n is unbounded.
> - (b) If the density is not 1/2, there is C such that for every n ≥ 1 two cuts 1 ≤ x < y with y+n ≤ Cn begin equal words of n letters *and have equal columns*. Moreover col(N) = o(N).

> **Theorem 4.** Suppose Σ_hΔ_h < ∞, and that the density of 2 is not 1/2.
> - (a) There are a column y and a number s ≥ 1 with #{1 ≤ x ≤ N : c(x) = y} ≥ N/(2s) for infinitely many N.
> - (b) Let s be the size of a set T as in (F) for ε = 1/4. Some vertex u of the tree, not the piece K₂ at its place at cut 1, has a proper descendant v of the same type, less than (4/3)(s+4) levels below it.

> **Corollary 5.** Suppose Σ_hΔ_h < ∞. Then 2 has density 1/2 in K if one of the following holds.
> - (i) For every column y the set of the cuts with column y has upper density 0.
> - (ii) No piece except K₂ at cut 1 has a proper descendant of its own type.
> - (iii) No two cuts of K have equal columns.
> - (iv) For some sequence N → ∞, the column of a uniform cut x ≤ N has a limit law with a part without atoms.

(iii) implies (i) and (ii). (iii) is Conjecture 1 of Della Corte [DC], in the form of [FE, §8.4]. Each of (i)–(iv) implies that K is not morphic. (A morphic K has finitely many columns and types, so all four fail.)

## 3. Few words in prefixes

This section is needed only for Corollary 3(a) and the last claim of 3(b).

> **Lemma 6.** Assume (F). For every ε > 0 there is C_ε such that for all n ≥ 1 and N ≥ C_εn the cuts 0, …, N−1 carry at most εN different pairs (word of n letters after the cut, column of the cut). In particular p(n, N) ≤ εN and col(N) ≤ εN.

*Proof.* Let 0 < ε < 1, T as in (F), and J such that each type of T that occurs in the tree occurs at a depth ≤ J. Let S be least with A_S ≥ N+n. As A_S ≤ 2A_{S−1}, A_S < 2(N+n) ≤ 4N for N ≥ n. Every word K(x, x+n], 1 ≤ x < N, lies in row S. If N ≥ n/ε, then nA₀ = n ≤ εA_S. Let j be the largest depth with nA_j ≤ εA_S; then j < S. Put k = S−j ≥ 1, and cut row S into the k-th images of the vertices at depth j.
- *Images with a type not in T* contain at most εA_S sites, by (F) under **Q_S**.
- *Words that leave the image in which they start:* fewer than n for each image, so at most nA_j ≤ εA_S.
- *All other words:* the type and the place in the image fix the word and the column. A type of T occurs at a depth ≤ J, so its k-th image has at most A_{J+k} letters. This gives at most |T|·A_{J+k} pairs.

By the choice of j, 2^{j+1} ≥ A_{j+1} > εA_S/n ≥ εN/n. So j is as large as we like if N/n is large. By (5.1) below, A_{J+k} ≤ (3/4)^{j−J}A_S for j ≥ J. So for N/n ≥ C, with C large and depending on ε only, |T|·A_{J+k} ≤ εA_S and 1 ≤ εN. With the cut 0 there are at most 1+3εA_S ≤ 13εN pairs. As ε was arbitrary, this proves the lemma, with ε/13 in place of ε. ∎

## 4. Conflicts are not at linear distance

> **Lemma 7.** Suppose that K is not morphic and that 2 has a density in K, not equal to 1/2. Then L(n)/n → ∞.

*Proof.* Let the density be (1+m)/2, and suppose L(n) ≤ Cn for infinitely many n. For such an n let the word of the conflict start at the cuts x and y, with x+n, y+n ≤ L(n). The parities of x and y differ. So the expansions of the two occurrences, after the cuts P(x) and P(y), have the same run lengths and opposite first letters. They are complementary words of one length ℓ ≥ n, in the first P(L(n)) ≤ 2Cn letters. By the density, #2−#1 = mt+o(t) in the first t letters. So #2−#1 = mℓ+o(n) in each of the two words. The two numbers are opposite, and ℓ ≥ n. So m = 0, a contradiction. ∎

## 5. Early repeats, columns and types

*Growth.* For all h ≥ 0,

  A_{h+1} ≥ (4/3)·A_h.              (5.1)

For h = 0 this is 2 ≥ 4/3. For h ≥ 1 row h has A = A_h ≥ 2 letters and starts with K₂K₃ = 22. As K has no factor 111, the other A−2 letters have a sum of at least (A−2) + (A−4)/3. So A_{h+1}, which is the letter sum of row h, is at least 4 + (A−2) + (A−4)/3 = (4A+2)/3.

> **Lemma 11 (early repeats with equal columns).** Assume (F). Let T be a set as in (F) for ε = 1/4, s = |T|, and r the least integer with r+1 ≥ (4/3)(s+4).
> - (a) Some vertex u, not the piece K₂ at its place at cut 1, has a proper descendant v of the same type, at most r levels below it.
> - (b) There is C such that for every n ≥ 1 two cuts 1 ≤ x < y with y+n ≤ Cn begin equal words of n letters and have equal columns. In particular R(n) ≤ Cn.

*Proof.* Let S ≥ r. Under **Q_S** let X be the number of depths j ≤ r at which V_j has a type in T and is not K₂ at its place at cut 1. That piece has an image of A_{S−j} letters in row S, so it is V_j with probability A_{S−j}/A_S ≤ (3/4)^j, by (5.1). With (F),

  E X ≥ (3/4)(r+1) − Σ_{j≤r}(3/4)^j ≥ s + κ, κ = 4(3/4)^{r+1} > 0.

As X ≤ r+1, X ≥ s+1 has probability at least κ/(r+1). Then two of these vertices, u above v, have the same type. This proves (a). There are finitely many pairs (u, v) at depths ≤ r, say g; g does not depend on S. So for every S ≥ r there is such a pair for which V_j = v, j the depth of v, has probability at least c := κ/(g(r+1)) under Q_S. The pair may depend on S, but c does not.

Let v lie k ≥ 1 levels below u, let x_u, x_v be their left cuts, and h = S−j. In every row only the first piece starts at cut 1, and this is K₂ at its place. So x_u ≥ 2, and x_v ≥ P^k(x_u) > x_u. The h-th images of u and v are the same word, of at least cA_S letters. They start at the cuts P^h(x_u) < P^h(x_v), which have equal columns. The image of v lies in row S, that of u in row S−k, which is a beginning of row S; so both end by N_S.

Given n, take the least S ≥ r with cA_S ≥ n. If S > r, then A_S ≤ 2A_{S−1} < 2n/c. If S = r, then N_S = N_r. So N_S ≤ Cn with C = 2/c + 1 + N_r. ∎

*Proof of Theorem 1.* The density exists; suppose that it is not 1/2. Then (F) holds, L(n)/n → ∞ by Lemma 7, and R(n) ≤ Cn by Lemma 11. For all n ≥ 1, [FR, Theorem 4] says

  L(n) ≤ n + P^{b(n)+1}(R(n) − n).

As P(x) ≤ 2x, L(n) ≤ 2^{b(n)+1}R(n) ≤ 2^{b(n)+1}Cn. So b(n) ≥ log₂(L(n)/n) − 1 − log₂C → ∞. ∎ (The proof in [FR] uses nothing from this note.)

*Proof of Corollary 3.* If the density is not 1/2, (F) holds. (a) Lemma 6 contradicts the first hypothesis, and Lemma 11(b) the second. (b) This is Lemma 11(b), and Lemma 6 for n = 1. ∎

*Proof of Theorem 4.* *(a).* By the paragraph "Columns" after [MS, Theorem 6] there is a finite set S of columns such that for all large N at most N/2 of the cuts 1 ≤ x ≤ N have c(x) ∉ S. Let s = |S|. For each large N one of the s columns has at least N/(2s) of these cuts. So one of them does for infinitely many N. (Under (C) use [MS, Theorem 2].) *(b)* is Lemma 11(a), as r < (4/3)(s+4). ∎

*Proof of Corollary 5.* If the density is not 1/2, (i) contradicts Theorem 4(a) and (ii) contradicts Theorem 4(b). (iii) implies (i). It also implies (ii): the left cuts of u and v in Theorem 4(b) are different, as in the proof of Lemma 11, and have equal columns. (iv) Let c > 0 be the mass of the part without atoms, and ε < c. By the source used in (a), a finite set of columns misses at most εN of the cuts x ≤ N, for all large N. A finite set is closed. So along the N that give the limit law, its share is at most 1−c+o(1), a contradiction. ∎

## 6. The condition in ordinary windows

Let β(x, y] be the bias of K(x, y], and for k ≥ 0 let

  W(k) = sup_{N≥2^k} (1/N)·Σ_{0≤x<N} |β(x, x+2^k] − β(0, N]|.

The windows may end after the first N letters.

> **Proposition 8.** For all h, k ≥ 0, W(k) ≤ 8Δ_{⌊k/2⌋} + 16·2^{−k/2} and Δ_h ≤ W(⌊h/4⌋) + 5·(9/10)^h. So Σ_hΔ_h < ∞ if and only if Σ_kW(k) < ∞, and Δ_h → 0 if and only if W(k) → 0.

*Proof.* Let n = 2^k. For R ≥ h the h-th images of the vertices at depth R−h cut row R into *blocks* B of at most 2^{h+1} letters. By (5.1) there are at most A_{R−h} ≤ (3/4)^hA_R of them. Under **Q_R**, Σ_B|B|·|β(B)−M_R| = A_R·E|F_h(V_{R−h})−M_R| ≤ A_RΔ_h, and Δ_h is the supremum of these means over R ≥ h.

*First bound.* Let h = ⌊k/2⌋, N ≥ n, and R least with N_R ≥ N+n. Then A_R < N_R ≤ 4N, and 2^{R+1} ≥ N_R ≥ 2n gives R ≥ k ≥ h. Compare the windows with M_R. In one window the at most two cut blocks change #2−#1 by at most 2·2·2^{h+1}, and K₁, which is only in the window at x = 0, by at most 2. A complete block lies in at most n of the windows. So the mean of |β(x, x+n]−M_R| over x < N is at most 4Δ_h + 2^{h+3}/n + 2/(nN). In the same way |β(0, N]−M_R| ≤ 4Δ_h + (2^{h+2}+2)/N. The sum is at most 8Δ_h + 2^{h+4}/n.

*Second bound.* Let k = ⌊h/4⌋ and R ≥ h. If a block B is moved by i < n places, its sum of signs changes by at most 2i. The mean over i gives |B|·|β(B)−M_R| ≤ Σ|β(x, x+n]−M_R| + n, where x+1 runs over the sites of B. Sum over the blocks and divide by A_R: E_{Q_R}|F_h(V_{R−h})−M_R| is at most the mean of |β(x, x+n]−M_R| over 1 ≤ x < N_R, plus n(3/4)^h. As n ≤ 2^{h/4} ≤ (4/3)^h ≤ A_R < N_R, we may use W(k) with N = N_R. The letter K₁ and the cut 0 change the mean by at most 4/A_R ≤ 4(3/4)^h. And n(3/4)^h ≤ (9/10)^h. ∎

**Neither Δ_h → 0 nor Σ_kW(k) < ∞ is proved for K.** The first bound, from images of pieces to windows, is partly in [OM, (5.2), (5.3)], for mean squares and under a worst-case condition.

## 7. Returns of a type

A *letter type* is a pair t = (a, y) of a letter a and an infinite word y over {1,2}. The letter K_{x+1}, x ≥ 1, has the letter type (K_{x+1}, c(x)). We consider all pairs, in K or not.

*Children.* Write y = iu with first letter i, and put g_a(iu) = (3−i)·g_i^a(u), where g_i^a means g_i applied a times. The first k letters of g_a(y) depend only on the first k letters of y, so this defines g_a, and it is a bijection. In K, c(x+1) = g_a(c(x)) for a = K_{x+1} [RM, (6.1)]. The *children* of (a, iu) are (i, u) and, if a = 2, also (i, g_i(u)). In K these are the letter types of the run of a letters i that K_{x+1} becomes: its cuts are P(x) and, if a = 2, P(x)+1.

*Histories.* So (v, y) has exactly three parents:

  I₁(v, y) = (1, vy), I₂(v, y) = (2, vy), I₂′(v, y) = (2, v·g_v^{−1}(y)).

It is the only child of the first, the first child of the second and the second child of the third. A *history* of length q ≥ 1 is a word w = w₁…w_q over {1, 2, 2′}, read downwards; I_w applies I_{w_q} first and I_{w₁} last. If two types agree in their first k symbols (letter, then column), k ≥ 0, their images under each of the three maps agree in the first k+1. So I_w has exactly one fixed type t_w: apply it again and again. That I_w fixes t means that w leads from t down to t. Different histories from t lead to different places. Hence

  r_q(t) := #{w : |w| = q, t_w = t} is the number of copies of t exactly q levels below t.  (7.1)

The 3^q types t_w are computed from w alone; K does not occur.

> **Theorem 9.** Suppose Σ_hΔ_h < ∞, and that the density d of 2 is not 1/2. Put Λ = 1+d. Then K has a letter type t with
>
>   Σ_q f_qΛ^{−q} = 1 and Σ_q q·f_qΛ^{−q} < ∞,  (7.2)
>
> where f_q is the number of first returns: ways from t to t of length q that do not meet t in between. If δ is the greatest common divisor of the q with f_q > 0, then r_{δk}(t)·Λ^{−δk} tends to a positive limit as k → ∞.

> **Corollary 10.** Suppose Σ_hΔ_h < ∞, or equivalently Σ_kW(k) < ∞. Then 2 has density 1/2 in K if one of the following holds.
> - (a) No letter type of K occurs twice at one depth below itself.
> - (b) There is ρ < 4/3 such that every letter type t, in K or not, has r_q(t) ≤ ρ^q for all large q.
> - (c) For every q ≥ 1 the 3^q histories of length q have different fixed types.

(c) is the simplest case: it says r_q(t) ≤ 1 for all t and q, and implies (a) and (b).

*Proof of Theorem 9.* *Visits.* Take T from (F) with ε = 1/4, and let J be the set of the letter types of K inside pieces with a type in T. J is finite. For a site of row n consider the *path* of its n+1 ancestor letters, from K₂ to the site. Its letter at depth j lies in V_j. So under **Q_n** the expected number of visits of the path to J is at least (3/4)(n+1). The paths correspond to the A_n sites. As A_{n+1} is the letter sum of row n, A_{n+1}/A_n → Λ.

*One type.* Let t ∈ J and F(z) = Σf_qz^q. If t occurs at depth p, then A_{p+sq} ≥ r_q(t)^s for all s. So r_q(t) ≤ Λ^q. For 0 < z < 1/Λ the series 1+Σr_q(t)z^q converges, and it equals Σ_{k≥0}F(z)^k. So F(z) < 1, and F(1/Λ) ≤ 1.

*Deleting loops.* Let z = e^{−u}/Λ with u > 0, and C_u = sup_m A_mz^m < ∞. Let X be the number of visits of the path to t. If X ≥ s+1, delete the part between the first and the (s+1)-st visit, of length l. Both ends have the same type, so everything below can be kept, and we get a path of length n−l from K₂. This path, whose first visit to t is the place of the cut, and the ordered list of the s deleted first returns give back the old path. The number of such lists is the coefficient of z^l in F(z)^s. Hence

  Q_n(X ≥ s+1) ≤ A_n^{−1}·Σ_l A_{n−l}·[z^l]F^s ≤ C_u·z^{−n}A_n^{−1}·F(z)^s = e^{un+o(n)}·F(z)^s.  (7.3)

Let α > 0 and s = ⌊αn⌋. If u+α·log F(z) < 0 for some u, this tends to 0, and E X ≤ αn+o(n). Such a u exists if F(1/Λ) < 1 (with log 0 = −∞). It also exists if F(1/Λ) = 1 and Σq·f_qΛ^{−q} = ∞: then (1−F(z))/u = Σf_qΛ^{−q}(1−e^{−uq})/u → ∞ as u → 0, and log F ≤ F−1. In both cases E X = o(n), as α is arbitrary. If this held for all t ∈ J, the visits to J would be o(n). So some t ∈ J satisfies (7.2). Then f_qΛ^{−q} is a probability law with finite mean, r_q(t)Λ^{−q} is its renewal sequence, and the last claim is the renewal theorem. ∎

*Proof of Corollary 10.* K has no factor 111, so Λ ≥ 4/3. If the density is not 1/2, Theorem 9 gives a type t of K and c > 0 with r_q(t) ≥ cΛ^q for infinitely many q. This contradicts each of (a), (b) and (c). ∎

**Remarks.**
- **Each of (a)–(c) is open and contains "K is not morphic".** If K is morphic, its letter types form a finite set that is closed under children. The images contain no 111, and those of K₂ grow at least like (4/3)^q. So by the theory of finite nonnegative matrices some t in this set has r_q(t) ≥ c(4/3)^q, c > 0, for infinitely many q, and (a)–(c) fail. The tests (b) and (c) ask for more than K needs, since they speak of all letter types. By Theorem 9 it is enough that r_q(t) = o(Λ^q) for the letter types t of K.
- *Credit.* By [BF, Theorem 1] a regular biased fixed law of mean Λ ≠ 3/2 exists if and only if some type with letter 2 satisfies Σf_qΛ^{−q} = 1 and two further conditions. Here no such law is constructed. First returns of a letter type of K, there called a key, and the equation Σf_qλ^{−q} = 1 are already used in [PF, Theorem 7], for another purpose and under a hypothesis on the growth of the rows. That F ≤ 1 at the radius of convergence, and the two cases of (7.2), belong to the theory of countable nonnegative matrices [VJ]. In our public notes and in three web queries (24 December 2026, excerpts only) we did not find a test for the density by returns or coincidences of columns.

## 8. What this does not say

- **Σ_hΔ_h < ∞ is open for K**, and so is Δ_h → 0.
- **A biased morphic K is allowed.** It has finitely many columns, as in Theorem 4, and no conflicts of large length, so Theorem 1 says nothing about it. We do not know whether it would satisfy the hypothesis.
- *Credit and search.* The tree and (F) are from [MS], L(n) and b(n) from [EF], the bound between L(n) and R(n) from [FR]. Theorem 4(a) and Corollary 5(i), (iii), (iv) follow at once from the finite sets of columns in [MS, Theorems 2 and 6]. Under (C), [MS, Theorem 3(c)] already gives p(n, N) ≤ C_εn + εN. The complementary expansions in Lemma 7 are from [EF, §7.3]. In our notes and in a short web search (24 December 2026, three queries, excerpts only) we did not find Theorem 1 without its rate, Corollaries 2 and 3, or Theorem 4(b). For the rate, Lemma 11(b) and Proposition 8 we compared only with our notes; for Section 7 see there. The nearest earlier statement to Theorem 1 is [EF, Theorem 10(i)], under a condition on the largest gaps in the tree.

## References

- [BF] J. Paglino, *Regular biased fixed laws of the run-length derivative: a one-type criterion, and a three-edge lemma*, this repository, [measures/biased-fixed-laws](../../measures/biased-fixed-laws/NOTE.md).
- [DC] A. Della Corte, *Kolakoski sequence: links between recurrence, symmetry and limit density*, Open J. Discrete Appl. Math. 4 (2021), 29–44; [arXiv:2002.08306](https://arxiv.org/abs/2002.08306). Not opened for this note; Conjecture 1 is quoted as in [FE].
- [EF] J. Paglino, *Early splits of columns in the Kolakoski sequence and density 1/2*, version 1.1, this repository, [structure/early-forks](../early-forks/NOTE.md).
- [FE] J. Paglino, *How closely can a prefix of the Kolakoski sequence follow a biased trend?*, this repository, [discrepancy/fit-error-rate](../../discrepancy/fit-error-rate/NOTE.md).
- [FR] J. Paglino, *First repeats and equal parity histories in the Kolakoski sequence*, this repository, [structure/first-repeats](../first-repeats/NOTE.md).
- [MS] J. Paglino, *An average condition on the expansion tree of the Kolakoski sequence under which its 2s have a density*, version 1.1, this repository, [structure/mean-square-gaps](../mean-square-gaps/NOTE.md).
- [OM] J. Paglino, *One mean letter in every limit law of the Kolakoski sequence, under a condition on cancellation*, this repository, [structure/one-mean](../one-mean/NOTE.md).
- [PF] J. Paglino, *Two long beginnings and the frequencies of all words in the Kolakoski sequence, if it misses a smooth word*, this repository, [returns/prefix-frequencies](../../returns/prefix-frequencies/NOTE.md).
- [PL] J. Paglino, *Parity lock is equivalent to morphicity for the Kolakoski word*, this repository, [structure/parity-lock-morphicity](../parity-lock-morphicity/NOTE.md).
- [RM] J. Paglino, *Density 1/2 and morphicity of the Kolakoski sequence, under a rate of cancellation*, this repository, [structure/rate-and-morphicity](../rate-and-morphicity/NOTE.md).
- [VJ] D. Vere-Jones, *Ergodic properties of nonnegative matrices I*, Pacific J. Math. 22 (1967), 361–386. Not opened for this note.
