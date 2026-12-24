# The entropy of a window of the Kolakoski sequence at a uniform place

**Author:** Johnny Paglino

*Version 1 (24 December 2026).*

**Abstract.** Let K = 1221121221… be the Kolakoski sequence, which starts with 1 and equals its own run-length sequence. Let H(n, N) be the Shannon entropy (natural logarithm) of the word of n letters that starts at a uniform place among the first N places of K. *Without hypothesis* (computer-assisted through an imported lemma), H(n, N) ≥ log n − log 2 for N ≥ n ≥ 29. *If K is morphic*, H(n, N) ≤ log n + O(1). *Under an average condition on the expansion tree of K, which is open*, and if the density of the letter 2 is not 1/2, again H(n, N) ≤ log n + O(1); under a weaker condition, also open, the excess is o(√log n). So if H(n, N) − log n is unbounded over the pairs n ≤ N, then K is not morphic, and under the stronger average condition 2 has density 1/2. **Whether it is unbounded is open.** We do not claim the converse. A large number of different words does not by itself give an unbounded excess: they must also have mass. Whether K is morphic, and whether 2 has a density in K, are open.

**Status.** Theorems 2 and 3 are proved here by hand, from the imports named. Theorem 1 is computer-assisted through [FC, Lemma 2(b)], a finite enumeration; no other proof uses a computation. **The conditions (C) and (C₂) are open for K.** The tree, its laws and the consequences of (C) are taken from [MS].
- *Sources.* The proofs follow unpublished write-ups made with AI research tools. For Theorems 1 and 2, a second AI reader rebuilt the proof of Theorem 2, gave three clauses that are included, and proposed the present form of Theorem 1 and the remark in Section 3. For Theorem 3, a second AI reader rebuilt every step, found no false step, and asked for clauses that are included.
- *Reading of this text.* An independent blind AI referee read the whole text line by line and rebuilt every proof in it by hand, with most care the changes of law in Sections 3 and 4.4, Lemmas 5 to 7 with their constants, and the remark in Section 3. The referee compared the statements quoted from our notes with their sources, but did not open [Be], [BS], [CF] and [Pa]. No false step was found in the estimates. One citation in the proof of Theorem 2 named a converse statement and is replaced. Clauses on the weight of the starts x ≥ 1 and on n = 1 were missing and are added. These repairs and the other new wording were not read again.

**Disclosure.** These results were discovered with AI research tools, directed by the author. For the checking of the proofs see the status.

---

## 1. Setting and results

### 1.1 The quantity

K(x, y] = K_{x+1}…K_y, and the *cut* x is the place after the first x letters.

**Law of the window.** For n, N ≥ 1 let x be uniform in {0, 1, …, N−1} and X = K(x, x+n]. The window may end after the first N letters; it is not cut off. Put

  H(n, N) = −Σ_w Pr(X = w)·log Pr(X = w).

All logarithms are natural, except log₂. The law depends on N. No limit law on the hull of K is used, and none is assumed to exist.

K is *morphic* if it is the image, letter by letter, of a sequence generated from one letter by a substitution.

### 1.2 The tree, its laws and two conditions

We use the notation of [MS, §§1.1, 1.2]. Let P(x) = K₁+…+K_x. The *column* of the cut p is c(p) = (K_{P^i(p)+1})_{i≥1}. One expansion of a word replaces each letter by a run of that length. A *piece* is an occurrence of 2, 11, 12 or 21 in K. The root of the tree is the piece K₂ = 2, and the children of a piece are the one or two pieces of its expansion inside K. The pieces at depth j fill K(1, N_j], N_j = P^j(2), and A_j = N_j − 1 is the number of their letters. So A_0 = 1 and A_{j+1} ≤ 2A_j. We also call the letters of K(1, N_j] the *sites of level j*. The *type* of a vertex V is its word and the column of its left cut. It determines all images of V. L_h(V) is the length and F_h(V) the bias (#2−#1)/length of the h-th image, and M_h is F_h of the root. For a vertex v with two children, G(v, a) is the absolute difference of the biases of the two parts after a more expansions, and π_a(v) is the share of the left part in the total length then. For a vertex with one child G = 0.

**Law Q_l:** a uniform site of level l. V_j is its ancestor at depth j ≤ l. So Q_l(V_j = V) = L_{l−j}(V)/A_l, and under Q_l the path goes from V_j to the left child with probability π_{l−j−1}(V_j).

  γ_a² = sup { E_{Q_l} G(V_j, a)² : j ≥ 0, l ≥ j+1 }.

This is γ̃_a of [MS]: the supremum is over **all** levels l below the split. For s > 0 put G_s = Σ_{a≥0}(1+a)^s γ_a². The two conditions are

  (C) G_{3/2} < ∞,  (C₂) G_2 < ∞.

(C₂) implies (C). Both are open for K; it is not even known whether γ_a → 0. Under (C) the letter 2 has a density (1+m)/2 in K, m = lim M_h [MS, Theorem 2].

### 1.3 Results

> **Theorem 1 (lower bound; computer-assisted through [FC]).** For N ≥ n ≥ 29, H(n, N) ≥ log n − log 2.

> **Theorem 2 (morphic case).** If K is morphic, there is a constant C with H(n, N) ≤ log n + C for all n, N ≥ 1.

> **Theorem 3 (biased case, under a condition).** Suppose (C), and suppose that the density of 2 is not 1/2.
> - (a) Under (C₂) there is a constant C with H(n, N) ≤ log n + C for all n, N ≥ 1.
> - (b) Under (C), sup_{N≥1} H(n, N) ≤ log n + o(√log n) as n → ∞.

> **Corollary 4.** Suppose that H(n, N) − log n is unbounded over the pairs n ≤ N. Then K is not morphic. If moreover (C₂) holds, 2 has density 1/2 in K.
> If (C) holds and there are pairs n ≤ N, n → ∞, with H(n, N) − log n ≥ c·√log n for some c > 0, then 2 has density 1/2 in K.

*Proof of Corollary 4.* The first claim is Theorem 2. Under (C) the density exists. If it were not 1/2, Theorem 3 would contradict the hypothesis. ∎

One sparse sequence of pairs is enough, since the condition itself gives the density.

### 1.4 What this does not say

- **It is open whether H(n, N) − log n is unbounded.** Below we know only Theorem 1.
- *No converse.* A bounded excess is not shown to imply that K is morphic, nor that the density is not 1/2.
- *Many words are not enough.* The number p(n) of words of n letters in K satisfies p(n) > n log₂n − 2.028n if K is not morphic [PL, Theorem D]. This is a number of words anywhere in K. It says nothing on their mass at a uniform place. Let R be any set of words of n letters, and s = Pr(X ∈ R). Then
  H(n, N) ≤ log 2 + s·log p(n) + (1−s)·H(X | X ∉ R),
  and log p(n) = O(log n) for n ≥ 2 [CE, Theorem 1]. So a set R of mass O(1/log n) changes the entropy by O(1), even if it has n^{1+δ} words. Theorem 1 of [CE] gives many words of positive upper Banach density, if the exponent of p(n) is more than 1; but each word may be frequent only in its own late windows, and no bound for its mass follows.
- *What would be enough.* Suppose that there is an ε > 0 such that for every C there are n ≤ N for which no Cn words together have mass ≥ 1−ε. Then the excess is unbounded. Indeed, for large C we have n ≥ 29, since otherwise Cn ≥ 2ⁿ. All but the Cn most probable words have probability at most 1/(Cn) each, and more than ε together. By the proof of Theorem 1 all probabilities are at most 2/n. So H(n, N) ≥ log n − log 2 + ε·log C.

### 1.5 Credit

- The tree, the laws Q_l, the averages and the sign rule are from [OP] and [MS]. The method of orthogonal increments for a uniform site is that of [OM]. Lemma 5 is close to [MS, Theorem 1]; it has a weighted sum over the heights in place of a maximum.
- That smooth words have only squares of bounded length and no cubes is a theorem of Carpi, which we know at second hand; Theorem 1 uses instead the lemma of [FC], whose content without its constant is also Carpi's (see there).
- For fixed points of primitive substitutions, H ≤ log n + O(1) is immediate, since the number of factors is O(n). Pansiot's bound O(n log n) for the number of factors in the case where all letters grow [Pa] gives log n + log log n + O(1). Entropies of blocks of automatic sequences, for the frequencies in the infinite sequence, were studied by Berthé [Be]; logarithmic growth for the Thue–Morse sequence is well known [CF]. In a short web search (24 December 2026) we did not find Theorem 2, its general form in Section 3, or Theorem 3. We saw the papers named only through abstracts and search excerpts. The general form may well be known. The entropy of a window under Dekking's law on the smooth sequences, which is another law than that of a uniform place in K, is treated in our note [critical-order](../critical-order/NOTE.md).

## 2. Proof of Theorem 1

[FC, Lemma 2(b)]: if a smooth word has two occurrences of a word of length m ≥ 29 at distance p, then p − m > 24. (Factors of K are smooth. In [FC] p − m is called the gap; it may be negative.) So for n ≥ 29 two occurrences of a word of n letters in K have distance more than n. Hence a word starts at no more than 1 + (N−1)/n of the cuts 0, …, N−1, and for N ≥ n

  Pr(X = w) ≤ 1/N + 1/n ≤ 2/n for every w.

So H(n, N) ≥ −log max_w Pr(X = w) ≥ log(n/2). ∎

*Remark (by hand).* K contains no 40th power [PL, Lemma H2]. So the distance is more than n/40, and in the same way H(n, N) ≥ log n − log 41 for N ≥ n ≥ 1, without a computer.

## 3. Proof of Theorem 2

In this and the next section C denotes constants that do not depend on n, N or on a level or depth. *Codes.* If a random object can be described by a binary prefix code with expected length ℓ, its entropy is at most ℓ·log 2; and for every law there is a prefix code whose expected length is at most its entropy divided by log 2, plus 1.

For N < n we have H(n, N) ≤ log N ≤ log n. For n = 1, H ≤ log 2. So let N ≥ n ≥ 2, and let K be morphic. Then K has a parity lock [PL, Theorem A]: for some g, every word of g letters occurs in K only at places of one parity. So the g letters after a cut determine its whole column [PL, §3, “Column formulation”]. Hence only finitely many columns occur, and the tree has finitely many types.

*Growth.* K has no 111. So a word of L letters in K has letter sum at least L + ⌊L/3⌋ ≥ (4L−2)/3, and

  L_{h+1}(p) − 2 ≥ (4/3)(L_h(p) − 2)            (3.1)

for each type p. Every piece has L_h ≥ 3 for h ≥ 3, so L_h(p) → ∞. Let h_p be the least h with L_h(p) > n. As L_{h_p}(p) − 2 ≥ n − 1 ≥ n/2,

  L_{h_p+k}(p) ≥ (n/2)·(4/3)^k for k ≥ 0.             (3.2)

*Blocks.* Take the least S with A_S ≥ N+n. As A_0 = 1, S ≥ 1, and A_S ≤ 2A_{S−1} < 2(N+n) ≤ 4N. For a vertex v let ℓ(v) be the length of its image at level S. On each path from the root down to depth S stop at the first vertex with ℓ ≤ n. The root has ℓ = A_S > n, and the vertices at depth S have ℓ ≤ 2 ≤ n. So the images of the stopped vertices, the *blocks*, partition the sites of level S. A stopped vertex is not an only child, since an only child has the same ℓ as its parent. Its parent has a type p, and its image at level S is the h-th image with h = h_p + k for some k ≥ 0. The triple (p, k, which child) determines the word of the block and its length, for given n. It has a prefix code of length O(1+k), as there are finitely many p.

*The first block.* A start x ≥ 1 belongs to the site x+1 of level S. As N−1+n ≤ A_S, the whole window lies in this level. **Law Q_S:** vertices with the same p and k lie at one depth, so their images are disjoint. Given such a parent, the site lies in a stopped child with probability at most 2n/L_{h_p+k}(p) ≤ 4(3/4)^k. So the triple of the block of a uniform site has the parent (p, k) with probability at most 4(3/4)^k. **Change of law:** we do not condition on x ≥ 1. Each start x ∈ {1, …, N−1} keeps its weight 1/N, against 1/A_S under Q_S, and the start x = 0 has cost 0; the total weight is (N−1)/N. So the mean of a nonnegative cost over the starts is at most A_S/N < 4 times its mean under Q_S. Hence the triple of the first block has a code of bounded expected length. Given the block, the place of the start in it has at most n values, so its entropy is at most log n.

*The later blocks.* Describe the triples of the next blocks, in order, until n letters are known. By (3.2) at most 2A_S/L_{h_p+k}(p) ≤ 4(A_S/n)(3/4)^k blocks have a parent of the kind (p, k). So the code lengths of all blocks of the level add up to at most C·A_S/n. Each block is needed as a later block for fewer than n starts, and each start has the weight 1/N. So the expected length of the later codes is at most C·A_S/N ≤ 4C.

One more bit, given first, tells whether x = 0. In this case the word is fixed and nothing else is described. So, given this bit, the entropy of each further part is Pr(x ≥ 1) times its entropy for the starts x ≥ 1, and it is at most log 2 times the expected code length with the weights 1/N used above. The place in the first block adds at most log n. Altogether H(n, N) ≤ log n + C. ∎

**Remark (which property is used).** The proof uses finitely many types and exponential growth, and little else about K. *Let σ be a substitution on a finite alphabet, with no empty images, let y be the image under a letter coding of a sequence σ^ω(a), and suppose that |σ^k(b)| ≥ c·q^k for all k ≥ 0 and all letters b that occur, with some c > 0 and q > 1. Then the entropy of the word of n letters at a uniform place among the first N places of y is at most log n + O(1), for all n, N ≥ 1.* Indeed, take the tree of σ below a, with letters as types and L_h(b) = |σ^h(b)|. As σ^{h+k}(b) consists of the words σ^k(b′), b′ in σ^h(b), L_{h+k}(b) ≥ c·q^k·L_h(b). This replaces (3.2) by L_{h_b+k}(b) ≥ c·q^k·n. With d the largest length of an image σ(b), a vertex has at most d children, and |σ^S(a)| ≤ d·|σ^{S−1}(a)|. The rest is the same, with other constants. The sequence over {1,3} that starts with 3 and equals its own run-length sequence is an example [BS], though there the count of factors is enough. The proof does not cover letters whose images stay bounded or grow like a power of k.

## 4. Proof of Theorem 3

Suppose (C) and m ≠ 0, and put λ = (3+m)/2. By [MS, Theorem 3(b)] there are constants 0 < c ≤ C with

  c·λ^i ≤ A_i ≤ C·λ^i for all i ≥ 0.              (4.1)

As K has no 111 and no 222, 4/3 ≤ λ ≤ 5/3. In (a) let s = 2 and in (b) s = 3/2, so G_s < ∞. Put δ = 2s−3, that is, δ = 1 in (a) and δ = 0 in (b). Let G_s(D) = Σ_{a≥D}(1+a)^sγ_a² and T_r = Σ_{a≥r}γ_a; this is finite by Cauchy–Schwarz, as s > 1.

**A sum.** For s ∈ {3/2, 2},

  Σ_{r≥0}(1+r)^{s−2}T_r² ≤ 16·G_s.                (4.2)

*Proof.* Let first only finitely many γ_a be nonzero. Since Σ_{r≤a}(1+r)^{s−2} ≤ 2(1+a)^{s−1} and T_a²−T_{a+1}² ≤ 2γ_aT_a, summation by parts bounds the left side Y by 4Σ_a(1+a)^{s−1}γ_aT_a. By Cauchy–Schwarz this is at most 4·G_s^{1/2}·Y^{1/2}. In general cut off the sequence and let the cut tend to infinity. ∎

### 4.1 The wrong signs have a bounded cost

Let D₀ ≥ 1 be such that |M_t − m| ≤ |m|/4 for t ≥ D₀. For a vertex W let E(W) be the set of the h ≥ D₀ at which F_h(W) does not have the strict sign of m; F_h(W) = 0 counts as wrong.

> **Lemma 5.** For all l ≥ w ≥ 0 and D ≥ D₀, with W = V_w,
>
>   E_{Q_l} ( Σ_{h∈E(W), h≥D} h^δ )^{1/2} ≤ τ(D) := |m|^{−1}·(1+G_s^{1/2})·G_s(D)^{1/2}.

*Proof.* **All expectations are under Q_l.** Let b = l − w. For the split on the path at depth j put r = w−j−1 and g_{r,h} = G(V_j, r+h). As l ≥ j+1, E g_{r,h}² ≤ γ²_{r+h}. By [MS, (2.1)], F_h(W) − M_{w+h} is the sum over the splits on the path of (1_left − π_{r+h})·(±g_{r,h}), and the path goes to the left with probability π_{r+b}. Write it as Z(h) + R(h), where Z(h) has the factors 1_left − π_{r+b}, and R(h) the factors π_{r+b} − π_{r+h}.

*Z.* The terms are orthogonal, so E Z(h)² ≤ ¼Σ_{a≥h}γ_a². Hence E Σ_{h≥D}h^δZ(h)² ≤ ¼Σ_{a≥D}a^{δ+1}γ_a² ≤ ¼G_s(D), because δ+1 = 2s−2 ≤ s.

*R.* By [MS, (2.2)], |π_{r+b} − π_{r+h}| ≤ X_r/8 with X_r = Σ_{i≥0}g_{r,i}. By the triangle inequality in the space with the weights h^δ,

  (Σ_{h≥D}h^δR(h)²)^{1/2} ≤ (1/8)·Σ_r X_r·(Σ_{h≥D}h^δg_{r,h}²)^{1/2}.

The root mean square of X_r is at most T_r. So by Cauchy–Schwarz the expectation of the right side is at most (1/8)Σ_rT_rB_r, with B_r² = Σ_{h≥D}h^δγ²_{r+h}. Now

  Σ_r(1+r)^{2−s}B_r² = Σ_{a≥D}γ_a²·Σ_{r+h=a, h≥D}(1+r)^{2−s}h^δ ≤ Σ_{a≥D}(1+a)^{3−s+δ}γ_a² = G_s(D),

as 3−s+δ = s. With (4.2) and Cauchy–Schwarz, Σ_rT_rB_r ≤ 4·G_s^{1/2}·G_s(D)^{1/2}.

*End.* If h ∈ E(W), then |F_h(W) − M_{w+h}| ≥ 3|m|/4 ≥ |m|/2. So the sum in the lemma is at most (4/m²)Σ_{h≥D}h^δ(Z(h)+R(h))². Its square root has expectation at most (2/|m|)·(½G_s(D)^{1/2} + ½G_s^{1/2}G_s(D)^{1/2}). ∎

### 4.2 The entropy of a type

The *h-type* of a vertex is its word and the first h letters of its column. It determines the h-th image.

> **Lemma 6.** (a) Under (C₂) the type of V_w has entropy at most C under every law Q_l, l ≥ w.
> (b) Under (C) the h-type of V_w has entropy at most e(h) under every law Q_l, l ≥ w, where e(h) = o(√h) as h → ∞ does not depend on w and l.

*Proof.* Let u be the word and y₁y₂… the column of W = V_w. *Decoding.* Describe u and y₁, …, y_{D₀−1}, at a bounded cost. Let h ≥ D₀, and let the letters before y_h be known. The two choices of y_h give complementary words as h-th images [MS, §1.1]. If their bias is not 0, y_h is determined by the answer to the question whether h ∈ E(W). If it is 0, then h ∈ E(W), and one extra bit gives y_h; whether this case holds is known to the decoder. So the set E(W) and at most |E(W)| extra bits determine the whole column. The set E(W) ∩ [1, h] and its extra bits determine the h-type.

(a) Here δ = 1. Let z = Σ_{h∈E(W)}h. By Lemma 5 the mean of √z is at most τ(D₀), so z is finite with probability 1. The number of sets of positive integers with sum z ≥ 1 is at most

  e^{uz}·Π_{i≥1}(1+e^{−ui}) ≤ exp(uz + 1/u), and this is exp(2√z) for u = 1/√z.

Also |E(W)| ≤ √(2z), as the sum of k different positive integers is at least k²/2. So z, the set and the extra bits have a prefix code of length O(1+√z), with bounded expectation.

(b) Here δ = 0. Let k = |E(W) ∩ [1, h]|. Describe k, the set, and the extra bits: this costs at most C·(1 + log(1+h) + k·log(eh/k)), where the last term is 0 for k = 0. Fix D ≥ D₀. If k ≤ 2D, the last term is at most 2D·log(eh). If k > 2D, at least k/2 of the errors are ≥ D, and k·log(eh/k) ≤ 2√(hk). So by Lemma 5 the expectation of the last term is at most 2D·log(eh) + 2√2·τ(D)·√h. Divide by √h, let h → ∞ and then D → ∞. ∎

### 4.3 The length of the block of a uniform site

> **Lemma 7.** For w ≥ 0 and h ≥ 1,
>
>   E_{Q_{w+h}} log⁺( L_h(V_w)/λ^h ) ≤ C + R_h, R_h = (1/32)·Σ_{r≥0}(Σ_{a=r}^{r+h−1}γ_a)².
>
> Under (C₂), R_h ≤ G_2/2. Under (C), R_h = o(√h).

*Proof.* Let q be the law of V_w under Q_{w+h}, and q₀ its law under Q_w. Then

  q(V)/q₀(V) = (L_h(V)/L_0(V))·(A_w/A_{w+h}),

and L_0(V) ≤ 2. By (4.1), log(L_h(V)/λ^h) ≤ log(q(V)/q₀(V)) + C. *We bound the relative entropy of q with respect to q₀, that is, the mean of log(q/q₀) **under Q_{w+h}**.* By the chain rule it is at most the sum over the depths j < w of the mean, under Q_{w+h}, of the relative entropy of a choice with probability π_{r+h}(V_j) with respect to one with probability π_r(V_j), r = w−j−1. (It is equal to this sum, since V_w determines the path.) For two choices with log-odds θ and θ₀ this is at most (θ−θ₀)²/8, since the second derivative of log(1+e^θ) is at most ¼. By the length rule |U_{t+1}| = |U_t|·(3+β(U_t))/2, one expansion changes the log-odds of the left part by log(3+β) − log(3+β′), β and β′ being the biases of the two parts. This is at most G/2. So the relative entropy is at most

  (1/32)·Σ_r E_{Q_{w+h}}(Σ_{a=r}^{r+h−1}G(V_j, a))² ≤ R_h.

Here the gap at the age a < r+h is read at the level j+1+a ≤ w+h−1, which is smaller than the sampling level w+h. **This is why the supremum over all levels l ≥ j+1 is needed.** Finally the mean of the negative part of log(q/q₀) under q is at most 1/e, because t·log(1/t) ≤ 1/e for 0 < t < 1. So the mean of the positive part is at most R_h + 1/e.

*The size of R_h.* Under (C₂) use (4.2) with s = 2. Under (C) let first r ≥ h. By Cauchy–Schwarz these r contribute at most Σ_{r≥h}h·Σ_{a=r}^{r+h−1}γ_a² ≤ h²·Σ_{a≥h}γ_a² ≤ √h·G_{3/2}(h) = o(√h). For r < h only ages below 2h occur. By (4.2) with s = 2 for the sequence cut off at 2h, these r contribute at most 16·Σ_{a<2h}(1+a)²γ_a². For each D this is at most 16·((1+D)^{1/2}·G_{3/2} + (2h)^{1/2}·G_{3/2}(D)), so it is o(√h). ∎

### 4.4 The window

For N < n use H(n, N) ≤ log N, and for n = 1 use H ≤ log 2. Let N ≥ n ≥ 2, and let h ≥ 1 be the least integer with λ^h ≥ n; so h·log λ ≤ log n + log λ. Let S be the least integer ≥ h with A_S ≥ N+n. If S > h, then A_S ≤ 2A_{S−1} < 4N. If S = h, then A_S ≤ Cλ^h ≤ Cλn. So A_S ≤ C·N, and by (4.1) with w = S−h, A_w ≤ C·A_S/λ^h ≤ C·N/n.

The h-th images of the vertices at depth w partition the sites of level S; call them *blocks*. A start x ≥ 1 belongs to the site x+1, and its window lies in the level. The window is determined by the following data.
1. *One bit* for the case x = 0, where the word is fixed.
2. *The h-type of the first block.* Under Q_S = Q_{w+h} this is the h-type of V_w, and by Lemma 6 there is a prefix code whose expected length is at most C under (C₂), and o(√h) under (C). **Change of law:** as in Section 3 we do not condition on x ≥ 1. Each start x ≥ 1 keeps its weight 1/N, against 1/A_S under Q_S, and x = 0 has cost 0. So the mean of a nonnegative cost over the starts is at most A_S/N ≤ C times its mean under Q_S.
3. *The place of the start in the first block*, given the bit and the h-type of this block. Its entropy is at most (1/N)·Σ_{1≤x<N} log L_h(V_w), where V_w belongs to the start x. The total weight is less than 1, so this is at most h·log λ plus (1/N)·Σ_{1≤x<N} log⁺(L_h(V_w)/λ^h). Only the second term is subject to the change of law. By Lemma 7 the sum is at most log n + C·(1+R_h).
4. *The h-types of the following blocks*, in order, until n letters are known. Here use a prefix code for the h-type of V_w under **Q_w**, the law at its own level. Again by Lemma 6 its expected length is at most C, or o(√h). A block is needed as a later block for fewer than n starts. Each vertex V at depth w has Q_w(V) = |V|/A_w ≥ 1/A_w. So the expected length of this part is at most (n/N)·A_w times the expected length under Q_w, and (n/N)·A_w ≤ C.

The decoder knows the lengths of the blocks, so it knows when to stop. Under (C₂) the total is at most log n + C. Under (C) it is at most log n + o(√h), uniformly in N ≥ n, and h = O(log n). ∎

## 5. What is open

- Is H(n, N) − log n unbounded over the pairs n ≤ N? We do not know this even under the hypothesis that K is not morphic.
- Is (C) or (C₂) true for K?
- If H(n, N) ≤ log n + O(1), is K morphic? A sequence of types with infinitely many values and bounded entropy is not excluded by our proofs.

There are no programs in this folder. The only computation behind a result here is the enumeration for [FC, Lemma 2(b)], with its programs in that folder.

## References

- [Be] V. Berthé, *Conditional entropy of some automatic sequences*, J. Phys. A 27 (1994), 7993–8006.
- [BS] M. Baake, B. Sing, *Kolakoski-(3,1) is a (deformed) model set*, Canad. Math. Bull. 47 (2004), 168–190, [arXiv:math/0206098](https://arxiv.org/abs/math/0206098).
- [CE] J. Paglino, *The complexity exponent of the Kolakoski sequence exists*, this repository, [structure/complexity-exponent](../../structure/complexity-exponent/NOTE.md).
- [CF] J. P. Crutchfield, D. P. Feldman, *Regularities unseen, randomness observed: levels of entropy convergence*, [arXiv:cond-mat/0102181](https://arxiv.org/abs/cond-mat/0102181).
- [FC] J. Paglino, *Finite changes in the two-sided smooth shift*, this repository, [structure/finite-changes](../../structure/finite-changes/NOTE.md).
- [MS] J. Paglino, *An average condition on the expansion tree of the Kolakoski sequence under which its 2s have a density*, this repository, [structure/mean-square-gaps](../../structure/mean-square-gaps/NOTE.md).
- [OM] J. Paglino, *One mean letter in every limit law of the Kolakoski sequence, under a condition on cancellation*, this repository, [structure/one-mean](../../structure/one-mean/NOTE.md).
- [OP] J. Paglino, *One path for all future heights: a condition on the expansion tree of the Kolakoski sequence under which its 2s have a density*, this repository, [structure/one-path](../../structure/one-path/NOTE.md).
- [Pa] J.-J. Pansiot, *Complexité des facteurs des mots infinis engendrés par morphismes itérés*, ICALP 1984, Lecture Notes in Computer Science 172, 380–389.
- [PL] J. Paglino, *Parity lock is equivalent to morphicity for the Kolakoski word*, this repository, [structure/parity-lock-morphicity](../../structure/parity-lock-morphicity/NOTE.md).
