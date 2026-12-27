# Smooth words over two letters: the growth exponent exists, and over two odd letters it is larger than conjectured

**Author:** Johnny Paglino

**Abstract.** A finite word over {a,b} is smooth if it can be differentiated (run lengths, with a rule for the two end runs) again and again down to the empty word. Let p(n) be the number of smooth words of length n. Cassaigne and Henry (2026), following Sing, conjecture that p(n) has exact order n^ρ, ρ = log(a+b)/log((a+b)/2), over every alphabet {a,b}. We prove three things. (1) For every two-letter alphabet the exponent exists: log p(n)/log n converges to a number 1+d. (2) If a and b are both odd, then p(n) has exact order n^{1+d}, and 1+d > ρ, so the conjecture fails; over {1,3}, where ρ = 2, p(n) ≥ n^{2.0025}/130 for every n ≥ 1. (For {3,5}, the failure was reported earlier by He.) (3) For every alphabet the conjecture is equivalent to the boundedness of one explicit sequence of sums. The number d is defined by a limit; its decimal values given here are numerical only. Over even alphabets the conjecture is a theorem of Cassaigne and Henry. Over mixed alphabets, {1,2} included, it stays open.

**Status.** Proved, using one inequality from a preprint, (1) below. Theorem 1 and its proof are those of version 1 and were checked by two independent referees. Theorems 2 and 3 were each checked by an independent referee on an earlier write-up, and Theorem 4 by another one for the alphabet {1,2}; they found no gap, and the clarifications they asked for are built in. Another referee then checked the present text line by line, including Theorem 4 for every alphabet, found no gap, and asked for small repairs, which are applied. `check.sh` tests identities and inequalities on small cases and computes the tables; no proof depends on it.

**Disclosure.** This result was discovered with AI research tools, directed by the author. The proofs were checked by independent AI referees.

**What this does not say.** p(n) counts all smooth words. Nothing here settles the density of 2s in the Kolakoski sequence K, or whether every smooth word occurs in K.

---

## 1. Definitions and results

Let A = {a,b} with integers 1 ≤ a < b. A is *odd* if a and b are odd, *even* if both are even, *mixed* otherwise. A *run* of a word is a maximal block of equal letters. ε is the empty word and |w| the length of w. All logarithms are natural.

**Finite derivative** [CH, Definition 1.11]. A word w with run lengths p₁, …, p_r is *derivable* if p₂, …, p_{r−1} ∈ A and 1 ≤ p₁, p_r ≤ b. Then D_f(w) = cut(p₁) p₂ ⋯ p_{r−1} cut(p_r), where cut(p) = ε if p ≤ a and cut(p) = b if a < p ≤ b; for one run D_f(w) = cut(p₁), and D_f(ε) = ε.

**Smooth words** [CH, Definition 1.13]. A word is *smooth* if it can be derived infinitely often. Since D_f shortens every nonempty word, this means that it can be derived down to ε. Let p(n) be the number of smooth words of length n (written p_{C_f^∞}(n) in [CH]). By [CH, Theorem 1.30] the smooth words are exactly the factors of the infinite smooth sequences over A.

**Conjecture** [CH, Conjecture 1.19]. Over a binary alphabet A = {a,b}, p(n) = Θ(n^ρ) with ρ = log(a+b)/log((a+b)/2).

Throughout, m = (a+b)/2, c = 2a/(m−1) and **D = log 2/log m**. Then ρ = 1 + D and 2a + c = mc. We write f ≍ g if f/g stays between two positive constants, which may depend on the alphabet.

**Theorem 1 (odd letters, an explicit lower bound).** Let a < b be odd. Put κ₀ = (b−a)²/(4m(b+1)²), θ = m(1+√(1−κ₀²))/2 and t = log 2/log θ. Then t > D, and

p(n) ≥ C·n^{1+t} for every n ≥ 1, with C = 1/(4·(8cm²)^t).

Hence p(n)/n^ρ → ∞, and p(n) is not O(n^ρ). Over {1,3}, where ρ = 2,

p(n) ≥ n^{2.0025}/130 for every n ≥ 1.

For the next statements let E_q(x), for a nonempty word x over A and q ∈ A, be the word with run lengths x₁, x₂, …, x_{|x|} whose first run has letter q. For v = v₁⋯v_k ∈ A^k let L(v) be the length of E_{v_k}⋯E_{v₁}(b), the word obtained from the single letter b by k expansions with the chosen starting letters, and put

M_k(t) = Σ_{v∈A^k} L(v)^t.

This is a sum over all 2^k choices of starting letters, without weights. (L(v) does not depend on v_k, so every length is counted twice.)

**Theorem 2 (every alphabet: the exponent exists).** For every t < 0 the limit F(t) = lim_k (1/k) log M_k(t) exists. With F(0) = log 2, the function F is continuous, convex and strictly increasing on (−∞,0], and F(t) → −∞ as t → −∞. Let d > 0 be the unique number with F(−d) = 0. Then

lim_{n→∞} log p(n)/log n = 1 + d.

Moreover d ≥ D, with equality for even alphabets and strict inequality for odd ones.

**Theorem 3 (odd letters: the sharp order).** Let a < b be odd and let d be as in Theorem 2. Then p(n) ≍ n^{1+d} for n ≥ 1, and d > D.

**Theorem 4 (when the conjectured order holds).** Over every alphabet, the following are equivalent:

- (i) p(n) = Θ(n^ρ), that is, the Conjecture holds for {a,b};
- (ii) the sums M_k(−D), k ≥ 1, are bounded.

If the sums are unbounded, then p(n)/n^ρ → ∞ along all n.

*What is new.* Theorem 1 is version 1 of this note. Theorems 2, 3 and 4 were added in version 2. For the one alphabet {3,5}, the failure of the Conjecture had been reported by He [He] twelve days before this note was first released, with a similar method; see Section 10. Over even alphabets Theorem 2 only restates a theorem of [CH]. Over mixed alphabets it gives the existence of the limit, and whether d = D is open; for {1,2} the bounds of [CH, Corollary 1.38] leave for 1 + d only an interval of length 0.00023 that starts at ρ = 2.70951…, and a preprint of Correia [Co], not peer reviewed, shortens it to 0.00000002. We do not know whether (ii) of Theorem 4 holds for {1,2}. Even d = D would not be enough: the sums could still be unbounded with growth rate zero.

*What is counted.* p(n) counts words, each once. Every probability below is of one kind: k letters of A are chosen independently, each equal to a or b with probability 1/2. This **fair law** is the uniform law on 2^k objects, so it is a way of counting. In two places we also give words an auxiliary weight, a negative power of a length; this is said there, and also where we return to counting. No statement is made about positions in a sequence or about frequencies of words.

**The reason.** Over odd letters the length of a bispecial word is multiplied, from one generation to the next, by about m(1 ± κ) with a fair sign and with κ bounded away from 0, so for large k most words of generation k are shorter than the mean length, about c·m^k, by an exponentially large factor. The exponent ρ is the one that belongs to the mean length, and many short bispecial words force more smooth words. The true exponent 1 + d belongs instead to the mean of the power −d of the length.

**Plan.** Section 2 recalls how the lengths in a binary tree of words determine p(n) up to a constant factor. Sections 3 and 4 prove Theorem 1. Sections 5, 6 and 7 prove Theorems 2, 4 and 3; they use Theorem 1 only for the strict inequality d > D.

## 2. The tree of bispecial words

This section is due to Cassaigne and Henry, who extend work of Weakley over {1,2}.

For a word w and q ∈ A let **P_q(w)** be the word whose run lengths are a, w₁, …, w_{|w|}, a (in this order) and whose last run has letter q. (In [CH, Definition 3.1] the index is the letter at the other end; the pair {P_a(w), P_b(w)} is the same.) For example, over {1,3}, P₁(ε) = 31 and P₁(31) = 311131. Four facts are immediate:

- |P_q(w)| = 2a + Σw, where Σw is the sum of the letters of w. This does not depend on q.
- D_f(P_q(w)) = w, because the two end runs have length a and are cut.
- So P_q(w) determines both q (its last letter) and w.
- P_a(w) and P_b(w) are complementary: exchanging the letters a and b turns one into the other.

Let **T** be the binary tree with root ε in which w has the two children P_a(w) and P_b(w) [CH, Definition 3.9]. By the third fact, generation k of T, written T_k, consists of 2^k different words. For n ≥ 0 let

G(n) = #{w ∈ T : |w| < n} and Π(n) = Σ_{w∈T} max(0, n − |w| − 1) = Σ_{1≤j<n} G(j).

**Proposition** [CH, Proposition 3.12]. Over every alphabet {a,b}, for every n ≥ 0,

1 + n + Π(n) ≤ p(n) ≤ 1 + n + 3Π(n).  (1)

*Where it comes from.* A smooth word w is bispecial if aw, bw, wa, wb are all smooth; it is strong if all four words xwy (x, y ∈ A) are smooth and weak if only two are. By [Ca, Proposition 3.2], p(n+2) − 2p(n+1) + p(n) is the number of strong minus the number of weak bispecial words of length n. The word ε is strong, and P_q preserves strong and weak words [CH, Lemma 3.5], so every vertex of T is strong. If b = a+1 there are no other strong words and no weak words [CH, Lemma 3.8], and two summations from p(0) = 1, p(1) = 2 give p(n) = 1 + n + Π(n). If b > a+1 there are four more trees of the same kind: two of strong words, with roots a^a and b^a, and two of weak words, with roots a^{b−1} and b^{b−1}. Vertices with the same bits correspond. Since a^a is a suffix of a^{b−1}, b^a is a suffix of b^{b−1}, and P_q preserves the relation "is a suffix of", the weak word is at least as long as its strong partner, so the four trees together contribute a nonnegative amount. In the same way ε is a suffix of a^a and of b^a, so each of the two further strong trees contributes at most Π(n), and the weak trees are subtracted. This gives the factor 3.

**From G to p.** G is nondecreasing, so Π(n) ≤ nG(n), and the terms with j ≥ n/2 give Π(n) ≥ ((n−1)/2)·G(⌈n/2⌉). Hence by (1), for every s > 0:

- if log G(n)/log n → s, then log p(n)/log n → 1 + s;
- if G(n) ≍ n^s for large n, then p(n) ≍ n^{1+s} for n ≥ 1;
- if G(n)/n^s → ∞, then p(n)/n^{1+s} → ∞.  (1′)

So everything below is about the lengths of the words in T.

## 3. The length recursion over odd letters

From here on a and b are odd, and δ = (b−a)/2. Let v₁, v₂, … ∈ A and

w₀ = ε, w_k = P_{v_k}(w_{k−1}), ℓ_k = |w_k|, ε_k = +1 if v_k = b and ε_k = −1 if v_k = a.

**Lemma 1.** For every k ≥ 2, ℓ_{k+1} = mℓ_k + 2a − ε_k ε_{k−1} δ² (ℓ_{k−2} + 2).

*Proof.* All ℓ_k are even: ℓ₀ = 0, and ℓ_{k+1} is 2a plus a sum of ℓ_k odd letters. For a word v of even length with letters x₁, x₂, …, x_{|v|} **read from the right**, let S(v) = x₁ − x₂ + x₃ − ⋯ − x_{|v|}. Write q̄ for the letter other than q.

*Step 1: Σ P_q(v) = m·|P_q(v)| − ε(q)·δ·S(v), where ε(b) = 1, ε(a) = −1.* From the right, P_q(v) has the run q^a, then runs of lengths x₁, x₂, …, x_{|v|} with letters q̄, q, q̄, …, q, and then a run q̄^a. So the number of letters q minus the number of letters q̄ is a − x₁ + x₂ − ⋯ + x_{|v|} − a = −S(v). A word with B letters b and A′ letters a has sum m(B+A′) + δ(B−A′), and here B − A′ = −ε(q)S(v).

*Step 2: S(P_q(u)) = (|u|+2)·δ·ε(q) if |u| is even.* Number the |u|+2 runs of P_q(u) from the right by j = 0, 1, …, |u|+1. All of them have odd length. So run j begins, from the right, at a place congruent to j+1 mod 2. In S the letters of one run have alternating signs, and since their number is odd the run contributes its letter once, with the sign of its starting place, which is (−1)^j. Run j has letter q for even j and q̄ for odd j. Hence S(P_q(u)) = ((|u|+2)/2)(q − q̄), and q − q̄ = 2δε(q).

*Step 3.* Since ℓ_{k+1} = 2a + Σw_k and w_k = P_{v_k}(w_{k−1}), Step 1 with v = w_{k−1} gives ℓ_{k+1} = 2a + mℓ_k − ε_kδS(w_{k−1}). As k ≥ 2, w_{k−1} = P_{v_{k−1}}(w_{k−2}), and Step 2 gives S(w_{k−1}) = (ℓ_{k−2}+2)δε_{k−1}. ∎

[CH] find the shortest words of a generation from a matrix whose characteristic polynomial contains the factor X³ − mX² + δ² (compare their Theorem 1.32(iii)); this is Lemma 1 with a constant sign.

## 4. Proof of Theorem 1

*Law.* The only probability used is this: v₁, v₂, … are independent, each equal to a or b with probability 1/2. For fixed k it is the uniform law on the 2^k words of generation k, so an event of probability at least 1/2 about w_k is a statement about at least 2^{k−1} of these words.

**A product form.** Let N_k = ℓ_k + c. Since mc = 2a + c, Lemma 1 becomes

N_{k+1} = m·N_k·(1 − ε_kε_{k−1}κ_k), κ_k = δ²(ℓ_{k−2}+2)/(mN_k), k ≥ 2.  (2)

As noted in §2, ℓ_k does not depend on v_k. So N_k, κ_k and ε_{k−1} are functions of v₁, …, v_{k−1}, and given these bits ε_kε_{k−1} is +1 or −1 with probability 1/2 each.

**Bounds for κ_k.** Both signs occur in (2) with the same N_k and κ_k, and N_{k+1} > 0 for both. So κ_k < 1. Next, ℓ_{j+1} + 2 ≤ 2a + bℓ_j + 2 ≤ (b+1)(ℓ_j+2) for every j. Also c ≤ 2, because m − 1 = (a+b−2)/2 ≥ a when b ≥ a+2. So N_k ≤ ℓ_k + 2 ≤ (b+1)²(ℓ_{k−2}+2), and κ_k ≥ δ²/(m(b+1)²) = κ₀ > 0.

**Square roots.** For 0 ≤ x ≤ 1 we have (½(√(1+x) + √(1−x)))² = ½(1+√(1−x²)), which decreases in x. By (2), for k ≥ 2,

E[√N_{k+1} | v₁, …, v_{k−1}] = √(mN_k)·½(√(1+κ_k) + √(1−κ_k)) ≤ √(θN_k).

N₂ is a constant: ℓ₂ = 2a + a(a+b), so N₂ = 2a + 2am + c = cm². Hence E√N_k ≤ √N₂·θ^{(k−2)/2} for every k ≥ 2.

**Many short words.** By Markov's inequality, √N_k ≤ 2√N₂·θ^{(k−2)/2} with probability at least 1/2. So for every k ≥ 2,

at least 2^{k−1} words w of generation k satisfy |w| + c ≤ 4N₂θ^{k−2}.  (3)

**The exponent.** Since 0 < κ₀ < 1 we have m/2 < θ < m, and m ≥ 2 for distinct odd letters. So θ > 1 and t = log 2/log θ > log 2/log m = ρ − 1.

**Counting.** Let n ≥ 8N₂, and let k ≥ 2 be the largest integer with 8N₂θ^{k−2} ≤ n. Each word w in (3) has |w| < n/2, so n − |w| − 1 > n/2 − 1 ≥ n/4 (note that n ≥ 8N₂ ≥ 4). By (1), p(n) ≥ 2^{k−1}·n/4. By the choice of k, θ^{k−1} > n/(8N₂), so 2^{k−1} = θ^{t(k−1)} > (n/(8N₂))^t. Together p(n) ≥ n^{1+t}/(4(8N₂)^t) = C·n^{1+t}. If 1 ≤ n < 8N₂, then (1) gives p(n) ≥ 1 + n, which is larger than (n/4)(n/(8N₂))^t. This proves the bound for every n ≥ 1, and p(n)/n^ρ ≥ C·n^{1+t−ρ} → ∞.

**The alphabet {1,3}.** Here m = 2, δ = 1, c = 2, N₀, N₁, N₂ = 2, 4, 8, and ℓ_{k−2} + 2 = N_{k−2}. So (2) reads N_{k+1} = 2N_k ± N_{k−2} with independent fair signs. The ratios x_k = N_k/N_{k−1} satisfy x₁ = x₂ = 2 and x_{k+1} = 2 ± 1/(x_kx_{k−1}). If x_k, x_{k−1} ≥ 3/2, then 1/(x_kx_{k−1}) ≤ 4/9 and 14/9 ≤ x_{k+1} ≤ 22/9. By induction 3/2 ≤ x_k ≤ 22/9 for all k, so κ_k = 1/(2x_kx_{k−1}) ≥ 81/968. The argument above therefore holds with θ = 1 + √(1−(81/968)²) < 1.9965, for which t > 1.0025.

*The constant 1/130.* Take n ≥ 64 = 8N₂ and k as before. The words in (3) have |w| ≤ n/2 − 2, so p(n) ≥ 2^{k−1}·n/2 ≥ (n/2)(n/64)^{1.0025}, and 2·64^{1.0025} < 130. For 1 ≤ n < 64, p(n) > n > n^{2.0025}/130, because n^{1.0025} < 130. ∎

**Even letters, for comparison.** If a and b are even, every run of P_q(u) has even length, so S(P_q(u)) = 0 and all words of a generation have the same length [CH, Remark 4.5]. Nothing fluctuates, and the conjecture is true [CH, Corollary 1.33].

## 5. Proof of Theorem 2

In Sections 5 and 6, a < b are arbitrary. For w ∈ T put Y(w) = |w| + c, and let #_b(x) be the number of letters b in x. For t ≤ 0 let S_k(t) = Σ_{w∈T_k} Y(w)^t, a sum over the 2^k words of generation k.

**Sizes.** *If w′ is a child of w in T, then λY(w) ≤ Y(w′) ≤ bY(w), with λ = 1 + 1/(b+1+c).*

*Proof.* Y(w′) = 2a + c + Σw ≤ mc + b|w| ≤ bY(w). For the lower bound, Y(w′) − Y(w) = 2a + (a−1)|w| + (b−a)#_b(w). No run of w is longer than b, so any b+1 consecutive letters of w contain a b, and #_b(w) ≥ max(0, |w|/(b+1) − 1). So the difference is at least 2 + |w|/(b+1) − 1 = (|w|+b+1)/(b+1) ≥ (|w|+c)/(b+1+c). ∎

Since Y(ε) = c, this gives cλ^k ≤ Y(w) ≤ cb^k for w ∈ T_k.

**Step 1: plain expansions of the letter b.** Fix t < 0. For v ∈ A^n let x_v = E_{v_n}⋯E_{v₁}(b), so L(v) = |x_v|.

*(a) For n ≥ 3, #_b(x_v) ≥ σL(v) with σ = 1/(2(b+1)), and L(v) ≥ b+1.* The first word is b equal letters, perhaps none of them b. The second has b ≥ 2 runs, so it has at least b letters and contains both letters. So the third has length at least (b−1) + b ≥ b+1. Lengths do not decrease under expansion, so L(v) ≥ b+1 for n ≥ 3. All runs of x_v have length at most b, so #_b(x_v) ≥ ⌊L(v)/(b+1)⌋ ≥ σL(v).

*(b) Following one letter.* Fix v ∈ A^n and one letter b of x_v. Expand x_v further with u = u₁⋯u_h ∈ A^h. The marked letter becomes a run, the letters of this run become runs, and so on; after h steps it has become a block, of length D(u) say. Before each step the position of the first letter of the block is known from v and the earlier choices. The run that expands this letter has the newly chosen letter if the position is odd and the other letter if it is even. So the map from u to the string u′ of the first letters of the successive blocks is a bijection of A^h: u′_j is u_j or the other letter, as decided by v and u₁, …, u_{j−1}. The last block is E_{u′_h}⋯E_{u′_1}(b). Therefore Σ_{u∈A^h} D(u)^t = M_h(t), for each marked letter separately.

*(c) M_{n+h}(t) ≤ σ^t M_n(t) M_h(t) for n ≥ 3 and h ≥ 0.* Let v ∈ A^n and let D₁(u), …, D_s(u) belong to the s = #_b(x_v) ≥ σL(v) letters b of x_v. Then L(vu) ≥ D₁(u) + ⋯ + D_s(u). As t < 0, x^t is decreasing and convex on (0,∞), so

L(vu)^t ≤ (Σ_i D_i(u))^t ≤ s^{t−1} Σ_i D_i(u)^t.

Summing over u with (b) gives at most s^t M_h(t) ≤ σ^t L(v)^t M_h(t). Now sum over v. No independence of the D_i is used.

*(d) The limit.* Put g_k = log(σ^t M_k(t)). By (c), g_{jn+r} ≤ j·g_n + g_r for n ≥ 3, j ≥ 1 and 0 ≤ r < n. So limsup g_k/k ≤ g_n/n for every n ≥ 3, and lim g_k/k = F(t) exists. It is finite because 1 ≤ L(v) ≤ b^{k+1} for v ∈ A^k.

*Why only the letter b is followed.* If a = 1, a letter 1 can remain a single 1 through all steps, so a sum over the expansions of both letters would never become small.

**Step 2: comparison with the tree.** *There is an h ≥ 1, depending only on the alphabet, such that for all t < 0 and k ≥ 1*

b^{ht}·M_k(t) ≤ S_k(t) ≤ 2M_{k−1}(t) ≤ b^{−t}·M_k(t).  (4)

*The third inequality:* one more expansion multiplies a length by at most b, so M_k(t) ≥ 2b^t M_{k−1}(t).

*The second:* let w = P_{q_k}⋯P_{q₁}(ε). The word P_{q₁}(ε) consists of a copies of the letter other than q₁ and then a copies of q₁, so it contains a letter b. Mark the last b and follow it through the other k−1 steps. In P_q(x) the run that expands the i-th letter of x from the right has the letter q for even i and the other letter for odd i. So, as in (b), for each q₁ the map from q₂⋯q_k to the string of first letters of the successive blocks is a bijection of A^{k−1}. The last block is a factor of w, so Y(w) ≥ L(v) for the corresponding v ∈ A^{k−1}. Summing Y(w)^t ≤ L(v)^t over q₂⋯q_k and then over q₁ gives 2M_{k−1}(t).

*The first:* let B be an integer with B ≥ max(b+1, 2a, c). By (a) the words x_v have at least b+1 letters and contain a b from the third on, so their lengths increase at each step (Σx > |x|), and there is an h ≥ 1 with L(v) ≥ 2B for all v ∈ A^h. Fix such a v and write x_v = f₀g₀ with |f₀|, |g₀| ≥ B. Put z₀ = ε. We claim: if x_v is expanded further with u₁, u₂, …, then after j steps the word is f_j z_j g_j with |f_j|, |g_j| ≥ B and z_j = P_{q_j}⋯P_{q₁}(ε), where (u₁, …, u_j) ↦ (q₁, …, q_j) is a bijection of A^j.

Suppose this holds for j. The next word consists of the runs coming from f_j, those coming from z_j and those coming from g_j. The last run coming from f_j has at least a letters; take its last a letters away from the left part. The first run coming from g_j has at least a letters; take its first a letters away from the right part. The letters alternate from run to run, so these two blocks of a letters, together with the runs coming from z_j between them, form P_q(z_j), where q is the letter of the first run coming from g_j (also if z_j = ε). Given the earlier choices, q is u_{j+1} or the other letter, according to the parity of |f_j| + |z_j|. The left part now has length

|f_j| + (a−1)|f_j| + (b−a)#_b(f_j) − a ≥ |f_j|,

because (a−1)|f_j| ≥ B ≥ 2a if a ≥ 2, and if a = 1 then f_j contains a b (it has at least b+1 letters and no run longer than b) and b − a ≥ 1. The same holds on the right. This proves the claim.

After k steps, L(vu) ≥ |z_k| + 2B ≥ Y(z_k), so Σ_{u∈A^k} L(vu)^t ≤ S_k(t). Summing over the 2^h words v gives M_{h+k}(t) ≤ 2^h S_k(t), and M_{h+k}(t) ≥ 2^h b^{ht} M_k(t) as in the third inequality. ∎

By (4), F(t) = lim_k (1/k) log S_k(t) for every t < 0, and for t = 0 both sides are log 2.

**Step 3: properties of F.** F is convex by Hölder's inequality. For s < t ≤ 0 the size bounds give S_k(t)(cb^k)^{s−t} ≤ S_k(s) ≤ S_k(t)(cλ^k)^{s−t}, so

(t−s) log λ ≤ F(t) − F(s) ≤ (t−s) log b.

So F is continuous and strictly increasing on (−∞,0], and F(t) → −∞ as t → −∞. As F(0) = log 2 > 0, there is exactly one d > 0 with F(−d) = 0.

**Step 4: counting.** Put x = n + c, so that G(n) = #{w ∈ T : Y(w) < x}.

*Upper bound.* Let s > d. Then F(−s) < 0, so C_s = Σ_k S_k(−s) is finite, and G(n) ≤ Σ_{w∈T} (x/Y(w))^s = C_s x^s. So limsup log G(n)/log n ≤ d.

*Lower bound.* Let 0 < s < d be such that F is differentiable at −s. A convex function is differentiable outside a countable set, so s can be taken as close to d as we like. Put α = F′(−s) ≥ log λ > 0. Let 0 < γ < α, and let Ω_k be the set of all w ∈ T_k with |log Y(w) − kα| ≤ kγ. Here we give w the auxiliary weight Y(w)^{−s}. For small η > 0 the total weight of the words of T_k outside Ω_k is at most

e^{−kη(α+γ)} S_k(−s+η) + e^{kη(α−γ)} S_k(−s−η).

The exponential rates of the two terms are F(−s+η) − ηα − ηγ and F(−s−η) + ηα − ηγ. Since F(−s±η) = F(−s) ± ηα + o(η), both are smaller than F(−s) if η is small enough. So for large k the words of Ω_k carry at least half of the weight S_k(−s). Each of them has weight at most e^{−sk(α−γ)}. This brings us back to counting:

#Ω_k ≥ ½S_k(−s)·e^{sk(α−γ)} = exp(k(F(−s) + s(α−γ) + o(1))).

Given n, let k be the largest integer with e^{k(α+γ)} < x. Then all words of Ω_k are counted by G(n), and k = log x/(α+γ) + O(1). So liminf log G(n)/log n ≥ (F(−s) + s(α−γ))/(α+γ). Let γ → 0: the liminf is at least s + F(−s)/α, and this is larger than s because F(−s) > 0. Now let s → d.

So log G(n)/log n → d, and by (1′) log p(n)/log n → 1 + d.

**Step 5: d and D.** *The mean of Y over T_k (the fair law on the k choices) is cm^k* [CH, equation (6)]. For k ≥ 1 the words of T_k come in complementary pairs, so the mean of Σw over T_k is m times the mean of |w|; for k = 0 both are 0. Hence the mean of |w| over T_{k+1} is 2a + m times that over T_k, and 2a + c = mc. By Jensen's inequality S_k(−s) ≥ 2^k(cm^k)^{−s} for s > 0, so F(−s) ≥ log 2 − s log m. Thus F(−D) ≥ 0 and d ≥ D. Over even letters all words of T_k have the same length (end of Section 4), so equality holds. Over odd letters Theorem 1 gives 1 + d ≥ 1 + t > 1 + D. ∎

## 6. Proof of Theorem 4

*Law.* The fair law: v₁, v₂, … are independent, each a or b with probability 1/2, and w₀ = ε, w_k = P_{v_k}(w_{k−1}). So w_k is uniform on T_k. Put Y_k = |w_k| + c and X_k = Y_k/(cm^k).

By Section 2, |w_k| does not depend on v_k; it is a function of v₁, …, v_{k−1}. Let 𝒢_k be the information in v₁, …, v_{k−1} (none for k ≤ 1). Given 𝒢_k with k ≥ 1, the word w_k is one of two complementary words with probability 1/2 each, so E[Y_{k+1} | 𝒢_k] = 2a + c + m|w_k| = mY_k. Also Y₀ = c and Y₁ = mc. So (X_k) is a positive martingale for (𝒢_k) with mean 1. By Jensen, X_k^{−D} is a submartingale, and E X_k^{−D} is nondecreasing in k and at least 1. As m^D = 2,

E X_k^{−D} = 2^{−k}·c^D·m^{kD}·S_k(−D) = c^D·S_k(−D).  (5)

By (4) with t = −D, the numbers E X_k^{−D} are bounded if and only if the sums M_k(−D) are.

*Stopping.* Let n ≥ 1, x = n + c and τ = min{k : Y_k ≥ x}. Whether τ ≤ k is decided by 𝒢_k. By the size bounds, log(x/c)/log b ≤ τ ≤ 1 + log(x/c)/log λ. The strings v₁⋯v_k with Y_k < x are the interior vertices of a finite full binary tree, because Y increases along every path. There are G(n) of them, so the tree has 1 + G(n) leaves. A leaf at depth k is reached with probability 2^{−k}, so

1 + G(n) = E 2^τ = E m^{Dτ} = E (Y_τ/(cX_τ))^D, and x ≤ Y_τ < bx.

(Here leaves of different depths are compared. The fair law gives a leaf at depth k the weight 2^{−k}, and the factor 2^τ turns this back into counting.)

So 1 + G(n) lies between (x/c)^D·E X_τ^{−D} and b^D times this. Since X_k^{−D} is a submartingale and τ is a bounded stopping time,

E X_j^{−D} ≤ E X_τ^{−D} ≤ sup_k E X_k^{−D} for every j ≤ log(x/c)/log b.

If the supremum is finite, then G(n) ≍ n^D for large n and p(n) ≍ n^{1+D} by (1′). If it is infinite, then E X_τ^{−D} → ∞ as n → ∞, because j can be taken larger and larger, so G(n)/n^D → ∞ and p(n)/n^{1+D} → ∞ by (1′). ∎

**Remarks.**

1. For even letters X_k = 1 for all k, and we recover the conjecture [CH, Corollary 1.33]. For odd letters Theorem 1 shows that the sums are unbounded. Since E X_τ^{−D} ≥ 1 in all cases, the argument also gives the lower bound of [CH, Theorem 1.31].
2. For {1,2}, condition (ii) says that Σ_{v∈{1,2}^k} L(v)^{−D} is bounded in k, where L(v) is the length after k expansions of a single 2 and D = log 2/log(3/2) = 1.7095… . The start must be the letter 2. From a single 1 the corresponding sums are never bounded: for each i < k the strings 1^i 2 u with u ∈ {1,2}^{k−i−1} lead through a single 2, so the sum for k is at least M₀(−D) + ⋯ + M_{k−1}(−D), and by (4) and (5) each M_j(−D) is at least c^{−D}/2.

## 7. Proof of Theorem 3

Here a and b are odd and δ = (b−a)/2 ≥ 1, so m = a + δ. The proof contains its own argument for the existence of the rate, so it uses from Section 5 only the name d.

**The recursion with positive terms.** Let v₁, v₂, … ∈ A, w₀ = ε, w_k = P_{v_k}(w_{k−1}) and Z_k = |w_k| + 2. For k ≥ 2 let e_k = 1 if v_k ≠ v_{k−1} and e_k = 0 otherwise. In Lemma 1, ε_kε_{k−1} = 1 − 2e_k, so

Z₀ = 2, Z₁ = 2(a+1), Z₂ = 2(a+1) + 2am, and Z_{j+1} = mZ_j − δ²Z_{j−2} − 2(δ−1) + 2δ²e_jZ_{j−2} for j ≥ 2.  (6)

So Z_k is determined by the *sign word* e₂⋯e_{k−1} of length k−2. Each sign word of length k−2 comes from exactly four strings v₁⋯v_k, since v₁ and v_k are free.

*Growth:* ΛZ_j ≤ Z_{j+1} ≤ bZ_j for j ≥ 0, with Λ = 1 + 1/(b+1). The upper bound follows from 2a + 2 ≤ 2b. For the lower bound, as in Section 5, Z_{j+1} − Z_j ≥ 1 + |w_j|/(b+1) ≥ Z_j/(b+1).

Now choose constants. If a = 1 let r = δ; then r²(m−r) = δ². If a > 1, the function r²(m−r) equals aδ² > δ² at r = δ and 0 at r = m, so we can choose r ∈ (δ,m) with r²(m−r) = δ². In both cases put η = m − r = δ²/r² ∈ (0,1]. Let C₀ = 2(δ−1)/(r−1) if r > 1, and C₀ = 2 if r = 1 (then δ = 1 and A = {1,3}). So 0 ≤ C₀ ≤ 2 and (r−1)C₀ = 2(δ−1). Put

H_j = Z_{j+1} − ηZ_j − rηZ_{j−1} − C₀, j ≥ 1.

By (6), and since η + r = m and r²η = δ²,

H_j − rH_{j−1} = Z_{j+1} − mZ_j + δ²Z_{j−2} + (r−1)C₀ = 2δ²e_jZ_{j−2} for j ≥ 2.  (7)

If a = 1, then η = 1, C₀ = 2 and H₁ = (Z₂ − Z₁) − 2δ − 2 = 2m − 2δ − 2 = 0. If a > 1, then H₁ ≥ 2am − 2δ − 2 > 0, because η ≤ 1 and rη = δ²/r ≤ δ. So H_j ≥ 0 for all j ≥ 1.

**Matrices.** Let V_j = (Z_j, Z_{j−1}, Z_{j−2}, H_{j−1}) for j ≥ 2, 𝐚 = V₂, and let B_e (e = 0, 1) be the nonnegative matrix with

B_e(x, y, z, h) = (ηx + rηy + rh + 2δ²ez, x, y, rh + 2δ²ez).

By (7), V_{j+1} = B_{e_j}V_j + (C₀, 0, 0, 0). For a sign word w = w₁⋯w_l let B_w = B_{w_l}⋯B_{w₁}, let R_w be the sum of the coordinates of B_w𝐚, and let Q_w be the sum of the entries of B_w. Inequalities between vectors are meant coordinate by coordinate.

The first coordinate of B_{e_j}V_j is Z_{j+1} − C₀, so B_{e_j}V_j ≤ V_{j+1} ≤ (1 + C₀/(Z_{j+1} − C₀))·B_{e_j}V_j. As Z_j ≥ 4 for j ≥ 1 and C₀ ≤ 2, we have C₀/(Z_j − C₀) ≤ 4/Z_j ≤ 2Λ^{−j}, so the product of all these factors is at most a constant K. Since the matrices are nonnegative,

B_w𝐚 ≤ V_{l+2} ≤ K·B_w𝐚 along the sign word w of length l.  (8)

All coordinates of V_j are at most Z_j, and the first three are at least b^{−2}Z_j. So R_w ≍ Z_{l+2}, and the first three coordinates of B_w𝐚 are at least a constant times R_w.

*If a > 1, the same is true of the fourth coordinate.* Here η < 1, so r > m − 1 ≥ 3 and 2η/r < 1. Choose a constant N with rZ₁ ≤ NH₁, Z₂ ≤ NH₁ and (1 − 2η/r)N ≥ 1 + C₀/H₁. We show Z_{j+1} ≤ NH_j by induction on j; for j = 1 it is assumed. Let j ≥ 2. By (7), H_j ≥ rH_{j−1}, and H_j ≥ H₁. So Z_j ≤ NH_{j−1} ≤ (N/r)H_j and Z_{j−1} ≤ (N/r)H_{j−1} ≤ (N/r)H_j (for j = 2 by the choice of N, for j ≥ 3 by induction and H_{j−2} ≤ H_{j−1}/r). Hence Z_{j+1} = H_j + ηZ_j + rηZ_{j−1} + C₀, where rηZ_{j−1} ≤ ηNH_{j−1} ≤ (ηN/r)H_j, and so Z_{j+1} ≤ (1 + 2ηN/r + C₀/H₁)H_j ≤ NH_j.

*If a = 1,* no such bound is needed, because the fourth coordinate of 𝐚 is H₁ = 0. So in all cases there is a constant c′ > 0 with B_u𝐚 ≥ c′R_u𝐚 for every sign word u. Apply B_v and add the coordinates: for sign words u, v, with uv meaning first u and then v,

c′R_uR_v ≤ R_{uv} ≤ R_uQ_v, Q_{uv} ≤ Q_uQ_v.  (9)

*The upper bound for R_{uv} is not symmetric.* We cannot replace Q_v by a constant times R_v: over {1,7}, for the word 0^l of l zeros, Q is at least r^l = 3^l, while R grows only like ((1+√13)/2)^l, since H stays 0 and Z_{j+1} = Z_j + 3Z_{j−1} + 2. This is why two sums are needed.

**The two sums.** For s ≥ 0 let U_l(s) = Σ R_w^{−s} over the 2^l sign words of length l. By (9), U_{i+j}(s) ≤ c′^{−s}U_i(s)U_j(s), so lim (1/l) log U_l(s) exists. By (8) and the four strings for each sign word, U_l(s) ≍ S_{l+2}(−s) for fixed s (the quotient of |w| + 2 and |w| + c lies between two positive constants). So the limit is F(−s), and it is 0 exactly for s = d. (Without Section 5: the limit is log 2 at s = 0 and decreases with slopes between −log b and −log Λ, so it has exactly one zero.)

Put U_l = U_l(d) and J_l = Σ Q_w^{−d}, summed over the sign words w of length l. We claim that

U_l ≍ 1 and J_l ≍ 1 for l ≥ 0.  (10)

- *U_l ≥ c₀ for a constant c₀ > 0.* If c′^{−d}U_l < 1 for some l ≥ 1, then submultiplicativity would give a negative rate.
- *J_l ≤ 1.* By (9), J_{i+j} ≥ J_iJ_j, so the rate of J_l is sup_{l≥1} (1/l) log J_l. Let |𝐚| be the sum of the coordinates of 𝐚. As R_w ≤ |𝐚|Q_w, we have J_l ≤ |𝐚|^d U_l, which has rate 0. So J_l ≤ 1 for l ≥ 1, and J₀ = 4^{−d} < 1.
- *U_l is bounded above.* After i zeros the first three coordinates of B_{0^i}𝐚 are at least a constant times Λ^i. One application of B₁ makes all four coordinates that large (the fourth through 2δ²z). So B₁B_{0^i}𝐚 ≥ c₁Λ^i(1,1,1,1), and hence R_{0^i1v} ≥ c₁Λ^iQ_v. Also R_{0^l} ≥ c₁Λ^l, if c₁ > 0 is small enough. Split the sign words of length l by the place of the first 1:

  U_l ≤ c₁^{−d}(Λ^{−ld} + Σ_{0≤i<l} Λ^{−id}J_{l−1−i}).  (11)

  As J ≤ 1, the right side is bounded.
- *J_l is bounded below.* Choose M such that for all l ≥ M the first term of (11) and the terms with i ≥ M together are at most c₀/2. Then for l ≥ M the terms with i < min(M, l) add up to at least c₀/2, so some J_{l−j} with 1 ≤ j ≤ M is at least a constant c₂ > 0 that does not depend on l. So J_l ≥ J_{l−j}J_j ≥ c₂·min_{1≤j≤M}J_j. The finitely many J_l with l < M are positive.

**Counting.** Give each sign word w of length l the auxiliary weight R_w^{−d}; the total weight U_l is ≍ 1. For a word u of length j ≤ l, (9) shows that the words of length l that begin with u have total weight between R_u^{−d}J_{l−j} and c′^{−d}R_u^{−d}U_{l−j}. By (10) and (8) this is ≍ R_u^{−d} ≍ Z_{j+2}^{−d}, uniformly in u and l.

Let n > Z₂. In the binary tree of sign words call u = e₂⋯e_{j+1} a leaf if Z_{j+2} ≥ n + 2 for the first time along u. Since Z increases at each step by a factor between Λ and b, the depth of the leaves is bounded for given n, and n + 2 ≤ Z_{j+2} < b(n+2) at a leaf. For l at least this depth, the leaves divide the sign words of length l into classes of weight ≍ n^{−d}, and the total weight is ≍ 1. So the number of leaves is ≍ n^d. From here on we count without weights.

The interior vertices are the sign words with |w_{j+2}| < n, and there is one fewer of them than there are leaves. Each corresponds to four words of T. Generations 0 and 1 of T add 1 + 2 words. So

G(n) = 3 + 4(#leaves − 1) = 4·#leaves − 1 for n > Z₂.

Hence G(n) ≍ n^d for large n, and p(n) ≍ n^{1+d} by (1′). Finally d > D by Theorem 1. ∎

## 8. Numbers

**Exact counts over {1,3}.** `code/check.py` computes p(n) exactly from the formula with five trees in the proof of [CH, Proposition 3.12] (their equation (5)). For n ≤ 110 it also counts smooth words directly from the definition, and the two agree. The last column is log₄(p(n)/p(n/4)).

| n | p(n) | p(n)/n² | 1+n+Π(n) | p(n)/n^{2.0292} | local exponent |
|---|---|---|---|---|---|
| 2⁴ | 140 | 0.547 | 106 | 0.504 | 1.772 |
| 2⁶ | 2104 | 0.514 | 1606 | 0.455 | 1.955 |
| 2⁸ | 34516 | 0.527 | 26210 | 0.448 | 2.018 |
| 2¹⁰ | 574620 | 0.548 | 435146 | 0.448 | 2.029 |
| 2¹² | 9559768 | 0.570 | 7241454 | 0.447 | 2.028 |
| 2¹⁴ | 159073264 | 0.593 | 120568222 | 0.446 | 2.028 |
| 2¹⁶ | 2648017956 | 0.617 | 2007390426 | 0.446 | 2.029 |
| 2¹⁸ | 44097815100 | 0.642 | 33428479394 | 0.446 | 2.029 |
| 2²⁰ | 734675195172 | 0.668 | 556855426182 | 0.446 | 2.029 |

**The values of d are numerical only.** `code/check2.py` finds the number s at which the sum of Z^{−s} over the sign words of length 17 equals the same sum for length 16. No error bound is proved for these decimals. The column "proved" is the closed formula of Theorem 1, evaluated and rounded down. The column "computed" is explained below the table; over {3,5} it is weaker than the bound of [CH].

| alphabet | ρ | proved: 1+d ≥ | numerical: 1+d ≈ | computed: 1+d < | [CH, Theorem 1.32(iii)]: 1+d ≤ |
|---|---|---|---|---|---|
| {1,3} | 2 | 2.0025 | 2.0292 | 2.11 | 2.441 |
| {1,5} | 1.6309 | 1.6311 | 1.645 | 1.69 | 2 |
| {1,7} | 1.5 | 1.5001 | 1.507 | 1.55 | 1.831 |
| {3,5} | 1.5 | 1.500004 | 1.5001 | 1.53 | 1.506 |

*The computed upper bounds.* The proof of (c) in Section 5 gives more: M_{n+h}(t) ≤ β_n(t)M_h(t) for t < 0 and n ≥ 3, where β_n(t) = Σ_{v∈A^n} #_b(x_v)^t. So if β_n(−s) < 1 for one n ≥ 3, then F(−s) < 0, d < s and p(n) = O(n^{1+s}). For n = 17 the program finds β_n(−s) = 0.870, 0.815, 0.697, 0.652 at s = 1.11, 0.69, 0.55, 0.53 for the four alphabets. The letter counts are exact integers. The powers and sums are in double precision, not in interval arithmetic; the distance from 1 is far larger than the rounding errors. The method works for every alphabet but converges slowly.

## 9. What is not proved

- **The value of d.** It is defined by a limit. Over {1,3} we prove 1 + d ≥ 2.0025; the value 2.0292 is numerical.
- **An asymptotic formula.** Theorem 3 gives the order of p(n). It does not say whether p(n)/n^{1+d} converges.
- **Mixed alphabets.** Whether d = D is open, and by Theorem 4 even d = D would not prove the Conjecture there. The proofs of Lemma 1 and Theorem 3 need all run lengths to be odd.
- **The Kolakoski sequence.** Nothing here settles the density of 2s in K or whether every smooth word occurs in K. All starting letters are free here, and no smooth word is shown to occur in K.
- **Single sequences.** p(n) counts all smooth words together. The theorems do not conflict with the linear complexity of single smooth sequences: over {1,3} every smooth sequence has it [CH2, Corollary 1.39].

## 10. Credits and earlier work

**The earlier result of He (added in version 2.1).** On 10 December 2026 Z. He [He] reported that p(n)/n^{3/2} is unbounded over {3,5}, where ρ = 3/2. So the counterexample over {3,5} to the conjectured order n^{log(a+b)/log((a+b)/2)} (Sing [S], §7; Cassaigne and Henry [CH], Conjecture 1.19) is He's, not ours. The public abstract uses the case {3,5} of the recursion with signs (Lemma 1) and a growing sum of the powers −1/2 of the lengths. We found this work only after version 2 was public. The record is no longer available at Zenodo (27 December 2026), so we have not seen its full text; its abstract is still in the DataCite entry of the DOI, and what is said here comes from an AI referee's reading of it. According to it, He does not claim a larger exponent or an exact order.

**Smooth words.** To our knowledge the following was not stated before this note: that the conjectured order fails over every odd alphabet, the explicit lower bound with a larger exponent in Theorem 1, and Theorems 2, 3 and 4. The searches were short, and some sources could not be opened, among them Sing's 2002 diploma thesis, to which [CH] attribute the conjecture, and Weakley's paper [W].

- **Cassaigne and Henry** prove the lower bound Ω(n^ρ) over every binary alphabet [CH, Theorem 1.31] and the matching upper bound over even alphabets [CH, Corollary 1.33], and they note that the upper bound "remains unproven over odd and mixed alphabets" [CH, Remark 1.34]. The tree T, inequality (1) and the mean length c·m^k − c of generation k [CH, equation (6)] are theirs. They had already stated that over odd alphabets the shortest and the longest words of a generation grow at different rates [CH, Remark 4.7]. The recursion with signs (Lemma 1) and the use of a negative power of the lengths were already in He's work for {3,5}. New here, as far as we know, are the recursion for every odd alphabet, the step from the mean to typical words, and the use of the critical negative power to find the exact exponent. (Over {1,2}, Correia had used the power −2 for an upper bound; see below.) The conjecture is stated again, for every binary alphabet, in [CH2, Conjecture 1.18].
- **Weakley** [W] began the study of bispecial smooth words over {1,2} and proved the conjectured order for all n in certain windows [CH, Theorem 1.23]. Huang and Weakley derived bounds for the exponent over {1,2} from bounds on letter frequencies [CH, Theorem 1.25].
- **An ambiguous remark.** In versions 1 and 2 of [CH], Remark 1.25 names a conjecture on letter frequencies and Conjecture 1.19 and says that "these conjectures fail over odd alphabets". The reason given there concerns letter frequencies only, no exponent is claimed, and in versions 3 and 4 the sentence reads "the conjecture about letter frequencies fails"; later versions replace the remark. Conjecture 1.19 itself has the same scope in all six versions.
- **Dekking and Sing.** Over {1,2} the conjecture is due to Dekking (1981; see [CH, §1.2.4]). Sing [S, §7] states it for a general alphabet {r,s}. The rule for the derivative there differs from D_f only for words that are a single run of length strictly between a and b. Such words are smooth under both rules, so the smooth words are the same. Huang [H, §4] quotes it for letters of different parity and proposes the exponent log(2b−1)/log((a+b)/2) there, on the basis of bounds from an earlier paper [H2]. [CH, §1.2.5] explain that the proofs in [H2] use a different finite derivative and that its general claims are false.
- **A related average.** Over {1,2}, Correia [Co] (preprint, not peer reviewed) averages reciprocal squared lengths over complementary pairs in the tree of strong bispecial words. This gives p(n) = O(n^β) with β − ρ < 0.00000002, and the exact order n^ρ under a condition on letter frequencies: in long smooth words of length n the frequency of 2 is ½ + O((log n)^{−1/2−η}), uniformly, for some η > 0. Theorem 4 has no such hypothesis, but it only restates the conjecture. Odd alphabets are not treated in [Co].

**The tools are known.** Subadditivity, Hölder's inequality, exponential weights, optional stopping, and counting a tree at a length threshold through the zero of a pressure function are standard. We claim only their use here.

- *Powers of norms of matrix products.* Feng and Lau [FL] prove the two-sided Gibbs property for norms of products of positive matrices and every real power (Theorem 1.1), for nonnegative matrices under an irreducibility condition and positive powers (Theorem 3.2), and the existence of the pressure limit for negative powers when the sum of the matrices is irreducible (Proposition 4.4). Feng and Käenmäki [FK] treat positive powers for general matrices. In Section 7 the power is negative, the matrices have zero entries, and for a = 1 one coordinate of the starting vector vanishes. We did not find this case. That negative powers need care is known: Rush [Ru] constructs Gibbs-type measures for negative powers close to 0 under a condition on the matrices, and Mohammadpour and Quas [MQ] give two nonnegative matrices with zero entries for which the equilibrium measure is not unique at any power ≤ −2. Over odd letters the bare existence of the limit in Theorem 2 is close to [FL, Proposition 4.4]. Over mixed letters we know no description of the lengths by finitely many matrices, and Section 5 works with the words directly.
- *Counting products by size.* De Leo [DL, Theorems 1–3] shows, for certain finitely generated matrix semigroups, that the number N(r) of products of norm at most r satisfies log N(r)/log r → s, where s is the zero of the corresponding limit with negative powers. The paper asks when N(r) has exact order r^s [DL, Open Question 1]. For the tree T, Theorem 2 is a statement of the first kind and Theorem 3 one of the second kind; they do not answer his question.
- *Mean and typical growth.* For random Fibonacci sequences, F_{n+1} = |F_n ± F_{n−1}| with fair random signs, the mean grows like 1.2055…^n (Rittaud [R]) and a typical sequence only like 1.1319…^n (Viswanath [V]); see Janvresse, Rittaud and de la Rue [JRR1, JRR2, JRR3] for generalizations. Over {1,3} we meet the similar recursion N_{k+1} = 2N_k ± N_{k−2}.

## References

- [Ca] J. Cassaigne, *Complexité et facteurs spéciaux*, Bull. Belg. Math. Soc. Simon Stevin 4 (1997), doi:10.36045/bbms/1105730624. Proposition 3.2 is quoted as in [CH, Theorem 1.5].
- [CH] J. Cassaigne, R. Henry, *The complexity of smooth words over binary alphabets*, preprint, arXiv:2603.10733v6 (5 November 2026). All numbers refer to version 6 unless another version is named.
- [CH2] J. Cassaigne, R. Henry, *Smooth sequences over two letters of same parity*, preprint, arXiv:2611.38850v2 (1 December 2026).
- [Co] T. Correia, *An upper factor-complexity exponent within 0.00000002 of log(3)/log(3/2) for smooth binary words*, 8 December 2026, doi:10.5281/zenodo.24974212.
- [DL] R. De Leo, *Exponential growth of norms in semigroups of linear automorphisms and Hausdorff dimension of self-projective IFS*, arXiv:1204.0250v1.
- [FK] D.-J. Feng, A. Käenmäki, *Equilibrium states of the pressure function for products of matrices*, arXiv:1009.3129. Abstract and introduction only.
- [FL] D.-J. Feng, K.-S. Lau, *The pressure function for products of non-negative matrices*, arXiv:math/0205028v1.
- [He] Z. He, *Persistent length fluctuations refute the three-halves smooth-word bound*, public record, 10 December 2026, doi:10.5281/zenodo.25034266.
- [H] Y. B. Huang, *Maximal right smooth extension chains*, preprint, arXiv:1012.5617v2.
- [H2] Y. B. Huang, *The complexity of smooth words on 2-letter alphabets*, Theoret. Comput. Sci. 412 (2011), 6327–6339, doi:10.1016/j.tcs.2011.07.002. Not opened; described as in [CH, §1.2.5].
- [JRR1] É. Janvresse, B. Rittaud, T. de la Rue, *How do random Fibonacci sequences grow?*, arXiv:math/0611860.
- [JRR2] É. Janvresse, B. Rittaud, T. de la Rue, *Almost-sure growth rate of generalized random Fibonacci sequences*, arXiv:0804.2378.
- [JRR3] É. Janvresse, B. Rittaud, T. de la Rue, *Growth rate for the expected value of a generalized random Fibonacci sequence*, arXiv:0804.2400.
- [MQ] R. Mohammadpour, A. Quas, *Non-unique equilibrium measures and freezing phase transitions for matrix cocycles for negative t*, arXiv:2507.01148v2. Introduction only.
- [R] B. Rittaud, *On the average growth of random Fibonacci sequences*, J. Integer Seq. 10 (2007), Article 07.2.4.
- [Ru] T. Rush, *On the superadditive pressure for 1-typical, one-step, matrix-cocycle potentials*, arXiv:2308.16694v4. Introduction only.
- [S] B. Sing, *More Kolakoski sequences*, Integers 11B (2011), A14, arXiv:1009.4061v1.
- [V] D. Viswanath, *Random Fibonacci sequences and the number 1.13198824…*, Math. Comp. 69 (2000), 1131–1155.
- [W] W. D. Weakley, *On the number of C^∞-words of each length*, J. Combin. Theory Ser. A 51 (1989), 55–62. Not opened; described as in [CH, §1.2.4].
