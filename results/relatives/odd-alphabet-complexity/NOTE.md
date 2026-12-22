# Over two odd letters there are more smooth words than conjectured

**Author:** Johnny Paglino

**Abstract.** A finite word over {a,b} is smooth if it can be differentiated (run lengths, with a rule for the two end runs) again and again down to the empty word. Let p(n) be the number of smooth words of length n. Cassaigne and Henry (2026), following Sing, conjecture that p(n) has exact order n^ρ, ρ = log(a+b)/log((a+b)/2), over every alphabet {a,b}. We prove that this fails whenever a and b are both odd: p(n) ≥ C·n^{1+t} with an explicit t > ρ−1, so p(n)/n^ρ → ∞. Over {1,3}, where ρ = 2, p(n) ≥ n^{2.0025}/130 for every n ≥ 1. The conjectured lower bound is a theorem of Cassaigne and Henry over every alphabet, and over even alphabets so is the whole conjecture. Over mixed alphabets, {1,2} included, it stays open.

**Status.** Proved, using one published inequality from a preprint, (1) below. Two independent referees, the first on an earlier write-up and the second on this text, checked every step of the proof and found no gap; the repairs they asked for are applied. The first of them proposed the route through (1) used below. `check.sh` tests the length recursion and the counts; the proof does not depend on the computation.

**Disclosure.** This result was discovered with AI research tools, directed by the author. The proof was checked by two independent AI referees.

---

## 1. Definitions and result

Let A = {a,b} with integers 1 ≤ a < b. A is *odd* if a and b are odd, *even* if both are even, *mixed* otherwise. A *run* of a word is a maximal block of equal letters. ε is the empty word and |w| the length of w.

**Finite derivative** [CH, Definition 1.11]. A word w with run lengths p₁, …, p_r is *derivable* if p₂, …, p_{r−1} ∈ A and 1 ≤ p₁, p_r ≤ b. Then D_f(w) = cut(p₁) p₂ ⋯ p_{r−1} cut(p_r), where cut(p) = ε if p ≤ a and cut(p) = b if a < p ≤ b; for one run D_f(w) = cut(p₁), and D_f(ε) = ε.

**Smooth words** [CH, Definition 1.13]. A word is *smooth* if it can be derived infinitely often. Since D_f shortens every nonempty word, this means that it can be derived down to ε. Let p(n) be the number of smooth words of length n (written p_{C_f^∞}(n) in [CH]). By [CH, Theorem 1.30] the smooth words are exactly the factors of the infinite smooth sequences over A.

**Conjecture** [CH, Conjecture 1.19]. Over a binary alphabet A = {a,b}, p(n) = Θ(n^ρ) with ρ = log(a+b)/log((a+b)/2).

Put m = (a+b)/2 and c = 2a/(m−1). Then ρ = 1 + log 2/log m.

**Theorem.** Let a < b be odd. Put κ₀ = (b−a)²/(4m(b+1)²), θ = m(1+√(1−κ₀²))/2 and t = log 2/log θ. Then t > log 2/log((a+b)/2), and

p(n) ≥ C·n^{1+t} for every n ≥ 1, with C = 1/(4·(8cm²)^t).

Hence p(n)/n^ρ → ∞, and p(n) is not O(n^ρ). Over {1,3}, where ρ = 2,

p(n) ≥ n^{2.0025}/130 for every n ≥ 1.

**The reason.** Over odd letters the length of a bispecial word is multiplied, from one generation to the next, by about m(1 ± κ) with a fair sign and with κ bounded away from 0, so for large k most words of generation k are shorter than the mean length, about c·m^k, by an exponentially large factor. The exponent ρ is the one that belongs to the mean length, and many short bispecial words force more smooth words.

## 2. The tree of bispecial words

This section is due to Cassaigne and Henry, who extend work of Weakley over {1,2}.

For a word w and q ∈ A let **P_q(w)** be the word whose run lengths are a, w₁, …, w_{|w|}, a (in this order) and whose last run has letter q. (In [CH, Definition 3.1] the index is the letter at the other end; the pair {P_a(w), P_b(w)} is the same.) For example, over {1,3}, P₁(ε) = 31 and P₁(31) = 311131. Three facts are immediate:

- |P_q(w)| = 2a + Σw, where Σw is the sum of the letters of w. This does not depend on q.
- D_f(P_q(w)) = w, because the two end runs have length a and are cut.
- So P_q(w) determines both q (its last letter) and w.

Let **T** be the binary tree with root ε in which w has the two children P_a(w) and P_b(w) [CH, Definition 3.9]. By the third fact, generation k of T consists of 2^k different words.

**Proposition** [CH, Proposition 3.12, lower half]. Over every alphabet {a,b}, for every n ≥ 0,

p(n) ≥ 1 + n + Σ_{w∈T} max(0, n − |w| − 1).  (1)

*Where it comes from.* A smooth word w is bispecial if aw, bw, wa, wb are all smooth; it is strong if all four words xwy (x, y ∈ A) are smooth and weak if only two are. By [Ca, Proposition 3.2], p(n+2) − 2p(n+1) + p(n) is the number of strong minus the number of weak bispecial words of length n. The word ε is strong, and P_q preserves strong and weak words [CH, Lemma 3.5], so every vertex of T is strong. If b = a+1 there are no other strong words and no weak words [CH, Lemma 3.8], and two summations from p(0) = 1, p(1) = 2 give equality in (1). If b > a+1 there are four more trees of the same kind: two of strong words, with roots a^a and b^a, and two of weak words, with roots a^{b−1} and b^{b−1}. Vertices with the same bits correspond. Since a^a is a suffix of a^{b−1}, b^a is a suffix of b^{b−1}, and P_q preserves the relation "is a suffix of", the weak word is at least as long as its strong partner, so the four trees together contribute a nonnegative amount.

## 3. The length recursion over odd letters

From here on a and b are odd, and δ = (b−a)/2. Let v₁, v₂, … ∈ A and

w₀ = ε, w_k = P_{v_k}(w_{k−1}), ℓ_k = |w_k|, ε_k = +1 if v_k = b and ε_k = −1 if v_k = a.

**Lemma 1.** For every k ≥ 2, ℓ_{k+1} = mℓ_k + 2a − ε_k ε_{k−1} δ² (ℓ_{k−2} + 2).

*Proof.* All ℓ_k are even: ℓ₀ = 0, and ℓ_{k+1} is 2a plus a sum of ℓ_k odd letters. For a word v of even length with letters x₁, x₂, …, x_{|v|} **read from the right**, let S(v) = x₁ − x₂ + x₃ − ⋯ − x_{|v|}. Write q̄ for the letter other than q.

*Step 1: Σ P_q(v) = m·|P_q(v)| − ε(q)·δ·S(v), where ε(b) = 1, ε(a) = −1.* From the right, P_q(v) has the run q^a, then runs of lengths x₁, x₂, …, x_{|v|} with letters q̄, q, q̄, …, q, and then a run q̄^a. So the number of letters q minus the number of letters q̄ is a − x₁ + x₂ − ⋯ + x_{|v|} − a = −S(v). A word with B letters b and A′ letters a has sum m(B+A′) + δ(B−A′), and here B − A′ = −ε(q)S(v).

*Step 2: S(P_q(u)) = (|u|+2)·δ·ε(q) if |u| is even.* Number the |u|+2 runs of P_q(u) from the right by j = 0, 1, …, |u|+1. All of them have odd length. So run j begins, from the right, at a place congruent to j+1 mod 2. In S the letters of one run have alternating signs, and since their number is odd the run contributes its letter once, with the sign of its starting place, which is (−1)^j. Run j has letter q for even j and q̄ for odd j. Hence S(P_q(u)) = ((|u|+2)/2)(q − q̄), and q − q̄ = 2δε(q).

*Step 3.* Since ℓ_{k+1} = 2a + Σw_k and w_k = P_{v_k}(w_{k−1}), Step 1 with v = w_{k−1} gives ℓ_{k+1} = 2a + mℓ_k − ε_kδS(w_{k−1}). As k ≥ 2, w_{k−1} = P_{v_{k−1}}(w_{k−2}), and Step 2 gives S(w_{k−1}) = (ℓ_{k−2}+2)δε_{k−1}. ∎

[CH] find the shortest words of a generation from a matrix whose characteristic polynomial contains the factor X³ − mX² + δ² (compare their Theorem 1.32(iii)); this is Lemma 1 with a constant sign.

## 4. Proof of the Theorem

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

## 5. Exact counts over {1,3}

`code/check.py` computes p(n) exactly from the formula with five trees in the proof of [CH, Proposition 3.12] (their equation (5)). For n ≤ 110 it also counts smooth words directly from the definition, and the two agree. The last column is log₄(p(n)/p(n/4)).

| n | p(n) | p(n)/n² | right side of (1) | local exponent |
|---|---|---|---|---|
| 2⁴ | 140 | 0.547 | 106 | 1.772 |
| 2⁶ | 2104 | 0.514 | 1606 | 1.955 |
| 2⁸ | 34516 | 0.527 | 26210 | 2.018 |
| 2¹⁰ | 574620 | 0.548 | 435146 | 2.029 |
| 2¹² | 9559768 | 0.570 | 7241454 | 2.028 |
| 2¹⁴ | 159073264 | 0.593 | 120568222 | 2.028 |
| 2¹⁶ | 2648017956 | 0.617 | 2007390426 | 2.029 |
| 2¹⁸ | 44097815100 | 0.642 | 33428479394 | 2.029 |
| 2²⁰ | 734675195172 | 0.668 | 556855426182 | 2.029 |

For small n the growth of p(n)/n² is invisible. The table suggests a true exponent near 2.029; this is not proved.

## 6. What is not proved

- **The exact exponent.** θ and t are not sharp. Over {1,3} every limit point of log p(n)/log n lies between 2.0025 and 2.441 (the upper bound is [CH, Theorem 1.32(iii)]); we do not prove that the limit exists. Over {3,5} the proved gain t − (ρ−1) is only about 4·10⁻⁶.
- **Upper bounds.** This note has none.
- **Mixed alphabets.** The proof of Lemma 1 needs all run lengths to be odd. Nothing is said about {1,2}, or about the Kolakoski sequence.
- **Single sequences.** p(n) counts all smooth words together. The Theorem does not conflict with the linear complexity of single smooth sequences: over {1,3} every smooth sequence has it [CH2, Corollary 1.39].

## 7. Credits

To our knowledge it has not been stated before that the conjectured order n^{log(a+b)/log((a+b)/2)} (Sing [S], §7; Cassaigne and Henry [CH], Conjecture 1.19) fails over odd alphabets. The literature search was short, and some sources could not be opened, among them Sing's 2002 diploma thesis, to which [CH] attribute the conjecture.

- **Cassaigne and Henry** prove the lower bound Ω(n^ρ) over every binary alphabet [CH, Theorem 1.31] and the matching upper bound over even alphabets [CH, Corollary 1.33], and they note that the upper bound "remains unproven over odd and mixed alphabets" [CH, Remark 1.34]. The tree T, inequality (1) and the mean length c·m^k − c of generation k [CH, equation (6)] are theirs. They had already stated that over odd alphabets the shortest and the longest words of a generation grow at different rates [CH, Remark 4.7]. New here, as far as we know, are the recursion with signs (Lemma 1) and the step from the mean to typical words. The conjecture is stated again, for every binary alphabet, in [CH2, Conjecture 1.18].
- **An ambiguous remark.** In versions 1 and 2 of [CH], Remark 1.25 names a conjecture on letter frequencies and Conjecture 1.19 and says that "these conjectures fail over odd alphabets". The reason given there concerns letter frequencies only, no exponent is claimed, and in versions 3 and 4 the sentence reads "the conjecture about letter frequencies fails"; later versions replace the remark. Conjecture 1.19 itself has the same scope in all six versions.
- **Dekking and Sing.** Over {1,2} the conjecture is due to Dekking (1981; see [CH, §1.2.4]). Sing [S, §7] states it for a general alphabet {r,s}. The rule for the derivative there differs from D_f only for words that are a single run of length strictly between a and b. Such words are smooth under both rules, so the smooth words are the same. Huang [H, §4] quotes it for letters of different parity and proposes the exponent log(2b−1)/log((a+b)/2) there, on the basis of bounds from an earlier paper [H2]. [CH, §1.2.5] explain that the proofs in [H2] use a different finite derivative and that its general claims are false.
- **The mechanism is known elsewhere.** For random Fibonacci sequences, F_{n+1} = |F_n ± F_{n−1}| with fair random signs, the mean grows like 1.2055…^n (Rittaud [R]) and a typical sequence only like 1.1319…^n (Viswanath [V]); see Janvresse, Rittaud and de la Rue [JRR1, JRR2, JRR3] for generalizations. Over {1,3} we meet the similar recursion N_{k+1} = 2N_k ± N_{k−2}.
- **A related average.** Over {1,2}, Correia [Co] (preprint, not peer reviewed) averages reciprocal squared lengths over complementary pairs in the tree of strong bispecial words. This gives an upper bound for p(n) over {1,2}; odd alphabets are not treated.

## References

- [Ca] J. Cassaigne, *Complexité et facteurs spéciaux*, Bull. Belg. Math. Soc. Simon Stevin 4 (1997), doi:10.36045/bbms/1105730624. Proposition 3.2 is quoted as in [CH, Theorem 1.5].
- [CH] J. Cassaigne, R. Henry, *The complexity of smooth words over binary alphabets*, preprint, arXiv:2603.10733v6 (5 November 2026). All numbers refer to version 6 unless another version is named.
- [CH2] J. Cassaigne, R. Henry, *Smooth sequences over two letters of same parity*, preprint, arXiv:2611.38850v2 (1 December 2026).
- [Co] T. Correia, *An upper factor-complexity exponent within 0.00000002 of log(3)/log(3/2) for smooth binary words*, 8 December 2026, doi:10.5281/zenodo.24974212.
- [H] Y. B. Huang, *Maximal right smooth extension chains*, preprint, arXiv:1012.5617v2.
- [H2] Y. B. Huang, *The complexity of smooth words on 2-letter alphabets*, Theoret. Comput. Sci. 412 (2011), 6327–6339, doi:10.1016/j.tcs.2011.07.002. Not opened; described as in [CH, §1.2.5].
- [JRR1] É. Janvresse, B. Rittaud, T. de la Rue, *How do random Fibonacci sequences grow?*, arXiv:math/0611860.
- [JRR2] É. Janvresse, B. Rittaud, T. de la Rue, *Almost-sure growth rate of generalized random Fibonacci sequences*, arXiv:0804.2378.
- [JRR3] É. Janvresse, B. Rittaud, T. de la Rue, *Growth rate for the expected value of a generalized random Fibonacci sequence*, arXiv:0804.2400.
- [R] B. Rittaud, *On the average growth of random Fibonacci sequences*, J. Integer Seq. 10 (2007), Article 07.2.4.
- [S] B. Sing, *More Kolakoski sequences*, Integers 11B (2011), A14, arXiv:1009.4061v1.
- [V] D. Viswanath, *Random Fibonacci sequences and the number 1.13198824…*, Math. Comp. 69 (2000), 1131–1155.
