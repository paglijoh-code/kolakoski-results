# Exact prefix returns of the Kolakoski word

**Author:** Johnny Paglino

*Version 2 (23 December 2026). New: Theorem 4′ and Section 4.3, a longer scan of cuts, with a larger constant for longer prefixes. All other statements are unchanged. See `CHANGELOG.md`.*

**Abstract.** Let K = 1,2,2,1,1,2,1,2,2,1,… be the Kolakoski sequence (the sequence over {1,2} that begins with 1 and equals its own run-length sequence) and let R(n) be the least positive offset at which the length-n prefix of K occurs again. We give an exact formula for R(n) in terms of iterates of the partial-sum map P(m) = K₁+…+K_m and the parities of P^i(m) (the "staircase theorem"). A scan of the first 7·10⁸ cuts, together with the separate computer-assisted bound P(t) ≥ (7499/5000)t − 184 (Lemma 4.2), then shows R(n) > 1.25·10⁸·n for every n > 99,667. A scan to 9.9·10¹⁰ cuts, done by two separately written programs, gives with the same lemma R(n) > 1.08·10¹⁰·n for every n > 8,622,646. The prefix-return statement "R(n)/n stays bounded along a subsequence" is shown to be equivalent to the existence of an *infinitely regular prefix* in the sense of Della Corte, so our bounds are quantitative evidence for his conjecture that none exists. We also compute the initial critical exponent ice(K) = sup_L L/p(L) = 16/9 (p(L) the least period of the length-L prefix), and prove by exhaustive search an *isolation theorem* for the endpoints of depth-seven diamonds in the tree of phase types.

**Status:** Computer-assisted; independently refereed (blind) for Sections 1–3, the inference of Section 4 from the scan values, and the logic of Section 6; scans and searches rerun. The effective constant 1.25·10⁸ and its corollary (Section 4.2) and the value ice(K) = 16/9 (Section 5) come from a short follow-up whose proofs were checked and whose computations were rerun but which was not separately refereed.
*New in version 2:* the scan of Section 4.3 was done in full by two separately written programs, and they agree. The step from the scan to Theorem 4′ is by hand and short. An independent reader checked it from the definitions, recomputed its numbers with a separate program, and compared the stored outputs of the two scans. The two long scans were not repeated. The constant also uses Lemma 4.2, whose search is done by one program (`code/return_bound.cpp`).

**Disclosure:** This result was discovered with AI research tools, directed by the author. The proof of version 1 was checked by an independent blind AI referee, and all computations of version 1 were rerun. The new parts of version 2 were checked by an independent AI reader; the two long scans were not repeated.

**Prior art.** The values R(n)+1 are tabulated to n = 10,000 in OEIS A022294, without a formula. A. Della Corte (arXiv:2002.08306) defines k-regular and ∞-regular prefixes (Definition 3) and shows that K is recurrent iff it has a k-regular prefix for every k (Lemma 8), and that an ∞-regular prefix w gives the prefixes w^{−nk}w^{−(n−1)k}⋯w^{−k}w for a fixed k and every n (Theorem 1). A bounded return ratio along a subsequence follows at once, since |w^{−nk}| ≤ 2^k·|w^{−(n−1)k}|; the first-return formula, the converse and the quantitative bounds below do not appear there. The value 16/9 for ice(K) does not appear in the literature we know. Known repetition results for K (Lepistö; Carpi) give only squares of bounded period, hence ice(K) ≤ 2.

---

## 0. Notation

K = K₁K₂K₃… = 1221121221221121…, indexed from 1. P(m) = Σ_{i≤m} K_i, F(m) = P(m)+1, H_j = F^j(2) (so H₀,… = 2,4,7,11,18,…, H₂₄ = 66431, H₂₅ = 99667, H₂₆ = 149531), and P^j denotes iteration. For n ≥ 1 let S(n) be the set of positive offsets a ≥ 1 with K_{a+1}…K_{a+n} = K₁…K_n, and R(n) = min S(n) (= ∞ if S(n) is empty). For n ≥ 5 let G(n) = min{m : F(m) ≥ n}. The *column* of a cut m ≥ 0 is C(m) = (P^j(m) mod 2)_{j≥0}, and e(m) = (K_{m+1}, C(m)) is the *type* of the cut m.

**Main results.**

* **Theorem 1 (exact return lemma).** For n ≥ 5, S(n) = P(S(G(n)) ∩ 2ℕ).
* **Theorem 2 (staircase theorem).** On each band H_j < n ≤ H_{j+1}, j ≥ 0 (band 0 is 3 ≤ n ≤ 4), S(n) = {P^{j+1}(m) − 1 : m ∈ A_j} and R(n) = P^{j+1}(a_j) − 1, where A_j = {m > 1 : K_{m+1} = 2 and the first j+1 bits of C(m) are all 1} and a_j = min A_j. Here min ∅ = ∞ and P(∞) = ∞.
* **Theorem 3 (dichotomy).** Either the sequence (a_j) is bounded (equivalently, K has an infinitely regular nonempty prefix) and R(n)/n is bounded, or a_j → ∞ and R(n)/n → ∞ (values ∞ allowed). Intermediate behaviour does not occur.
* **Theorem 4 (computer-assisted).** a₂₅ = 675,612,269 > P^{48}(2) = 556,582,010, hence R(n) + 1 ≥ P^{46}(n) for every n > 99,667, and R(n) > 125,179,746·n for every n > 99,667. Consequently L/p(L) < 1.000000008 for every L ≥ 12,476,289,844,249.
* **Theorem 4′ (computer-assisted).** R(n) ≥ P^{57}(n+3) and R(n) > 10,811,872,312·n for every n > 8,622,646. So liminf R(n)/n > 1.08·10¹⁰, and L/p(L) < 1.0000000001 for every L ≥ 93,226,947,552,200,198. No cut b with 1 ≤ b ≤ 99,012,092,369 has the column 0^∞.
* **Theorem 5.** ice(K) = sup_{L≥1} L/p(L) = 16/9, attained only at L = 16 (prefix 1221121221221121 with least period 9).
* **Theorem 6 (isolation; computer-assisted).** The common endpoint of a depth-seven diamond (defined in Section 6) is not p-periodic for any 1 ≤ p ≤ 23, even up to agreement in d_p + 1 typed bits, with d_p listed in Section 6.

## 1. The exact return lemma

**Lemma 1.1.** If a ≥ 1 and K_{a+1}…K_{a+5} = 12211, then K_a = 2, K_{a+1} = 1, and a = P(b) for some even b ≥ 2.

*Proof.* Suppose K_a = 1. Then K_a…K_{a+5} = 112211. The first 11 is a complete run, because K has no 111; the last 11 is complete because runs have length ≤ 2 (the case a = 1 is checked directly). So three consecutive complete runs 11, 22, 11 have run lengths 2,2,2 read in K, giving 222 in K, impossible. Hence K_a = 2 and K_{a+1} = 1, so a is a run boundary: a = P(b) for some b with run b+1 carrying the symbol 1, i.e. b+1 odd, b even. Also b ≥ 2 since a ≥ 1. ∎

**Proof of Theorem 1.** Take an even b ≥ 2. The word K after position P(b) is the expansion of K_{b+1}K_{b+2}… starting with symbol 1, exactly like the origin. Suppose the run-length words K_{b+1}K_{b+2}… and K₁K₂… agree in exactly m letters. The outputs then agree in P(m) letters; at the (m+1)-st run both start the same symbol, one copy has length 1 and the other length 2, so the next letter also agrees and the letter after it differs. Hence the common prefix length of K after P(b) with K equals P(m)+1 (and the infinite case is the same). So P(b) ∈ S(n) iff P(m)+1 ≥ n iff m ≥ G(n) iff b ∈ S(G(n)). By Lemma 1.1 every a ∈ S(n), n ≥ 5, has the form P(b) with b even, which proves the equality. (G(5) = 3 ≥ 1.) ∎

## 2. The staircase theorem

**Proof of Theorem 2.** *Base band, n = 3,4.* A copy of 122 must be followed by 1, so S(3) = S(4). A copy of 122 at a positive offset starts at the last letter of a 1-run of odd index m immediately before a 2-run of length two (K_{m+1} = 2); its offset is P(m) − 1, and m = 1 is the original occurrence. Bit 0 of C(m) is m mod 2, so this is the case j = 0 of the formula: A₀ is the set of odd m > 1 with K_{m+1} = 2, and the offset is P(m) − 1.

*Induction.* The increasing map G takes band j+1 into band j: F is strictly increasing and F(H_j) = H_{j+1}. By Theorem 1, S(n) = P(S(G(n)) ∩ 2ℕ). If S(G(n)) = {P^{j+1}(m) − 1 : m ∈ A_j}, then P^{j+1}(m) − 1 is even exactly when bit j+1 of C(m) is 1 (the next odd bit). Also K_{P^{j+1}(m)} = 1, being the last letter of the run P^j(m) of odd index... (the run index P^j(m) is odd), so P(P^{j+1}(m) − 1) = P^{j+2}(m) − 1. This is the formula for band j+1. ∎

The first bands are 3–4, 5–7, 8–11, 12–18, 19–28, 29–43, 44–65; the first offsets are 6, 9, 36, 54, 81, 459, 15584 (`code/staircase.py` compares the two ends of the bands with literal occurrences in two million letters).

**Exact jump rule.** If R_j denotes the finite first distance on band j and R_j is even, then R_{j+1} = P(R_j); if R_j is odd, then R_{j+1} > P(R_j) (allowing ∞). (If R_j is even, a_j ∈ A_{j+1}, so a_{j+1} = a_j; if odd, a_{j+1} > a_j and P is strictly increasing.) So infinitely many odd first offsets would prove a_j → ∞.

## 3. The all-one question

A prefix of length b is *infinitely regular* if P^h(b) is even for every h ≥ 0, i.e. C(b) = 0^∞ (Della Corte, Definition 3, specialised to prefixes). Write B_* = (2, 1^∞).

**Proposition 3.1.** The following are equivalent.
1. There is m > 1 with e(m) = B_*.
2. There is b > 0 with C(b) = 0^∞.
3. The first returns are finite and eventually follow one P-orbit: for some fixed a > 1 and all sufficiently large j, the first return distance on band j is P^{j+1}(a) − 1.
4. liminf R(n)/n < ∞.
5. limsup R(n)/n < ∞.

*Proof.* (1 ⇒ 2) Take b = P(m) − 1: the next letter at b is 1 and g₁C(b) = C(P(m)) = 1^∞, where g₁ is the bijection updating a column when a letter 1 is appended, so C(b) = 0^∞. (2 ⇒ 1) A zero column at b gives a zero column at P(b) with next letter 1; advancing one cut gives 1^∞, and expanding once more gives type B_* at P(P(b)+1) > 1.
The sets A_j are nested. If they have a common member, the minima a_j stabilise, giving 3. If not, the minima diverge (∞ allowed). The scale comparison

  P^j(2) ≤ H_j,  H_{j+1} + 3 ≤ P^{j+3}(2)  (3.1)

holds (the second starts at 4+3 = 7 and propagates since any three consecutive letters of K sum to ≥ 4). A bounded a_j ≤ P^s(2) gives, with P(t) ≤ 2t, a uniform bound on R(n)/n, so 3 ⇒ 5 ⇒ 4. If the minima diverge, take k arbitrary; then a_j ≥ P^{k+2}(2) for large j, and (2), (3.1) give R(n)+1 ≥ P^k(n) in all sufficiently late bands; since P(t) ≥ 4t/3 − O(1), liminf R(n)/n ≥ (4/3)^k for every k, so 4 fails. Hence 4 ⇒ 3 and 1 ⇔ 2 ⇔ 3 ⇔ 4 ⇔ 5. ∎

(This is Theorem 3: no density assumption is used.)

## 4. The scan and the bound R(n) > 1.25·10⁸ n

### 4.1 Reduction to a finite scan

`code/anchor.cpp` generates K bit-packed and, for each cut m ≤ 7·10⁸, computes the column bits to depth 26. It reports (see `expected/anchor.log`) the first m with 26 zero column bits (262,641,228), and the first m > 1 with next letter 2 and 26 one column bits: **a₂₅ = 675,612,269** (the entries `firstseed=0 number=0` mean that no further cut with the stated property occurs in the scanned range). The second program `code/cross91.cpp` is an independent scan (checks six literal iterates of P, then uses a 20-bit transport on the cuts and inspects about 8·10⁹ lower letters) and gives the same first values (`expected/cross91.log`); it is not rerun by `check.sh` (long-running; see README). With P^{48}(2) = 556,582,010 < a₂₅:

**Proof of the first part of Theorem 4.** For j ≥ 25, A_j ⊆ A_{25} ⊆ [a₂₅, ∞), so a_j ≥ a₂₅ > P^{48}(2) and R(n)+1 = P^{j+1}(a_j) ≥ P^{j+1}(a₂₅) ≥ P^{j+49}(2) = P^{46}(P^{j+3}(2)) ≥ P^{46}(n), using n ≤ H_{j+1} ≤ P^{j+3}(2) − 3 from (3.1). Band 25 starts at H₂₅ + 1 = 99,668. ∎

This uses only the scanned fact A₂₅ ∩ (1, P^{48}(2)] = ∅. In fact, a refinement is needed for the effective constant: at j = 25, P^{j+3}(2) − H_{j+1} = 167,388 − 149,531 = 17,857, and this difference cannot decrease (among any three consecutive letters there is a 2), so

  R(n) + 1 ≥ P^{46}(n + 17,857)  for every n > H₂₅ = 99,667.  (4.1)


### 4.2 An effective certificate

**Lemma 4.2.** For all t ≥ 0, P(t) ≥ (7499/5000)·t − 184.

*Proof (computer-assisted).* Assign to a letter 1 the weight 2499 and to a letter 2 the weight −2501, so the weight of a length-t prefix is 7499t − 5000P(t). We must show every prefix weight is at most 5000·184 = 920,000. Run expansion through 23 levels is a finite machine with one bit for the next emitted symbol at each level (state zero starts all levels at 1); each input letter generates one bottom tile; at depth zero the table outputs the input letter; to add a level, feed the current symbol once or twice through the shorter table according to the input length, and toggle the phase. The combined weight is the sum. For a concatenation uv its maximum prefix weight (including the empty prefix) is max(B(u), w(u) + B(v)); the second arc's tile has the first arc's tile as a prefix, and we store the larger peak.

Every factor of K passes the following test: repeatedly take run lengths, discarding a singleton at either end, and reject any triple; each retained run is complete in K because a double cannot extend, and its run-length word is again a factor of K. The streaming implementation emits a 2 as soon as a double forms and a 1 when an interior singleton closes, and aborts on register overflow.

From every starting phase (8,388,608 roots) the program `code/return_bound.cpp` searches the input words that pass the test and whose nonempty prefixes all have strictly positive cumulative complete-tile weight. There are 547,812,125 positive nonempty nodes, maximal length 270, none at the cap 768, and maximal cumulative weight 752,253 (`expected/return_bound.log`). To apply the bound to any K input segment, remove a nonempty initial part of nonpositive weight whenever possible; what remains is empty or a searched word, and every suffix used remains a factor, so the same upper bound applies without a positivity requirement. An unfinished output tile adds at most 167,273 (a table maximum). Since 23 expansions of K starting at state zero reproduce K, every prefix weight is at most 752,253 + 167,273 = 919,526 < 920,000. For the integer ranges: no triples at any level gives L′ + 1 ≤ (5/3)(L + 1), so each tile or partial tile has absolute weight ≤ 2501·2·(5/3)^{23} < 2³¹, and full search paths use 64-bit integers. ∎

**Proof of the second part of Theorem 4.** Put g = 7499/5000. Since 400g − 184 ≥ 400, Lemma 4.2 and monotonicity of P give P^{46}(n+400) ≥ g^{46} n + 400 by induction on the number of iterations. With (4.1), R(n) + 1 ≥ g^{46}n + 400, and g^{46} = 125,179,746.04… > 125,179,746. Thus R(n) > 125,179,746·n for n > 99,667.
For the last statement: if the least period of the length-L prefix is p and n = L − p > 0, then p ≥ R(n) and L/p ≤ 1 + n/R(n). For a border n > 99,667 this is < 1 + 1/125,179,746. For a border n ≤ 99,667 and L ≥ 125,179,747·99,667 = 12,476,289,844,249, L/p = L/(L−n) ≤ 1 + n/(L−n) ≤ 1 + 1/125,179,746. If there is no nonempty border, p = L. Since 1/125,179,746 < 8·10⁻⁹, L/p(L) < 1.000000008. ∎

### 4.3 A longer scan

Let J(b) be the number of leading zeros of the column C(b), possibly ∞.

**Scan result (computer-assisted, two programs).**
1. No cut b with 1 ≤ b < 79,161,021,730 has J(b) ≥ 36.
2. J(79,161,021,730) = 40.
3. No other cut b ≤ 99,012,092,369 has J(b) ≥ 36.

The next cut, 99,012,092,370, has at least 40 leading zeros. We do not know its value of J.

*The two programs.* The step from C(b) to C(b+1) over the letter c is C(b+1) = g_c C(b), with g_c as in Section 6. Both programs use this rule with their own tables.
- `code/scan35.cpp` walks from cut 0 and computes 35 digits of the column of every cut up to 901,999,951,872.
- `code/scan34.cpp` computes 34 digits for every cut up to 1,352,539,905,024. Digit i of C(b) is digit i−h of C(P^h(b)). So J(b) ≥ 34+h if and only if b, P(b), …, P^{h−1}(b) are even and J(P^h(b)) ≥ 34. This program works in 73 pieces, which it reaches through tiles of depth 24. The start states of the pieces after the first are guesses, taken from the output of `scan35`. The end state of each piece was then compared with the start state of the next. All agree, so by induction the walk is correct from cut 0 on, whatever the source of the guesses.

Both programs find the same 108,498 cuts up to 901,999,951,872 with J ≥ 23, with the same values of min(J, 34), P(b) and K_b. For cuts with more zeros than a program has digits, the value of J comes from the images: J(b) = J(P(b)) + 1 if b is even. For item 2, `scan35` reads the digit 1 at P⁶(b), and `scan34` reads it at P⁷(b) = 1,352,539,905,024.

**Proof of Theorem 4′.** The last statement is the scan result. For the others let j ≥ 36 and H_j < n ≤ H_{j+1}; since H₃₆ = 8,622,646, this covers all n > 8,622,646. If a_j = ∞, then R(n) = ∞. Otherwise let m = a_j. The first j+1 digits of C(m) are 1. As m is odd, run m has the letter 1, so K_{P(m)} = 1. Put b = P(m) − 1; then b ≥ 1, since m > 1. The column C(P(m)) = g₁C(b) begins with j ones. On the first j digits g₁ is a bijection, and it takes 0^j to 1^j, because C(0) = 0^∞ and C(1) = 1^∞. So C(b) begins with j zeros, and J(b) ≥ 36. By the scan

b ≥ 79,161,021,730 > 72,214,051,912 = P^{60}(2).

So P(m) = b+1 ≥ P^{60}(2)+1. As P is strictly increasing on the integers, Theorem 2 gives

  R(n)+1 = P^{j+1}(m) = P^j(P(m)) ≥ P^{j+60}(2)+1 = P^{57}(P^{j+3}(2))+1.

By (3.1), P^{j+3}(2) ≥ H_{j+1}+3 ≥ n+3. This is the first claim. For the second, the difference P^{j+3}(2) − H_{j+1} is 14,478,573 − 12,933,971 = 1,544,602 at j = 36, and it cannot decrease (see (4.1)). So R(n) ≥ P^{57}(n+400). As in Section 4.2, P^{k}(n+400) ≥ g^{k}n + 400 for every k, with g = 7499/5000. Hence R(n) ≥ g^{57}n + 400, and g^{57} = 10,811,872,312.04….

For L/p(L) put C = 10,811,872,312 and repeat the end of Section 4.2. A border n > 8,622,646 gives L/p(L) ≤ 1 + n/R(n) < 1 + 1/C. A border n ≤ 8,622,646 and L ≥ (C+1)·8,622,646 = 93,226,947,552,200,198 give L/p(L) = 1 + n/(L−n) ≤ 1 + 1/C. And 1/C < 10^{−10}. ∎

All claims of Theorem 4′ except the last use the scan only for the cuts up to P^{60}(2) = 72,214,051,912. Theorem 4 is still needed for 99,667 < n ≤ 8,622,646. By Proposition 3.1, R(n)/n stays bounded along some sequence if and only if some b ≥ 1 has J(b) = ∞. The scan shows that such a b is at least 99,012,092,370. No finite scan can show that there is none.

**Remark (repetitions).** L/p(L) is the exponent of the prefix as a periodic word. If R(n) ≤ Cn for infinitely many n, then the prefixes of length n + R(n) have exponent at least 1 + 1/C. This does not directly give an overlap or a square; the repeated words are at a distance that grows with their length.

## 5. The initial critical exponent

Let p(L) be the least period of the prefix of K of length L (p(L) = L allowed) and ice(K) = sup_{L≥1} L/p(L) (the initial critical exponent in the sense of Gabric–Rampersad–Shallit; the asymptotic version, with limsup, is bounded by Theorems 4 and 4′).

**Proof of Theorem 5.** The first 44 letters give (R(1),…,R(8)) = (3,4,6,6,9,9,9,36). For j = 2, H₃ = 11 and R₂ = 36 ≥ P²(14) = 32. For every j ≥ 2, R_j ≥ P²(H_{j+1} + 3): indeed P(t+3) ≥ P(t) + 4 (K has no 111), so the inequality propagates from band to band: with x = H_{j+1}+3 and H_{j+2} = P(H_{j+1})+1 we get P(x) ≥ P(H_{j+1})+4 = H_{j+2}+3, hence R_{j+1} ≥ P(R_j) ≥ P³(x) ≥ P²(H_{j+2}+3). Also P(t) ≥ (4t − 2)/3 by grouping in threes. Hence R(n) ≥ P²(n+3) ≥ (16n+34)/9 for all n ≥ 8.
If L = n + p with p the least period of the length-L prefix (n = L − p > 0 the border), then p ≥ R(n), so L/p ≤ 1 + n/R(n); for n ≥ 8 this is < 1 + 9/16. For 1 ≤ n ≤ 7, the maximum of 1 + n/R(n) is 1 + 7/9 = 16/9, attained for n = 7, R = 9. The prefix 1221121221221121 has period 9 (`code/proof_checks.py`). So the supremum is 16/9, attained only at L = 16. ∎

## 6. The isolation theorem

*This section needs the tree of phase types. We recall the definitions.* A *type* is a pair e = (a, x) with a ∈ {1,2} a letter and x ∈ {0,1}^ℕ a phase ray; K's cut m has type e(m) = (K_{m+1}, C(m)). For i = 1,2 let g_i(b, y) = (1−b, g_{1+b}^{i} y) on finite prefixes (a permutation of prefixes at each depth), and put v = 1 + x₀. The ordered *children* of (a, x) are (v, σx) and, if a = 2, also (v, g_v σx), σ the shift of rays. In K the children of the type of cut m are exactly the types of the cuts P(m), …, P(m+1) − 1. The flags of children are 1 (singleton), B (first of two), E (last of two). A *history* w is a word over {1,B,E}; z = y·w is the descendant reached from y along w. A type z is *p-periodic* if some history of p flags leads from z back to z (the column need not be periodic). Write E(u) for expansion of a word u; for b ∈ {0,1} let R_b(u) be the expansion of u whose first emitted letter is 1 + b.

A *depth-seven diamond* is a pair of distinct closed histories of the same length h ≥ 7 from a type y that differ only in a cyclic window of seven flags (after rotating their common flags, they split for seven levels and meet at the same type z, the *endpoint*, and then follow the same t = h − 7 flags back to y). Equivalently (by the exact computation of the spelling of a depth-seven tile of type y), there is a tile spelling W of y, positions i < i′ with equal letter a and even gap u = W[i:i′], with a common typed descendant z = (a,q) satisfying g_u(q) = q and y = (a₀, c₀…c₆ ‖ g_p^{-1}q), p = W[0:i], where a₀, c₀,…,c₆ are the root letter and seven phase bits generating W. For a gap u and column q at its start, with u₀ = u, u_{j+1} = R_{q_j}(u_j) and L_j = |u_j|: g_u(q) = q through d bits iff L₀,…,L_{d−1} are all even. A missing-bit calculation shows L_{i+3} ≡ O(V) + q_i L_{i+1}/2 (mod 2) on a surviving branch, where V = R₀(u_i) and O(V) is the sum on odd positions; so the last three input bits at depth d are immaterial.

**Theorem 6.** The endpoint z of a depth-seven diamond is not p-periodic for any 1 ≤ p ≤ 23; more precisely, z cannot agree, on its letter and its first d_p column bits, with any p-periodic type, where for p = 1,…,23 the sufficient depths are

  d_p = 11 13 14 15 16 18 24 24 25 25 28 28 30 33 36 37 37 37 39 44 44 44 45.

Consequently no downward itinerary from a diamond endpoint can begin with a block of d_p + 1 flags having period p; in particular it cannot start with twelve B flags, twelve E flags, twelve 1 flags or fourteen alternating flags of period two.

*Proof (computer-assisted).* `code/isolate.cpp` enumerates the 1,036 distinct gap words of even length with matching endpoints arising from all tiles of depth seven (both letters, all 128 phase prefixes), keeping all placements, and for each gap word extends exactly those columns that pass the fixed test g_u(q) = q, tested at depth d = 1, 2, …. At depth d, for each p it tests whether the p-tile from z (truncated to b ≤ d − p column bits) contains a descendant matching z's own letter and first b column bits; if z agreed through d_p column bits with a p-periodic type, its p-tile would have to contain such a match. If at some depth no column survives, the gap is excluded altogether. `code/stats91.py` takes the maximum sufficient depth over all 1,036 words (including those that die early), which gives the d_p above and a maximal final depth of 45 (`expected/isolate.log`, `expected/stats91.log`). The tests use exact integer states.
For the all-period consequence: each inverse I_f of a child map is total and sends agreement on k typed bits to agreement on k+1. If the itinerary began with N = d_p + 1 flags of period p, z = I_{f₁…f_N}(w) and the p-periodic type z* (the fixed point of I_{f₁}∘…∘I_{f_p}) = I_{f₁…f_N}(ζ_N) would agree on N typed bits, contradicting the above. ∎

This does not exclude diamonds elsewhere in a periodic tile, nor does it say whether the surviving free-phase branches persist forever.

## References

* A. Della Corte, *Kolakoski sequence: links between recurrence, symmetry and limit density*, arXiv:2002.08306 (preprint; v7). Definition 3, Lemma 8, Theorem 1, Conjecture 1. Journal version: Open J. Discrete Appl. Math. 4 (2021), 29–44.
* OEIS A022294, "Least k > 1 such that the first n terms of the Kolakoski sequence A000002 repeat beginning at the k-th term", entry by C. Kimberling, with b-file to n = 10,000: a(n) = R(n) + 1.
* A. Lepistö, *Repetitions in Kolakoski sequence*, in Developments in Language Theory (Turku, 1993), World Scientific, 1994, pp. 130–143; A. Carpi, *On repeated factors in C^∞-words*, Inform. Process. Lett. 52 (1994), 289–294.
* D. Gabric, N. Rampersad, J. Shallit, arXiv:2005.11718 (definition of the initial critical exponent); J. Cassaigne, *On extremal properties of the Fibonacci word*, RAIRO Theor. Inform. Appl. 42 (2008), 701–715, §2.3 (initial vs asymptotic initial critical exponent).
