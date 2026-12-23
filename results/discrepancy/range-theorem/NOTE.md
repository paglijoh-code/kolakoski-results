# The 1s–2s discrepancy of the Kolakoski sequence is unbounded

**Author:** Johnny Paglino

**Abstract.** Let K = 1,2,2,1,1,2,1,2,2,1,… be the Kolakoski sequence (the sequence over {1,2} that begins with 1 and is its own run-length sequence). Let h(n) = #{i ≤ n : k_i = 2} − #{i ≤ n : k_i = 1}. We prove that h is unbounded: the range W(N) = max_{n≤N} h(n) − min_{n≤N} h(n) satisfies W(N) > log₂log₂N / 6150 for all N ≥ 2. To our knowledge this is the first unconditional growth result for the discrepancy of K; earlier work gives upper bounds on the density of 1s and numerical evidence only. The proof is elementary. It combines the exact identity "run-end position = (3n + h(n))/2", an injective code for positions built from the heights, a counting bound, and an averaging argument over scales. The only external fact needed for the rate is a polynomial bound on the factor complexity of K, which is proved here. Without it the same argument still gives sup|h| = ∞. Version 1.2 adds a computation on all sequences of this kind, not only K: every two-sided sequence over {1,2} whose first 24 sequences of run lengths are also over {1,2} contains a factor in which the numbers of 1s and 2s differ by at least 41.

**Status:** Proved; independently refereed (blind, twice); computations rerun. Version 1.1 (2026-12-22) makes small corrections after an outside review; the theorems and their constants are unchanged. Version 1.2 (2026-12-23) adds Section 9 and changes nothing else. Section 9 is computer-assisted. Its values come from two programs that use different methods and were written by different AI research assistants; the second of these is an AI referee, not blind, who also checked the proof that the method is sound. The first program was rewritten for this release, to use less memory. A blind AI reader then checked the method and both programs, reran them for all values of Section 9, and confirmed the values at r = 33, 34, 40 and 41 with a third program, which also gave explicit periodic sequences of range 34 and 41. The repairs asked for by this reader are entered: one wrong growth factor, one reason in the method, and wording.

**Disclosure:** This result was discovered with AI research tools, directed by the author. The proof was checked by an independent blind AI referee and all computations were rerun.

---

## 0. Notation and statements

- **K.** K = k₁k₂k₃… = 1,2,2,1,1,2,1,2,2,1,… is the Kolakoski sequence: k₁ = 1, the runs of K alternate between the letters 1 and 2 starting with 1, and run number i has length k_i.
- **Height (discrepancy).** For n ≥ 0, h(n) = #{i ≤ n : k_i = 2} − #{i ≤ n : k_i = 1}. So h(0) = 0, |h(n+1) − h(n)| = 1, and **h(n) ≡ n (mod 2)**.
- **Range.** For a finite S ⊂ ℤ≥0, top(S) = max_{t∈S} h(t). The range is W(N) = max_{0≤n≤N} h(n) − min_{0≤n≤N} h(n).
- **Block-end map.** σ(n) = k₁ + … + k_n is the position where run n ends. Since k_i ∈ {1,2}, σ(n) = n + #{i ≤ n : k_i = 2} = **(3n + h(n))/2**.
- **Words and segments.** For integers 0 ≤ a ≤ b, K(a,b] = k_{a+1}…k_b. "The segment [a,b]" means the integers a,…,b, carrying the heights h(a),…,h(b).
- **Ratio.** r = 3/2.

**Theorem 1.** For every integer B ≥ 1, W(N_B) ≥ B+1, where N_B = 2^{4J+6} with J as in §5. Consequently

  W(N) > (log₂log₂N) / 6150 for every N ≥ 2.

In particular sup_n |h(n)| = ∞.

*Scope.* The theorem is about the range of h, i.e. about |h|. It does not say that h is unbounded in each direction, that the density of 1s exists, or that it equals 1/2.

**Theorem A (abstract form).** Let x ∈ {1,2}^ℕ have height h and block-end map σ(n) = Σ_{i≤n} λ(x_i). Assume:
- **(S)** λ : {1,2} → {1,2} is a bijection. Equivalently, σ(n) = (3n + εh(n))/2 with ε = ±1.
- **(E)** Whenever x(a,b] = x(a′,b′] and h(a) = h(a′), also x(σ(a),σ(b)] = x(σ(a′),σ(b′)].

Then W(N) → ∞, in fact W(N) ≥ c·log* N. If moreover **(C)** the factor complexity satisfies p_x(ℓ) ≤ C·ℓ^κ, then W(N) ≥ c(C,κ)·log log N.

K satisfies (S) with ε = +1, (E) by F1 below, and (C) with C = 64, κ = 5 by F4. §6 discusses which hypotheses are essential. (Theorem A is stated in the refereed source as a by-product of the proof; only Theorem 1 is proved in full detail below.)

## 1. Four elementary facts

**F1 (expansion).** For 0 ≤ a ≤ b, the word K(σ(a), σ(b)] consists of runs a+1, …, b of K. Run i has length k_i, and its letter is 1 if i is odd and 2 if i is even.
- So K(σ(a),σ(b)] is a function of the word K(a,b] and of a mod 2.
- Since h(a) ≡ a (mod 2), it is a function of K(a,b] and h(a). This is (E) for K.

**F2 (exact step).** σ(b) − σ(a) = r(b−a) + (h(b) − h(a))/2. In particular, **h(a) = h(a′) implies σ(a′) − σ(a) = r(a′ − a).**

**F3 (length control).**
- (i) For a ≤ b, b − a ≤ σ(b) − σ(a) ≤ 2(b − a). Also σ(0) = 0 and σ is strictly increasing.
- (ii) If |h(σ^i(b)) − h(σ^i(a))| ≤ B for 0 ≤ i < j, then r^j(b−a−B) ≤ σ^j(b) − σ^j(a) ≤ r^j(b−a+B).

*Proof of (ii).* Put D_i = σ^i(b) − σ^i(a). By F2, D_{i+1} = rD_i + e_i with |e_i| ≤ B/2. Hence |D_j − r^jD_0| ≤ (B/2)·Σ_{i<j} r^i = B(r^j − 1) < B·r^j. ∎

**F4 (complexity; used only for the rate).** The number p(ℓ) of distinct length-ℓ factors of K satisfies p(ℓ) ≤ 64ℓ⁵ for ℓ ≥ 1.

*Proof.*
1. **Growth under expansion.** K has no factor 111, so t consecutive letters contain at least ⌊t/3⌋ ≥ (t−2)/3 twos. Their expansion (F1) therefore has length ≥ (4t−2)/3, i.e. t′ − 2 ≥ (4/3)(t − 2). Hence the s-fold expansion of three consecutive letters has length ≥ 2 + (4/3)^s.
2. **The covering word.** Let s = ⌈log_{4/3} ℓ⌉. An occurrence K(n, n+ℓ] has a depth-s ancestor a: position n+1 lies in the s-fold expansion of k_a. The expansion of k_{a+1}k_{a+2}k_{a+3} alone has length ≥ ℓ+2. So the occurrence lies in the s-fold expansion of k_a…k_{a+3}.
3. **Counting.** The factor is determined by:
   - those 4 letters (16 choices);
   - the s parities of the left ends along the way (2^s choices);
   - the offset of n+1 inside the expansion of k_a (≤ 2^s choices).

   So p(ℓ) ≤ 16·4^s ≤ 64·4^{log_{4/3}ℓ} = 64·ℓ^{log_{4/3}4} ≤ 64ℓ⁵, since (4/3)⁵ > 4. ∎

`code/consts.py` checks 16·4^s ≤ 64ℓ⁵ exactly for ℓ ≤ 20000, and checks the growth recursion of step 1.

## 2. The chunk code

Fix integers m ≥ 1 and I ≥ 1. Put L = 3m and T = 2^I, and fix a chunk start c ≥ 0. For c ≤ x < c+T and 0 ≤ j < I define:
- the common window **Λ_j = [σ^j(c), σ^j(c+T+L)]**;
- the individual window **Ω_j(x) = [σ^j(x), σ^j(x+L)]**, which lies inside Λ_j because σ^j is increasing;
- the deficit **δ_j(x) = top(Λ_j) − top(Ω_j(x))**, an integer ≥ 0;
- the code **code(x) = (K(x,x+L]; δ_0(x), …, δ_{I−1}(x))**.

**Lemma 5 (injectivity).** code is injective on {c, …, c+T−1}. No hypothesis on h is needed.

*Proof.* Let x < x′ be in the chunk with code(x) = code(x′). We show by induction on j that:
- (a_j) for j ≤ I−1, the words on Ω_j(x) and Ω_j(x′) coincide;
- (b_j) σ^j(x′) − σ^j(x) = r^j(x′ − x).

**Base case.** (a_0) is part of the code, and (b_0) is trivial.

**Step from j to j+1 (j ≤ I−1).**
1. **Equal tops relative to the start.** By (a_j), top(Ω_j(x)) − h(σ^j x) = top(Ω_j(x′)) − h(σ^j x′). Both equal the maximal prefix sum of the common word, counting the empty prefix.
2. **Equal absolute tops.** Λ_j is common to the chunk and δ_j(x) = δ_j(x′), so top(Ω_j(x)) = top(Ω_j(x′)).
3. **Equal heights.** Steps 1 and 2 give **h(σ^j x) = h(σ^j x′)**.
4. **Conclusion.** F2 now gives (b_{j+1}). For j+1 ≤ I−1, F1 gives (a_{j+1}): the next words are expansions of equal words from equal heights.

**The contradiction.** At j = I, σ^I(x′) − σ^I(x) = (3/2)^I(x′ − x) is an integer. So 2^I divides 3^I(x′−x), hence 2^I divides x′−x. But 0 < x′ − x < 2^I. ∎

**Remark 5′.** The same induction shows more. If x and x′ have the same word and agree on δ_0, …, δ_{J−1}, then 2^J divides x′ − x. So the first level J* at which the deficits differ satisfies **J* ≤ v₂(x′−x)**. (This is what `code/code.c` tests numerically.)

## 3. Counting

**Lemma 6.** Let m ≥ 16 and I = 32⌈log₂m⌉. In every chunk, fewer than T/2 starts have Σ_j δ_j(x) ≤ I/16. Consequently

  Σ_{x=c}^{c+T−1} Σ_{j<I} δ_j(x) > T·I/32.  (2)

*Proof.* A code with total ≤ I/16 consists of a word and a vector of nonnegative integers. Count each.
1. **Words.** By F4, p(3m) ≤ 64·243·m⁵ ≤ m⁹, since m⁴ ≥ 65536 > 15552. And m⁹ ≤ 2^{9I/32}, since m ≤ 2^{⌈log₂m⌉} = 2^{I/32}.
2. **Vectors.** For 0 < z < 1, #{v ∈ ℤ≥0^I : |v| ≤ S} ≤ z^{−S}·Σ_v z^{|v|} = z^{−S}(1−z)^{−I}. With z = 1/16 and S = I/16 this is 2^{I/4}(16/15)^I < 2^{3I/8}, since (16/15)⁸ < 2.
3. **Total.** The number of low-total codes is < 2^{(9/32+3/8)I} = 2^{21I/32} < 2^{I−1} = T/2, using I ≥ 128.

By Lemma 5 the T starts of the chunk have T distinct codes. So fewer than T/2 starts have total ≤ I/16, and more than T/2 have total > I/16. That gives Σ > (T/2)(I/16) = TI/32. ∎

At m = 16, I = 128 the exact count of low-total codes is ≤ 2^{75.6}, against T/2 = 2^{127} (`code/consts.py`). **Lemma 6 uses no bound on h.**

## 4. From aligned starts to all positions

**Definitions.**
- H_b(y) = max{h(t) : t ∈ ℤ≥0, |t−y| ≤ b}.
- F_b(Y) = (1/Y)·Σ_{0≤y<Y} H_b(y).
- If b ≤ b′ then H_b ≤ H_{b′}.

**Lemma 7.** Let B ≥ 1, m ≥ max(16, 2B), I = 32⌈log₂m⌉, T = 2^I, R ≥ T² and M ≥ 4T. Assume W(σ^{I−1}(M)) ≤ B. Then

  Σ_{j<I} [F_R(σ^j M) − F_m(σ^j M)] ≥ I/256.  (3)

*Proof.*
1. **Retained starts.**
   - Use the chunks c_k = kT for 0 ≤ k ≤ ⌊M/T⌋ − 2. Their set of starts X has |X| = (⌊M/T⌋−1)T ≥ M − 2T ≥ M/2.
   - For x ∈ X: x + 3m < x + T ≤ M and c_k + T + L ≤ M. So every Λ_j and every Ω_j(x) lies in [0, σ^j M].
   - By Lemma 6, Σ_{x∈X} Σ_{j<I} δ_j(x) > |X|·I/32 ≥ M·I/64.
2. **Pointwise transfer.** Fix j < I and x ∈ X, and let Y_j(x) = [σ^j(x+m), σ^j(x+2m)) ∩ ℤ. For every y ∈ Y_j(x):
   - **[y−m, y+m] ⊆ Ω_j(x).** By F3(i), σ^j(x+m) − σ^j(x) ≥ m and σ^j(x+3m) − σ^j(x+2m) ≥ m. So H_m(y) ≤ top(Ω_j(x)).
   - **Λ_j ⊆ [y−R, y+R].** We have y ∈ Λ_j, and by F3(i) the length of Λ_j is ≤ 2^j(T+3m) ≤ 2^{I−1}·2T = T² ≤ R. So H_R(y) ≥ top(Λ_j).
   - Hence **G(y) := H_R(y) − H_m(y) ≥ δ_j(x).**
3. **Size.** By F3(ii) (heights in [0, σ^{I−1}M] have range ≤ B), |Y_j(x)| ≥ r^j(m − B) ≥ r^j·m/2.
4. **Multiplicity, for fixed j.**
   - For y ≥ 0 let u be the unique integer with σ^j(u) ≤ y < σ^j(u+1). It exists because σ^j is strictly increasing with σ^j(0) = 0.
   - Then y ∈ Y_j(x) if and only if x + m ≤ u < x + 2m, i.e. x ∈ (u−2m, u−m]. That is at most m values of x.
5. **Location.** Y_j(x) ⊆ [0, σ^j M), because x + 2m ≤ M.
6. **Summing over x.** Put Δ_j = F_R(σ^j M) − F_m(σ^j M) ≥ 0. Then

   (r^j m/2)·Σ_x δ_j(x) ≤ Σ_x |Y_j(x)|·δ_j(x) ≤ Σ_x Σ_{y∈Y_j(x)} G(y) ≤ m·Σ_{y<σ^jM} G(y) = m·σ^j(M)·Δ_j.

   Also σ^j(M) ≤ r^j(M+B) ≤ 2r^jM by F3(ii), since M ≥ B. So **Σ_x δ_j(x) ≤ 4M·Δ_j.**
7. **Summing over j.** 4M·Σ_j Δ_j ≥ M·I/64, which gives (3). ∎

*Why the factor r^j cancels.* Nothing is pushed forward by a sampling measure. Lemma 6 is a statement about every start of a chunk. The level-j deficit δ_j(x) is transferred to the whole middle third Y_j(x) of its window, which has about r^j·m points, and the radii m and R do not depend on j. The multiplicity is at most m for every j, because ancestors are unique. So r^j occurs on both sides of step 6 (in |Y_j(x)| ≥ r^j m/2 and in σ^j(M) ≤ 2r^jM) and cancels. The bounded-range hypothesis is used only for these two sizes, which is legitimate inside a proof by contradiction.

## 5. Scales, common horizons, and the proof of Theorem 1

**Parameters.** Fix B ≥ 1 and put s = 1024B and m₀ = 16(B+1). For 0 ≤ i < s:
- u_i = ⌈log₂ m_i⌉, I_i = 32u_i, T_i = 2^{I_i};
- m_{i+1} = 4T_i² = 2^{2+64u_i}, so u_{i+1} = 64u_i + 2 exactly.

Then:
- J = I_{s−1};
- M₀ = 4m_s = 2^{2J+4} and M_l = σ^l(M₀);
- N_B = 2^{4J+6}.

**Suppose W(N_B) ≤ B.**
1. **Everything is below N_B.** For l ≤ 2J−1, M_l ≤ 2^l·M₀ ≤ 2^{4J+3} by F3(i). Hence M_l + m_s < N_B.
2. **Apply Lemma 7.** For each i < s and k < J, apply Lemma 7 with (m, I, T, R, M) = (m_i, I_i, T_i, m_{i+1}, M_k). Its hypotheses hold:
   - m_i ≥ m₀ ≥ max(16, 2B);
   - R = 4T_i² ≥ T_i²;
   - M_k ≥ M₀ = 4m_s ≥ 4m_{i+1} ≥ 4T_i;
   - σ^{I_i−1}(M_k) = M_{k+I_i−1} ≤ M_{2J−2} < N_B.

   With Δ^{(i)}(Y) = F_{m_{i+1}}(Y) − F_{m_i}(Y) ≥ 0, this gives Σ_{j<I_i} Δ^{(i)}(M_{k+j}) ≥ I_i/256.
3. **Sum over k < J.** Each index l = k+j ≤ 2J−2 occurs at most I_i times, so I_i·Σ_{l<2J} Δ^{(i)}(M_l) ≥ J·I_i/256. That is, Σ_{l<2J} Δ^{(i)}(M_l) ≥ J/256.
4. **Sum over i < s.** The radii are nested, so the sum telescopes: Σ_{l<2J} [F_{m_s}(M_l) − F_{m₀}(M_l)] ≥ s·J/256 = 4BJ.
5. **Contradiction.** Each bracket is at most max_{[0, M_l+m_s]} h − min_{[0, M_l]} h ≤ W(N_B) ≤ B. So the left side is ≤ 2JB < 4BJ.

Hence **W(N_B) ≥ B+1.**

**Rate.**
1. **Bound on N_B.** We have u_{s−1} + 2/63 = 64^{s−1}(u₀ + 2/63) and u₀ ≤ 5 + log₂(B+1). Hence log₂N_B = 128u_{s−1} + 6 ≤ 4·64^s·(u₀+1).
2. **Bound on log₂log₂N_B.** So log₂log₂N_B ≤ 2 + 6s + log₂(6 + log₂(B+1)) ≤ 6150B, using 2 + log₂(6 + log₂(B+1)) ≤ 6B for B ≥ 1.
3. **Large N.** N_B increases with B. For N ≥ N₁ (the value of N_B at B = 1) take the largest B with N_B ≤ N. Then W(N) ≥ B+1 and log₂log₂N < log₂log₂N_{B+1} ≤ 6150(B+1) ≤ 6150·W(N).
4. **Small N.** For 2 ≤ N < N₁, log₂log₂N < 6150 ≤ 6150·W(N), since W(N) ≥ 1.

So W(N) > log₂log₂N / 6150 for all N ≥ 2. ∎

`code/consts.py` reproduces log₂log₂N_B ≈ 6147.3, 12291.6 and 18435.6 for B = 1, 2, 3.

## 6. What the proof uses, and why each hypothesis matters

The proof of Theorem 1 uses exactly the following.

| Property | Where used | K | R* (see below) |
|---|---|---|---|
| (S) block lengths a bijection {1,2}→{1,2}, so σ(n) = (3n ± h(n))/2 | F2: the exact 3/2 step (Lemma 5) and F3(ii) (Lemma 7) | yes (+) | yes (−) |
| h(n) ≡ n (mod 2) | only inside F1 for K, to turn "start parity" into "start height" | yes | yes (any ±1 walk) |
| (E) expansion fixed by (word, starting height) | Lemma 5, step 4 | yes (F1) | **no** |
| nonshrinking, growth ≤ 2, σ strictly increasing | Lemma 7, steps 2 and 4 | yes | yes |
| polynomial complexity (C) | Lemma 6, word count only | yes (F4) | not needed |

Nothing else is used: no recurrence, no frequencies, no gluing, no measure.

- **Without (C).** Use p(3m) ≤ 2^{3m} and I = 5m. Then 2^{3m}·2^{0.3432·I} < 2^{I−1} holds for m ≥ 4. Lemma 7 and §5 go through verbatim with m_{i+1} = 2^{10m_i+2}, and N_B becomes a tower of height about 1024B, so W(N) ≥ c·log* N. Thus **unboundedness of h needs no complexity input at all**; polynomial complexity is only for the log log rate. For general (C, κ) take I = q⌈log₂m⌉ with q = max(2, ⌈κ/0.3⌉) and m ≥ m_*(C, κ); this gives u_{i+1} = 2q·u_i + 2 and again log log N_B = O(B).
- **A non-integer ratio is essential.** The Thue–Morse word over {1,2} (1→12, 2→21) satisfies (E) with λ ≡ 2, so σ(n) = 2n. It has |h| ≤ 1. Lemma 5's last step, "2^I divides x′−x", is then empty.
- **(E) is essential.** R* = (12,2)/(21,1) (a two-state rule: read x_i in state q_i, q₁ = 0, q_{i+1} = q_i ⊕ [x_i = 2], and write 12 or 2 in state 0, 21 or 1 in state 1) satisfies (S), parity and nonshrinking, and has h ∈ [−1, 2]. It fails (E): the state at a is #2(x₁…x_a) mod 2 = ((a + h(a))/2) mod 2, a function of (a mod 4, h(a) mod 4) but not of h(a). The smallest witness is x₁ = x₇ = 1 with h(0) = h(6) = 0, where the expansions 12 and 21 differ. (Numerically: 2,481,092 code collisions for R* at 10⁸ letters, every one at the predicted level.)
- **Scope of the class.** The hypotheses of Theorem A hold for every two-state alternation rule with phase-blind lengths {1,2}: K, the other Kolakoski sequence 2,2,1,1,…, the rule 11,2/22,1, and every "height-driven" rule in which block i is f(x_i, h(i−1) mod k). A numerical sweep of about 22,800 fixed points of such rules found no bounded-looking member, while the two control classes (integer ratio; (S) without (E)) contain bounded members. This is finite evidence, not proof; log log growth is invisible numerically.

## 7. Context and prior work

- **The question.** Brent and Osborn (slides, 2016–2017) define the same discrepancy δ(n) and state that it is open whether δ(n) = o(n); numerics suggest |δ(n)| grows about like √n (computed to about 5·10¹⁷). The OEIS entries A088568 and A294449 treat unboundedness as unproved. Séébold (*Kolakoski revisited*, SSRN 7520340, 2026, Conjecture 2) conjectures that h takes every integer value; the present theorem proves only the weak form sup|h| = ∞ of that conjecture. Chvátal (DIMACS Tech. Rep. 93-84, 1993) observed numerically that over the first 10⁹ terms the discrepancy oscillates over a range of several thousand, and proved the upper density bound 0.50084 for the 1s (and for the 2s).
- **Literature search.** We found no earlier proof or statement of unbounded h, and no unconditional lower bound on |h| or on its range. The search covered the arXiv listing for "Kolakoski" (21 papers, to November 2026), web searches, and full-text reading of the closest papers. It is not exhaustive; a paper that mentions K only in its body could have been missed. Related to the mechanism but not containing the result: A. Della Corte (2021), Lemma 13 and Conjecture 2 on histories of parity; the 2-adic lift for base-3/2 Thue–Morse in arXiv:2602.21895, whose authors state that their technique does not reach K.
- **A contemporaneous preprint.** Two days after the first release of this note (18 December 2026), a preprint of C. Liu and C. Liu appeared [7]. Their Theorem 1 states that for every M there is L such that the starts i with max_{ℓ≤L}|h(i+ℓ)−h(i)| > M have positive lower density. This implies that h is unbounded, and says more than Theorem 1 here about how often large local differences occur; it states no lower bound for W(N) in terms of N. Both works recover positions from heights along the ancestors.

## 8. Files

- `code/consts.py` — exact arithmetic for every numerical constant in F3, F4, Lemma 6, Lemma 7, the §5 recursion and the rate.
- `code/code.c`, `code/seq.h` — numerical test of Lemma 5 and Remark 5′ (injectivity of the code on K).
- `code/avg.c` — numerical test of the pointwise transfer in Lemma 7.
- `code/band_graph.c`, `code/columns.c` — the two programs of Section 9 (added in version 1.2).
- `check.sh` — rebuilds and reruns them on a fast subset and diffs against `expected/`; `check.sh --full` also reruns the large values of Section 9.

The first three programs test the proof's intermediate identities on the actual sequence (0 violations); they are not part of the proof of Theorem 1. The two programs of Section 9 are part of the proof of Proposition 8.

## 9. A computation for all smooth sequences (added in version 1.2; computer-assisted)

Theorem 1 is about K. Here x is any two-sided sequence over {1,2}. Its first derivative Δx is its sequence of run lengths, and so on. The *range* of x is the largest value of |#2(u) − #1(u)| over the factors u of x.

**Proposition 8.** (a) If x, Δx, …, Δ²³x are over {1,2}, then x has range at least 34. (b) If x, Δx, …, Δ²⁴x are over {1,2}, then x has range at least 41, already on every factor of length 2⁵⁴. Both numbers are best possible: there are such x of range 34 in (a) and of range 41 in (b). This concerns sequences with 23 or 24 derivatives over {1,2}. For sequences with more derivatives, and for smooth sequences, larger values are not excluded.

In particular every smooth sequence (all derivatives over {1,2}), and so each of its derivatives, has range at least 41. The same holds for one-sided sequences, since their shifts have two-sided limits and every factor of a limit is a factor of the sequence. For K this is weaker than Theorem 1.

*Method.* Fix r. The sequences x of range at most r are the label sequences of the two-sided paths in a graph A₀ with the states 0, …, r (the height), where 2 goes up by one and 1 goes down by one. Let A_{k+1} have the states (q, c), with q a state of A_k and c a letter, and an edge with label l ∈ {1,2} from (q, c) to (q′, 3−c) whenever A_k can read l letters c from q to q′. A two-sided path of A_k whose labels have only runs of length 1 and 2 can be cut at the ends of its runs, and is then a path of A_{k+1}; conversely each path of A_{k+1} comes from such a path. So, by induction, the label sequences of A_k are the sequences Δᵏx, where x has range at most r and x, …, Δᵏx are over {1,2}. (An infinite run does not have length 1 or 2, so it is excluded with the other forbidden runs.) States on no two-sided path can be removed. *So A_k is empty after this if and only if there is no such x.* If A_k is not empty, it has a two-sided path, and such an x exists.

- `code/band_graph.c` builds these graphs. After each step it also identifies states from which the same labels can be read in the same way (forward bisimulation). This keeps the set of label sequences: a path of the smaller graph can be lifted forward from any state of its first class, and compactness gives a two-sided lift.
- `code/columns.c` works without graphs. Its states are the pairs of a height and a column of k letters, the letters of the current runs in the rows below row k. A letter of row k acts on the columns by a permutation, with a known change, minimum and maximum of the height. States without a successor or a predecessor are removed until nothing changes.

*Results.* The first k for which A_k is empty is, for r = 1, …, 29:

2, 4, 6, 10, 10, 12, 13, 15, 15, 16, 17, 18, 18, 18, 19, 19, 20, 20, 20, 21, 21, 21, 21, 22, 22, 22, 22, 22, 23.

For r = 33 it is 23, and for r = 34 and r = 40 it is 24. For r = 41, A₂₄ is not empty. Both programs give all these values. This proves the Proposition except for the length in (b). For that, take a factor of length 2⁵⁴ of an x as in (b), and suppose that its range is at most 40. It contains the expansions of more than 2²⁴·41 consecutive letters of Δ²⁴x, each of length at most 2²⁴. So one of the at most 2²⁴·41 pairs (column, height) occurs twice, and the piece between them can be repeated for ever. This gives a sequence of range at most 40 against r = 40. ∎

*Least ranges.* The least range of an x for which x, …, Δⁿx are over {1,2} is, for n = 1, …, 24:

1, 2, 2, 3, 3, 4, 4, 4, 4, 6, 6, 7, 8, 8, 10, 11, 12, 15, 17, 20, 24, 29, 34, 41.

In the last five steps of the list it grows by factors between 1.17 and 1.21. This is an observation. Whether these numbers tend to infinity is open; by compactness this is the same as the question whether every smooth sequence has infinite range. We made no search of the literature for this computation.

## References

1. R. P. Brent, J. Osborn, talk slides on the Kolakoski sequence (ANU), 2016–2017: https://maths-people.anu.edu.au/~brent/pd/Kolakoski-UNSW.pdf, https://maths-people.anu.edu.au/~brent/pd/Kolakoski-ACCMCC.pdf, https://maths-people.anu.edu.au/~brent/pd/Brent-NTDU17.pdf (slides; not a journal reference).
2. V. Chvátal, *Notes on the Kolakoski sequence*, DIMACS Technical Report 93-84 (1993). https://archive.dimacs.rutgers.edu/TechnicalReports/abstracts/1993/93-84.html
3. A. Della Corte, *Kolakoski sequence: links between recurrence, symmetry and limit density*, Open J. Discret. Appl. Math. 4 (2021), 29–44; arXiv:2002.08306.
4. P. Séébold, *Kolakoski revisited*, preprint (SSRN 7520340), September 2026.
5. arXiv:2602.21895 (preprint), 2-adic lift for base-3/2 Thue–Morse (cited only as context).
6. OEIS A000002 (Kolakoski sequence), A088568, A294449.
7. C. Liu, C. Liu, *Local discrepancy and divergent interval moments in the classical Kolakoski sequence*, preprint, 20 December 2026, https://hexagonmath.org/pdf/2612.05053.
