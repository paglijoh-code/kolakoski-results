# Balance along one tower of the Kolakoski recursion: every ray, a generic ray, almost every ray

**Author:** Johnny Paglino

**Abstract.** Start from the letter 2 and expand run lengths again and again, choosing the first colour of each row by one infinite bit string, the *ray* b. The rows are the words W_r(2;b). The Kolakoski sequence K without its first letter is the tower of the constant ray 111…. Keane's conjecture says that long prefixes on this one tower are balanced (as many 1s as 2s, asymptotically). We study the same question for other single rays. (1) If the full rows are balanced on every fixed ray, then the longest and the shortest n-fold expansions of a 2 grow at the same exponential rate 3/2; each extreme rate is realised by a single ray, with a one-sided bound at every height (Theorem 1). (2) Suppose every letter 2 reaches every finite phase type among its descendants, and the ratios shortest/longest have a divergent sum. Then a residual set of rays realises every ergodic law of the smooth hull along subsequences of rows, so balance on every fixed ray and uniform balance of smooth words are equivalent (Theorem 2). (3) For almost every ray, under the law that weights a ray by the length of its rows, the largest centred partial sum over the prefixes of a row, divided by the length of the row, tends to 0. So for each fixed α > 0 the bias of every prefix of length at least α times the row approaches the bias of the whole row, uniformly over these prefixes (Theorem 4). The upper and lower limits of the row bias are then two constants ±a_* (Theorem 5). We list what is known about a_* and prove that a_* > 0 over the alphabet {1, 3}, where the prefix statement also holds (Theorem 6, Proposition 7). (4) If the two extreme rates agree, Keane's conjecture is equivalent to the prefix statement on K's own rows (Proposition 8).

**Status.** Version 1.1. Nothing here proves Keane's conjecture or Dekking's conjecture. The almost-sure statements say nothing about K: its ray has mass zero (§1.4). Theorem 2 is conditional. The proofs of Theorems 1, 2, 4 and 5 were checked by independent blind referees, one for Theorems 1 and 2 and one for Theorems 4 and 5; they found no wrong step and no gap. Corollary 3, some relations in Theorem 6 and the converse half of Proposition 8 were supplied by those referees in their reports. A third independent referee checked them, together with Proposition 7 and its proof, the converse in §1.2, the second part of Theorem 6(b) and the limit after (12), and found no wrong step. That referee proposed changes of wording and the short argument for e_r → 0 over {1, 3} at the end of §6; these were adopted and have not been refereed again. The program checks finite cases; no proof step depends on it.

**Disclosure.** This result was discovered with AI research tools, directed by the author. The proofs were checked by independent blind AI referees and all computations were rerun.

**Prior art (short version).**
- *Theorem 1.* That an extreme growth rate is reached by one trajectory with a bound at every step is a standard compactness fact; for products of matrices such trajectories are called strongly extremal [Mo, §2], [HMS]. The rates are treated in [DZ, §10]. The consequence for balance on fixed rays appears to be new.
- *Theorem 2.* The tools are standard (Baire category, a conditional Borel–Cantelli argument, Birkhoff's theorem). We did not find the statement.
- *Theorems 4 and 5.* We did not find them. Gohlke and Spindeler [GS, Proposition 4.3] prove almost-sure word frequencies for whole inflation words of random substitutions; there the letters are substituted independently, here one ray governs every site of every row. Boisson, Jamet and Marcovici [BJM, Theorem 2] prove an almost-sure density for K-like sequences with independent random run colours; this is another model. Yu [Yu] keeps finitely many runs of K and then changes each prescribed run length, independently, with a probability p_j → 0 that is not too small; almost surely every word then has a rational frequency, and the density of 1s is 1/2. There new randomness enters at every run, and the word reads itself with errors (of density zero). Here every row is read without error, and one random bit is drawn per row, not per run. Neither result implies the other. Two related preprints by the same author, [Yu2] and [Yu3], also treat sparse independent errors; we have not read them.
- *Theorem 6.* Standard martingale and entropy arguments. Part of it restates published facts from [DZ, §§10–11].
- *{1, 3}.* That letter frequencies differ from 1/2 and vary over {1, 3} is known [BS], [JMPR], [CH2]. Only the constant a_* there is ours.
- The search was made on 22 December 2026 with a general web search engine and arXiv. No MathSciNet or zbMATH search was made.

---

## 1. Setting

### 1.1 Towers

Words are over {1, 2}; |w| is the length, ω(w) = #2 − #1, and d(w) = ω(w)/|w| is the *bias*. Put q = 3/2. For a word w and a bit β let E_{1+β}(w) be the word whose runs have lengths w₁, w₂, … and alternate in colour, the first run having the letter 1 + β. For a letter a and bits b = b₁b₂… put

  W₀(a;b) = a,  W_n(a;b) = E_{1+b_n}(W_{n−1}(a;b)).

The pair t = (a;b) is a *type*, b is its *ray*, and W_n is its row n (its height or date is n). A type with letter 2 is a *double*. The first run of row 1 has the letter 1 + b₁, so all children of a are copies of 1 + b₁. Write L_n(t) = |W_n(t)|, which depends on a, b₁, …, b_{n−1} only, and d_n(t) = d(W_n(t)). Let m_n and M_n be the smallest and the largest value of L_n(2;b).

*Descendants.* For c ∈ {1, 2} let g_c(b₁, u) = (1 − b₁, g_{1+b₁}^c(u)), with the empty string fixed. This is the change of phases when one letter c is crossed: if the letter at position p of row j of (a;b) is c, its descendants form the tower of the type (c; b′), b′ = g_{w_p} ∘ ⋯ ∘ g_{w_1}(b_{j+1}b_{j+2}…), where w₁…w_p are the letters before it [DZ, §0.3]. Each g_c is *triangular*: bit k of the image is bit k of the argument plus a function of the earlier bits (mod 2). So g_c is a bijection on strings of each length and on infinite strings. Hence, once b₁, …, b_j and a position in row j are given, any ray whatever can be prescribed for that site, by exactly one choice of b_{j+1}, b_{j+2}, …. In row 0 → 1 the children of a double have rays b₂b₃… and g_{1+b₁}(b₂b₃…).

*Smooth words.* X is the smooth hull: all two-sided sequences whose finite factors are smooth (all iterated run-length words stay over {1, 2}) [DZ, §0.1]. Every row W_n(a;b) is smooth, and every smooth word is a factor of a row [DZ, Lemma 0.3]. S is the shift; an *invariant law* is an S-invariant probability on X, and b(μ) is its mean letter.

*Three conjectures that must be kept apart.* **(Keane)** the letter 2 has frequency 1/2 in K. **(Dek)** every smooth word is a factor of K. **(UE)** X is uniquely ergodic. Dekking stated the last two [De]. (UE) implies (Dek) and (Keane); no other implication among the three is known to us.

### 1.2 Balance statements

- **(FR)** full rows: d_n(2;b) → 0 as n → ∞, for every fixed ray b.
- **(LP)** long prefixes: for every fixed ray b and every α ∈ (0, 1], max |d(J)| over the prefixes J of W_n(2;b) with |J| ≥ αL_n(2;b) tends to 0 as n → ∞.
- **(UB)** uniform balance: |d(w)| → 0 as |w| → ∞, uniformly over smooth words w. Equivalently b(μ) = 3/2 for every invariant law μ. (An unbalanced sequence of long smooth words has an unbalanced invariant limit law; conversely use Birkhoff's theorem.) This is a published conjecture [CH, Remark 1.37].

Clearly (UB) ⟹ (LP) ⟹ (FR). In (FR) and (LP) the ray is fixed before n → ∞. If the ray may change with n, (FR) becomes a statement about all rows at once and is equivalent to (UB). Precisely: (UB) holds if and only if max_b |d_n(2;b)| → 0 as n → ∞. The forward direction follows from (2). Conversely, if (UB) fails, some ergodic law μ has b(μ) ≠ 3/2. By Steps 1, 2 and 4 of §3, which use neither hypothesis of Theorem 2 up to the bound on k_h, there are arbitrarily high rows of doubles whose letter frequencies are close to those of μ. (This converse was left out of [DZ, Proposition 10.2] because the proof proposed there had a gap.) (LP) implies (Keane), because K without its first letter is one tower (§6).

### 1.3 Elementary growth

Since the letters of W_n sum to L_{n+1} = (3L_n + ω(W_n))/2,

  L_{n+1}/L_n = q + d_n/2 ∈ [1, 2].  (1)

- *Lower growth.* Rows n ≥ 1 consist of runs of length at most 2, so three consecutive letters contain a 2, and a row of length l ≥ 3 has at least ⌊l/3⌋ ≥ l/5 letters 2. L₂(2;b) ∈ {2, 4}; if it is 2 the second row is 12 or 21. So m₃ ≥ 3, and

  m_n ≥ 3(6/5)^{n−3} (n ≥ 3).  (2)

- *Composition.* Row k + h expands row k, so M_{k+h} ≤ M_kM_h and m_{k+h} ≥ (m_k/5)·m_h for k ≥ 3.  (3)
  Here a letter 1 is harmless: it stays a single letter until it first becomes a 2 and then restarts there, so 1 ≤ L_n(1;b) ≤ M_n.
- *Complementary colours.* For n ≥ 1, changing b_n exchanges the letters of W_n. It keeps L_n and reverses ω, so the two values of L_{n+1} add up to 3L_n. Hence

  m_{n+1} ≤ q·m_n, M_{n+1} ≥ q·M_n (n ≥ 1), and m_n/M_n is nonincreasing for n ≥ 1.  (4)

By (3) and Fekete's lemma the limits λ₋ = lim m_n^{1/n} and λ₊ = lim M_n^{1/n} exist, and by (2) and (4) 6/5 ≤ λ₋ ≤ q ≤ λ₊. These are the rates of [DZ, Theorem 11]. It is open whether λ₋ = λ₊ (*equal rates*); both lie in [1.42, 1.58], and in [1.49992, 1.50008] if one uses the computer-assisted frequency bound quoted in [CH, Proposition 5.1] [DZ, Theorem 11(b)].

### 1.4 Sampling laws

Each statement uses the law named here.
- *Worst case.* m_n, M_n, λ± and (UB) are extremes over all rays or words. Theorem 1 is deterministic.
- *Density of dates.* In Theorems 1 and 6 densities count heights n on one fixed ray.
- *Site law.* In the proof of Theorem 2 the origin is a site of an invariant law μ. Passing from starts of age-h tiles to sites is a change of law, with weight the tile length. The step from "positive μ-probability" to "a dense open set of rays" is a second change, from probability to category. *Residual* is a topological notion; no measure of the residual set is claimed.
- *Label law* **P**: independent labels, uniform on (1,1), (2,1), (2,2) (§4.1). It samples a type and a uniform site of its row r together; in other words it follows the ancestors of a site. A type cut at depth r has mass L_r/3^r.
- *Length-weighted law* ν̃ on rays at root 2: the label law conditioned on root letter 2, given in (6). Conditioning costs a factor at most 3/2.
- *Fair law* 𝔪̃: independent fair bits. The change from 𝔪̃ to ν̃ has density L_r/(2q^{r−1}) on b₁…b_{r−1}. "Almost every" means ν̃-almost every; it does not imply 𝔪̃-almost every unless ν̃ ≪ 𝔪̃, in which case the two laws are equivalent [DZ, Theorem 17(b)].
- *Fair letter and fair bits.* Used only for (10). Weighting a type cut at depth j by L_j/q^j turns this law into **P**; the last step of (10) then passes to the worst case M_{j+1}.
- *Site law of ν_sym.* Used in Theorem 6(b), second part. The path from the age-r ancestor to the origin has law **P**.
- *Alphabet {1, 3}.* ν̃₃ in Proposition 7 is the law of four uniform labels conditioned on root letter 3, at a cost of at most 4/3.
- *Counting on one row.* Biases, empirical laws and the errors C_r count the sites of one row, each once.

**K's ray is not covered by the almost-sure results.** A single ray b has ν̃{b} ≤ 2^r/(2·3^{r−1}) for every r, so ν̃{b} = 0. K is the tower of the ray 111… (§6). Theorems 4–6 allow this one ray to be exceptional. The residual set of Theorem 2 may also omit it.

---

## 2. Every fixed ray: equal rates

**Theorem 1.** (a) There are rays b⁺ and b⁻ with

  L_k(2;b⁺) ≥ λ₊^k and L_k(2;b⁻) ≤ 5λ₋^k for every k ≥ 0.  (5)

So L_k(2;b^±)^{1/k} → λ_±: each extreme rate is realised by a single ray.
(b) If (FR) holds, then λ₋ = λ₊ = 3/2. In particular (LP) implies λ₋ = λ₊ = 3/2.
(c) If λ₊ > s > 3/2, then on the ray b⁺ the dates k with d_k > 2s − 3 have lower density at least log(λ₊/s)/log(2/s). If λ₋ < s < 3/2, then on b⁻ the dates with d_k < 2s − 3 have lower density at least log(s/λ₋)/log s.

*Proof.* (a) Let 1 < τ < λ₊. Then M_n/τⁿ is unbounded, so there are infinitely many n with M_n/τⁿ ≥ M_j/τ^j for all j ≤ n. For such n take a ray b^{(n)} with L_n = M_n. Row k has L_k letters, each with at most M_{n−k} descendants in row n, so for k ≤ n

  L_k(2;b^{(n)}) ≥ M_n/M_{n−k} ≥ τ^k.

L_k depends on finitely many bits. A convergent subsequence of the b^{(n)} gives one ray with L_k ≥ τ^k for all k, and a second limit τ ↑ λ₊ gives b⁺.

Let τ > λ₋. Then m_n/τⁿ → 0, so there are infinitely many n with m_n/τⁿ ≤ m_j/τ^j for all j ≤ n. Take b^{(n)} with L_n = m_n. For 3 ≤ k ≤ n, row k has at least L_k/5 letters 2, each with at least m_{n−k} descendants, so L_k ≤ 5m_n/m_{n−k} ≤ 5τ^k. For k ≤ 2 this holds because L_k ≤ 4. The same two limits give b⁻. The reverse bounds for the roots are L_k ≤ M_k and L_k ≥ m_k.

(b) On a fixed ray (FR) and (1) give L_{n+1}/L_n → q, so L_n^{1/n} → q. Apply this to b⁺ and b⁻.

(c) By (1), d_k > 2s − 3 if and only if L_{k+1}/L_k > s. Let p_n be the share of such k < n on b⁺. All ratios are at most 2, so n·log λ₊ ≤ log L_n ≤ n(p_n log 2 + (1 − p_n) log s). On b⁻ let p_n be the share of k < n with ratio < s. All ratios are at least 1, so n(1 − p_n) log s ≤ log L_n ≤ log 5 + n·log λ₋. ∎

So the fixed-ray form of the balance problem already contains the open problem of equal rates. The proof uses the two extreme rays. It says nothing about a typical ray, or about K's ray. No strict inequality λ₋ < λ₊ is asserted.

---

## 3. A generic ray

**(Reach)** Every double reaches every double cylinder: for every ray b and every finite bit string p, some row of (2;b) contains a letter 2 whose ray begins with p.

This is an open hypothesis. It is equivalent to condition N of [DZ] (no proper subshift Y of X satisfies ΔY ⊆ Y) by [DZ, Theorem 37], and it implies (Dek) [DZ, Corollary 1.1].

**(Σ)** Σ_{h≥1} m_h/M_h = ∞.

(Σ) is also open. It holds if M_h/m_h is bounded, and it implies equal rates, since m_h/M_h ≤ 5(λ₋/λ₊)^h (h ≥ 3) by (5).

For a finite word J let emp_J(w) be the number of occurrences of w in J divided by |J|.

**Theorem 2.** Assume (Reach) and (Σ). There is a residual set 𝓡 of rays such that for every b ∈ 𝓡 and every ergodic invariant law μ on X there are heights n_i → ∞ with

  max |emp_J(w) − μ[w]| → 0 for every word w and every α ∈ (0, 1],

the maximum being over all intervals J of W_{n_i}(2;b) with |J| ≥ αL_{n_i}(2;b). Consequently, under (Reach) and (Σ), the statements (FR), (LP) and (UB) are equivalent.

**Corollary 3 (what a separation needs).** If (Reach) and (FR) hold and (UB) fails, then Σ m_h/M_h < ∞, and (M_h/m_h)/h → ∞.

*Proof.* The first part is Theorem 2. The terms m_h/M_h are nonincreasing by (4), and a nonincreasing summable sequence is o(1/h). ∎

For comparison, M_h/m_h is about 4.11 at h = 33 [DZ, §10.1], and a conjecture of Weakley would bound it for all h [DZ, Remark 10.2].

*Proof of Theorem 2.* Fix an ergodic law μ on X.

**Step 1 (tiles of a random site).** Let x have law μ. For h ≥ 1 the h-fold expansions of the letters of the h-th derivative of x cut ℤ into *age-h tiles*. Let T_h be the tile containing 0, l_h = |T_h|, a_h ∈ {1, 2} the letter it expands, β^{(h)} ∈ {0, 1}^h its string of phases (so T_h carries the word W_h(a_h; β^{(h)})), and o_h ∈ [0, l_h) the offset of 0 in T_h. Let B_h be the set of x with a tile start at 0, and let 𝒢_h be the σ-algebra generated by the shifted point S^{−o_h}x, that is, by all of x except the offset in T_h.

- *Given 𝒢_h, the offset o_h is uniform on [0, l_h).* Indeed {o_h = j} is the set of x with S^{−j}x ∈ B_h and l_h(S^{−j}x) > j, so by invariance E[F(S^{−o_h}x)f(o_h)] = Σ_j f(j)∫_{B_h} 1{l_h > j}F dμ. This is the change from starts to sites: S^{−o_h}x has law l_h·μ|_{B_h}.
- *𝒢_{h+1} ⊆ 𝒢_h*, since the age-(h+1) tile around T_h, and its left end, do not depend on the position of 0 inside T_h.
- *μ(B_h) ≤ 3/m_h.* The derivative has no factor 111, so among three consecutive tiles one expands a 2 and has length at least m_h. So an interval of length N contains at most 3N/m_h + 4 starts; divide by N.
- Hence μ(l_h ≤ L) = ∫_{B_h} l_h1{l_h ≤ L}dμ ≤ 3L/m_h. By (2) this is summable, so l_h → ∞ almost surely. Likewise two given neighbouring sites lie in the same age-h tile for all large h, almost surely.

**Step 2 (all long subintervals).** By Birkhoff's theorem in both directions, for almost every x and every word w the number of occurrences of w starting in [0, n), and in [−n, 0), is nμ[w] + o(n). An interval J ⊆ T_h has both ends within distance l_h of 0, so its count is |J|μ[w] + o(l_h), with an error uniform in J. Therefore max |emp_J(w) − μ[w]| → 0 as h → ∞, over J ⊆ T_h with |J| ≥ αl_h.

**Step 3 (hits).** Fix a finite string p. For each j the rays b for which (2;b) has a 2 with ray beginning with p in one of the rows 0, …, j form an open set, and by (Reach) these sets cover the compact space of rays. So there is D = D(p) ≥ 1 such that every double has such a descendant in one of the rows 0, …, D. Let h > D + |p|. If a_h = 2, choose the first such descendant of the letter expanded by T_h (first by row, then by position). This choice is determined by β^{(h)}. Its descendants in T_h form an age-(h − j) tile with j ≤ D, of length at least m_{h−j} ≥ m_{h−D}. Let A_h be the event that a_h = 2 and 0 lies in this subtile. By Step 1

  μ(A_h | 𝒢_h) ≥ w_h := 1{a_h = 2}·m_{h−D}/l_h.

The weight w_h is 𝒢_h-measurable, and A_h is 𝒢_{h−D}-measurable. Take the ages h in one residue class modulo D + 1, h ∈ [H, B] with H > D + |p|, from large to small. When age h is tested, the outcomes at the larger ages of the class are 𝒢_h-measurable, since they belong to 𝒢_{h+1} ⊆ 𝒢_h. As (1 − w)e^w ≤ 1 for 0 ≤ w ≤ 1, conditioning successively gives

  E[∏_h 1{A_h fails}·e^{w_h}] ≤ 1.

Let B → ∞. By Fatou's lemma, almost surely, if no A_h with h ≥ H in the class occurs, then Σw_h over the class is finite. Over all H this says: almost surely, if Σw_h = ∞ over a class, then infinitely many A_h of that class occur. No independence is used.

**Step 4 (the weights diverge).** Let k_h be the number of j ∈ [1, h] with a_j = 2. In one age-h tile give each site the mass ∏1/2 over its ancestors that are 2s, of ages 1, …, h. These masses add up to 1, so at most 2^s sites have k_h ≤ s. Changing from starts to sites as in Step 1,

  μ(k_h ≤ ch) ≤ μ(B_h)·2^{ch} ≤ 3·2^{ch}/m_h.

By (2) this is summable if 0 < c < log₂(6/5). So almost surely k_h ≥ ch − C for all h, with a random C. Put r_h = m_h/M_h, which is nonincreasing by (4). Summation by parts gives

  Σ_{h≤N, a_h=2} r_h = Σ_{h<N} k_h(r_h − r_{h+1}) + k_Nr_N ≥ c·Σ_{h≤N} r_h − C·r₁ → ∞.

Since l_h ≤ M_h and m_{h−D} ≥ 2^{−D}m_h, also Σw_h = ∞ almost surely, and some residue class has a divergent sum.

So almost surely, for every p, infinitely many A_h occur. When A_h occurs, the chosen subtile contains 0. It is therefore the tile T_{h′} with h′ = h − j ≥ h − D, and it has a_{h′} = 2 and β^{(h′)} beginning with p. With Step 2: *for every p, every α, every finite set of words and every ε > 0 there are arbitrarily large h′ and a string β of length h′ beginning with p such that every interval J of W_{h′}(2;β) with |J| ≥ α|W_{h′}(2;β)| satisfies |emp_J(w) − μ[w]| < ε for these words.*

**Step 5 (category).** For i ≥ 1 let O_i(μ) be the set of rays b for which there is n ≥ i such that |emp_J(w) − μ[w]| < 1/i for all words w of length at most i and all intervals J of W_n(2;b) with |J| ≥ L_n/i. This condition depends on b₁, …, b_n, so O_i(μ) is open; by Step 4 it is dense. The ergodic laws on X form a separable metrisable space. Let μ₁, μ₂, … be dense in it, and put 𝓡 = ∩_{k,i}O_i(μ_k), which is residual by Baire's theorem. Given b ∈ 𝓡 and an ergodic μ, choose μ_{k_i} → μ and heights n_i from b ∈ O_i(μ_{k_i}). Then n_i → ∞ and the stated convergence holds.

**Conclusion.** If (UB) fails, some invariant law, hence some ergodic law μ, has b(μ) ≠ 3/2. For b ∈ 𝓡 the full rows (α = 1) give d_{n_i}(2;b) → 2b(μ) − 3 ≠ 0, so (FR) fails. The implications (UB) ⟹ (LP) ⟹ (FR) always hold. ∎

*Remark.* The proof gives more for a single law. Let (Reach) hold and let μ be ergodic. The event Σ_{h: a_h=2} m_h/l_h = ∞ is shift-invariant up to a null set (neighbouring sites eventually share their tiles), so it has probability 0 or 1. If it has probability 1, the conclusion of Theorem 2 holds for this μ without (Σ). So under (Reach) and (FR), every ergodic law with b(μ) ≠ 3/2 satisfies Σ_{h: a_h=2} m_h/l_h < ∞ almost surely.

---

## 4. Almost every ray

The *length-weighted law* ν̃ on rays at root 2 is

  ν̃[b₁…b_{r−1}] = L_r(2;b)/(2·3^{r−1}) (r ≥ 1).  (6)

This is consistent, since the two values of L_{r+1} for b_r = 0, 1 add up to 3L_r (§1.3). It is the measure ν̃ of [DZ, Theorem 16, (10.9)], where the ray is written in the letters 1 + b_j. For a ray b put

  C_r(b) = max over prefixes J of W_r(2;b) of |ω(J) − |J|·d_r(2;b)|/L_r(2;b).

**Theorem 4 (all prefixes, all dates).** For ν̃-almost every ray, C_r → 0 as r → ∞.

So for ν̃-almost every ray and every α ∈ (0, 1], the bias of every prefix of length at least αL_r differs from d_r by at most C_r/α, and the bias of every interval of that length by at most 2C_r/α. Nothing is said about d_r itself, and no hypothesis on growth, (Reach) or invariant laws is used.

**Theorem 5 (two constants).** There is a number a_* ∈ [0, 1] such that for ν̃-almost every ray

  limsup_r d_r(2;b) = a_*, liminf_r d_r(2;b) = −a_*.  (7)

By Theorem 4, a_* = 0 if and only if ν̃-almost every ray satisfies the conclusion of (LP). We do not know whether a_* = 0. If a_* > 0, then ν̃-almost every single ray violates (FR).

### 4.1 The label law

Let e_i = (a_i, J_i), i ≥ 0, be independent and uniform on {(1,1), (2,1), (2,2)}. This is the **label law P**. Read a_i as a letter and J_i as the index of one of its children. There is exactly one type T₀ = (a₀;b) such that the path that starts at the root and takes child J₀, then child J₁, and so on, visits sites with letters a₀, a₁, a₂, …. Indeed b₁ = a₁ − 1. If T₁ = (a₁;b′) is the type of the first site after the root, then b₂b₃… is b′ if J₀ = 1 and g_{a₁}^{−1}(b′) if J₀ = 2. By triangularity this determines the bits one by one. Let T_i be the type at the i-th site, and T_i^r its first r symbols (the letter and r − 1 bits). Then:

- T_i^r is a function of e_i, …, e_{i+r−1}. The sequence (T_i) is stationary, and T_i is independent of e₀, …, e_{i−1}.
- Let I_r be the position in row r reached by the first r offsets. *The labels e₀, …, e_{r−1} correspond bijectively to the pairs (T₀^r, I_r).* For T₀^r determines rows 0, …, r − 1 and the arrangement of row r into families, so a position in row r determines the offsets and the letters a₀, …, a_{r−1} on its path; conversely the labels determine both.

So P(T₀^r = t) = L_r(t)/3^r, and given T₀^r the position I_r is uniform on the L_r(T₀^r) sites of row r. Conditioning on a₀ = 2, which has probability 2/3, gives the law (6). So an event has ν̃-probability at most 3/2 times the P-probability of its intersection with {a₀ = 2}.

*Shares.* For h ≤ r let P_{h,r}(i) = P(I_h = i | T₀^r). Since I_r is uniform, this is the share of the sites of row r that descend from site i of row h. For fixed h it is a bounded martingale in r, and it converges almost surely to P_{h,∞}(i) = P(I_h = i | T₀).

*The basic identity.* Let A be a set of sites of row h, and V the set of their descendants in row r ≥ h. Then P_{h,r}(A) = |V|/L_r, and P_{h,r+1}(A) is the sum of the letters of V divided by L_{r+1}, that is (3|V| + ω(V))/(2L_{r+1}). As 2L_{r+1} = L_r(3 + d_r),

  P_{h,r+1}(A) − P_{h,r}(A) = (ω(V) − |V|·d_r)/(2L_{r+1}).  (8)

This is an identity on every tower. That its left side tends to 0 is a statement about the random ray.

### 4.2 The limiting shares have no atom

**Lemma 4.1.** Let p_h = max_i P_{h,∞}(i). Then p_h → 0 ν̃-almost surely.

*Proof.* Let H_j = H(J₀ | T₀^j) (Shannon entropy, natural logarithm). It decreases to H_∞ = H(J₀ | T₀). Fix r and i < r. The data (T₀^r, J₀, …, J_{i−1}) and (e₀, …, e_{i−1}, T_i^{r−i}) determine each other, and (J_i, T_i^{r−i}) is independent of e₀, …, e_{i−1}. So H(J_i | T₀^r, J₀, …, J_{i−1}) = H_{r−i}, by stationarity. In the same way H(J_i | T₀, J₀, …, J_{i−1}) = H_∞. Given T₀^h (or T₀), the position I_h and the offsets J₀, …, J_{h−1} determine each other. The chain rule gives

  E log L_h(T₀) = H(I_h | T₀^h) = Σ_{j=1}^{h} H_j,  H(I_h | T₀) = h·H_∞.  (9)

Since P_{h,h} is uniform on L_h points, the relative entropy satisfies

  E KL(P_{h,∞} ‖ P_{h,h}) = E log L_h − H(I_h | T₀) = Σ_{j≤h}(H_j − H_∞) = o(h).

Suppose a₀ = 2 and some site has P_{h,∞}-mass u ≥ ε. Grouping this site against the others gives KL ≥ u log L_h − log 2 ≥ ε log m_h − log 2. By (2), log m_h grows linearly. So P(a₀ = 2, p_h ≥ ε) → 0 by Markov's inequality, and ν̃(p_h ≥ ε) → 0. The masses add over children, so p_h is nonincreasing in h. Hence p_h → 0 almost surely. ∎

### 4.3 Proof of Theorem 4

For each h there are finitely many initial unions A = {sites 1, …, i of row h}. So ν̃-almost surely all shares P_{h,r}(A) converge as r → ∞, for all h and all these A together, and the left side of (8) tends to 0 for each of them. Let J be a prefix of W_r, r ≥ h. It is the set V of descendants of an initial union A, plus a part of the descendants of one further site i. That part has at most P_{h,r}(i)L_r letters and changes |ω(J) − |J|d_r| by at most twice this number. By (8) and 2L_{r+1} ≤ 4L_r,

  C_r ≤ 4·max_A |P_{h,r+1}(A) − P_{h,r}(A)| + 2·max_i P_{h,r}(i).

Let r → ∞: limsup_r C_r ≤ 2p_h for every h. Let h → ∞ and use Lemma 4.1. ∎

*Remark (what was known).* For a fixed depth h, the statement that the descendants of the sites of row h have asymptotically the same bias as the whole row is weaker. It follows from the sibling identity in [DZ, Theorem 25(i)] (case h = 1). What Theorem 4 adds is the absence of atoms, and with it the passage to all prefixes at once.

### 4.4 Proof of Theorem 5

*The limits are constant.* Work under P. The realised child J₀ has P(J₀ | T₀) > 0 almost surely. Apply (8) with h = 1 and A = {J₀}; it holds for either root letter. The descendants of A in row r form W_{r−1}(T₁), and |V|/L_r tends to a positive limit. So ω(V) − |V|d_r = o(L_r) gives d_{r−1}(T₁) − d_r(T₀) → 0 almost surely. Hence limsup_r d_r(T₀), liminf_r d_r(T₀) and limsup_r |d_r(T₀)| are invariant under the shift of the independent labels, up to null sets, and are constant P-almost surely. Conditioning on a₀ = 2 keeps this.

*Symmetry.* Let a_* be the constant value of limsup_r |d_r|, and let 0 < c < a_*. The number |d_r| is a function of T₀^r. Given T₀^r, the two values of the next bit b_r have probabilities L_{r+1}/(3L_r) ≥ 1/3 (by (6) for root 2 and in the same way for root 1), and they give d_r opposite signs. Let r₁ < r₂ < … be the dates after a fixed R with |d_r| > c; whether r is such a date is known at T₀^r. Given the past, each sign occurs at such a date with probability at least 1/3. So the probability that one given sign is missing at the first k of these dates is at most (2/3)^k. Almost surely there are infinitely many such dates, so both signs occur after every R. Let c ↑ a_* along a sequence. ∎

---

## 5. What is known about a_*

For j ≥ 0 let U_j = E[d_j(T₀)²] under the label law P (U₀ = 1). Let 𝔪̃ be the fair law on rays, and put ℓ_r(b) = L_r(2;b)/(2q^{r−1}), the ratio ν̃[b₁…b_{r−1}]/𝔪̃[b₁…b_{r−1}]. Let ν_sym be Dekking's invariant measure on X, the law under which the letter at the origin is fair and the pairs (letter of the next-level run, offset in it) are independent and uniform over the levels [De], [SH, §0].

**Theorem 6.** U_j is nonincreasing; let U_∞ be its limit. Then a_*² ≥ U_∞, and:
- (a) (UB) ⟹ a_* = 0. Also sup_r M_r/q^r < ∞ ⟹ ν̃ ≪ 𝔪̃ ⟹ a_* = 0 ⟹ U_∞ = 0.
- (b) λ₊ = 3/2 ⟹ U_∞ = 0. Also ν_sym ergodic ⟹ U_∞ = 0. More precisely, U_∞ is the mean of (2b(ξ) − 3)² over the ergodic components ξ of ν_sym.
- (c) **(Density-zero form.)** U_∞ = 0 if and only if (1/n)Σ_{r<n} d_r(2;b)² → 0 for ν̃-almost every ray.
- (d) If a_* > 0, then L_r(2;b)/q^r → ∞ for ν̃-almost every ray, and M_r/q^r is unbounded.

So if λ₋ = λ₊, or if ν_sym is ergodic, then for ν̃-almost every ray there is a set of dates of density zero outside which all prefixes of length at least αL_r are balanced in the limit, for every α > 0. The statement a_* = 0 asks for the removal of these exceptional dates. We know no argument that derives it from equal rates, from ergodicity of ν_sym or from U_∞ = 0. Each hypothesis in (a) and (b) is open.

*Proof.* *Monotonicity.* Fix r and let 0 ≤ t ≤ r. Given T₀^r and either value of b_r, choose a uniform site of row r, and let D_t be the bias in row r of the descendants of its ancestor in row t. For a fixed row these are conditional means of the letter signs under nested partitions, so the mean of D_t² over the sites is nondecreasing in t. Changing b_r reverses all D_t and keeps D_t². Under P the uniform site is I_r, and D_t² = d_{r−t}(T_t)². So the mean of D_t² is U_{r−t}, by stationarity. Hence U_j is nonincreasing.

*An entropy bound.* Now take a fair letter a and fair bits, and let z_j = L_j(a;b)/q^j, z₀ = 1. A type cut at depth j has fair probability 2^{−j}, so weighting it by z_j gives L_j/3^j, the label law; this is a change of law. Given the first j symbols, z_{j+1}/z_j = 1 ± |d_j|/3 with fair signs (for j = 0 the letter is fair and z₁ = 2/3 or 4/3). Hence E z_j = 1. For |u| < 1 the mean of (1 ± u)log(1 ± u) over the two signs is at least u²/2. So

  E[z_{j+1} log z_{j+1}] − E[z_j log z_j] ≥ E[z_jd_j²]/18 = U_j/18,

and, summing and using monotonicity,

  (j + 1)U_j/18 ≤ E[z_{j+1} log z_{j+1}] ≤ log(M_{j+1}/q^{j+1}).  (10)

(By the Cauchy–Schwarz inequality, (10) contains [DZ, Proposition 10.1(b)], which is the same estimate with (E|d_j(T₀)|)² in place of U_j.) If λ₊ = q, the right side is o(j), so U_∞ = 0. This is convergence in mean; it does not give d_r → 0 on a single ray.

*(a)* The first implication is clear. If M_r/q^r is bounded, ℓ_r is a bounded 𝔪̃-martingale and ν̃ has a bounded density. Next, 1/ℓ_r is a positive ν̃-martingale, since every cylinder has positive mass. So ν̃-almost surely it converges to a finite limit, and ℓ_r converges in (0, ∞]. If ν̃ ≪ 𝔪̃ the limit of ℓ_r is the density, finite ν̃-almost surely. Then ℓ_{r+1}/ℓ_r → 1. By (1)

  ℓ_{r+1}/ℓ_r = L_{r+1}/(qL_r) = 1 + d_r/3,  (11)

so d_r → 0 ν̃-almost surely, and a_* = 0. (In this case ν̃ and 𝔪̃ are equivalent [DZ, Theorem 17(b)], so (LP) holds on 𝔪̃-almost every ray as well.) The constants in the proof of Theorem 5 are the same for both root letters, so a_* = 0 gives d_r(T₀) → 0 P-almost surely, and U_r → 0 by bounded convergence. In general Fatou's lemma for 1 − d_r² gives U_∞ ≤ E limsup_r d_r² = a_*².

*(d)* If a_* > 0, then ℓ_{r+1}/ℓ_r does not tend to 1, so the limit of ℓ_r in (0, ∞] is ∞.

*(b), second part.* Let x have law ν_sym, and let T_r(x) be the age-r tile containing 0 (§3, Step 1). Read from age r down to age 0, the letters and offsets on the path from the root of this tile to the origin are independent labels as in §4.1, and the letter at the origin is fair given them. So the bias of T_r(x), squared, has mean U_r. By Steps 1 and 2 of §3, which hold for every invariant law, this bias tends to 2b(ξ) − 3 almost surely, where ξ is the ergodic component of x. Bounded convergence gives U_∞ = E(2b(ξ) − 3)². If ν_sym is ergodic, ξ = ν_sym, whose mean letter is 3/2.

*(c)* *Comparison of means.* If a₀ = 1, then W_r(T₀) = W_{r−1}(T₁), and T₁ is independent of a₀. So

  U_r = (2/3)·E_ν̃ d_r² + (1/3)·U_{r−1},  (12)

and E_ν̃ d_r² → U_∞. If (1/n)Σd_r² → 0 ν̃-almost surely, bounded convergence gives U_∞ = 0.

Conversely let U_∞ = 0. We use two published facts about the law ν of [DZ, Theorem 16], whose symmetric lift is ν̃: there is a constant d(ν) with −(1/m) log ν̃[b₁…b_m] → d(ν) for ν̃-almost every ray [DZ, Theorem 22(b)], and d(ν) = log 2 if and only if lim_n E_ν̃[d_n²]/9 = 0 [DZ, Theorem 25(ii)]. (There u_n is the mean of (ω/(3L_n))². A state is a pair of rays exchanged by reflection, which preserves lengths, so for m ≥ 2 the mass of a state cylinder is twice the ν̃-mass of a ray cylinder; this does not affect the limit.) So log ℓ_n = o(n) ν̃-almost surely. By (11), log ℓ_n = log ℓ₁ + Σ_{r<n} log(1 + d_r/3). Given b₁, …, b_{r−1}, the two signs of d_r have ν̃-probabilities (1 ± |d_r|/3)/2, so the conditional mean of log(1 + d_r/3) is half of Σ_±(1 ± u)log(1 ± u) with u = |d_r|/3, which is at least d_r²/18. The differences between the terms and their conditional means are bounded martingale increments, so they sum to o(n) almost surely. Hence Σ_{r<n} d_r²/18 ≤ log ℓ_n + o(n) = o(n).

*The last statement.* If (1/n)Σ_{r<n}d_r² → 0, then d_r → 0 along a set of dates of density one. Add Theorem 4. ∎

### 5.1 A control: the alphabet {1, 3}

Replace 2 by 3: letters 1 and 3, first run letters 1 + 2b_n, ω = #3 − #1, and labels (1,1), (3,1), (3,2), (3,3). Then L_{r+1}/L_r = 2 + d_r, and the length-weighted law at root 3 is ν̃₃[b₁…b_{r−1}] = L_r(3;b)/(3·4^{r−1}).

**Proposition 7.** Over {1, 3}, for ν̃₃-almost every ray:
- (i) C_r → 0;
- (ii) limsup_r d_r = a and liminf_r d_r = −a for a constant a, and a ≥ s − 2 = 0.20556…, where s = 2.20556… is the real root of s³ = 2s² + 1.

*Proof.* (i) and the constancy and symmetry in (ii). The proofs of §4 apply with these changes. The labels are uniform on four values, and a type cut at depth r has mass L_r/4^r; conditioning on root 3 costs a factor 4/3. So the constant 2/3 in the proof of Theorem 5 becomes 3/4. In §4.1, b₁ = (a₁ − 1)/2, and b₂b₃… is the image of b′ under g_{a₁}^{−(J₀−1)}. In §4.3, L_{r+1} ≤ 3L_r gives C_r ≤ 3·max_A |P_{h,r+1}(A) − P_{h,r}(A)| + 2·max_i P_{h,r}(i). In (8) the right side is (ω(V) − |V|d_r)/L_{r+1}. In place of (2): rows n ≥ 1 have runs of length at most 3, so four consecutive letters contain a 3; L₃(3;b) ≥ 5; and a row of length l ≥ 4 has at least ⌊l/4⌋ ≥ l/8 letters 3, so L_{r+1} ≥ (5/4)L_r for r ≥ 3. Given T₀^r, the two values of b_r have probabilities L_{r+1}/(4L_r) ≥ 1/4.

*The lower bound.* All letters are odd, so every row of the tower of a 3 has odd length, and by induction on the number of bits each g_c exchanges 0 and 1 in every bit. So in row r the sites at even positions (counted from 0) have ray b_{r+1}b_{r+2}…, and those at odd positions the complementary ray. The first child of a site has a position of the same parity as the site. Let A, B be the numbers of 1s and 3s at even positions and C, D those at odd positions. If b_{r+1} = 1, even sites expand into 3s and odd sites into 1s, and

  A′ = D, B′ = A + 2B, C′ = C + 2D, D′ = B.  (13)

The triple (A, B, D) evolves by a primitive matrix (cycle D → A → B → D, loop at B) with characteristic polynomial z³ − 2z² − 1 and Perron root s. For r ≥ 3 we have B + D ≥ L_r/8. So after division by L_r the triple starts in a compact set of nonnegative vectors that does not contain 0. By Perron–Frobenius, s^{−m}(A, B, D)/L_r after m steps (13) is asymptotic to a positive multiple, bounded below, of the Perron vector, uniformly in the start. The number C adds at each step twice the previous D, and since s > 1 its start is negligible. So the proportions of (A, B, C, D) converge uniformly to those of the eigenvector for s, and L_{r+m+1}/L_{r+m} = 2 + d_{r+m} → s. Hence for every ε > 0 there is m such that d_{r+m} ≥ s − 2 − ε whenever r ≥ 3 and b_{r+1} = … = b_{r+m} = 1. Given any past, a block of m ones has ν̃₃-probability at least 4^{−m}. So almost surely such blocks occur at arbitrarily large r, and limsup d_r ≥ s − 2 − ε. ∎

So Theorem 4 has an analogue for an alphabet in which balance fails for almost every ray. **The method of §4 therefore cannot prove a_* = 0 over {1, 2}** without an input that separates the two alphabets. The number s is the growth rate of the Kolakoski sequence over {1, 3} [BS]; the same polynomial and a biased Palm-fixed law over {1, 3} are in [DZ, §10.11].

*Finite computation (not used).* Exact enumeration of all types, with exact fractions (`code/checks.py`), gives:

| | alphabet {1,2}, r = 14 | alphabet {1,3}, r = 10 | alphabet {1,3}, r = 11 |
|---|---|---|---|
| U_r (label law) | 0.0001028 | 0.0646716 | 0.0646583 |
| mean of C_r² (length-weighted law) | 0.000136468 | 0.000006260 | 0.000001703 |

U_r is nonincreasing over both alphabets, and a ≥ √U_∞ over {1, 3}, by the proofs given for {1, 2}. Over {1, 3} U_r seems to level off near 0.0647, which would mean a ≥ 0.25. That value is numerical.

---

## 6. The rows of K

Let P(i) = K₁ + ⋯ + K_i and u_r = P^r(2), so u₀ = 2 and u_{r+1} ≤ 2u_r. The cut before K₂ = 2 is cut number 1, and P(1) = 1; so all its phases are odd, and by the tile identity [DZ, §0.2]

  K₂K₃⋯K_{u_r} = W_r(2; 11…1).  (14)

The rows of the constant ray are nested: each is a prefix of the next. Put n_r = u_r − 1 = L_r, d_r = d(K₂⋯K_{u_r}), and let

  e_r = max_{2≤N≤u_r} |ω(K₂⋯K_N) − (N − 1)d_r|/n_r

be the number C_r of §4 on this one ray.

**Proposition 8.** (a) If e_r → 0, every limit point of (d_r) lies in [2λ₋ − 3, 2λ₊ − 3].
(b) If λ₋ = λ₊, then (Keane) ⟺ e_r → 0.

*Proof.* (a) Row r − 1 is a prefix of row r, and n_r ≤ 2n_{r−1}. So |d_{r−1} − d_r| ≤ e_rn_r/n_{r−1} ≤ 2e_r → 0. Let d_{r_i} → d. Then d_{r_i+j} → d for every fixed j, and by (1) n_{r_i+h}/n_{r_i} → (q + d/2)^h for every fixed h. Row r + h expands row r, which has between n_r/5 and n_r letters 2 (r ≥ 3), so m_h/5 ≤ n_{r+h}/n_r ≤ M_h. Hence m_h/5 ≤ (q + d/2)^h ≤ M_h. Take h-th roots and let h → ∞.

(b) Suppose e_r → 0. As λ₋ ≤ q ≤ λ₊, equal rates give λ₋ = λ₊ = q, so d_r → 0 by (a). Given N, take the least r with u_r ≥ N. Then N > u_{r−1} ≥ u_r/2, and |ω(K₁⋯K_N)| ≤ 1 + e_rn_r + N|d_r| = o(N): this is (Keane). Conversely (Keane) says ω(K₁⋯K_N) = o(N). Then d_r → 0, and |ω(K₂⋯K_N)| = o(u_r) uniformly for N ≤ u_r, so e_r → 0. ∎

So under equal rates the analogue of Theorem 4 at K's ray is Keane's conjecture itself. Theorem 4 is an easier statement about other rays. Identity (8) holds on K's rows, but there its left side is just a difference of numbers, and the martingale argument is not available. The hypothesis on the rates cannot simply be dropped from the argument, as two examples outside {1, 2} show.
- Over {1, 3} the rows of the constant ray are nested, e_r → 0, and d_r → s − 2 ≠ 0. For e_r → 0, fix m and apply the uniform convergence in the proof of Proposition 7 to the prefixes with at least four letters of row r − m, instead of the whole row. Every prefix of row r differs from the descendants of such a prefix, or from the empty word, by at most 5·3^m letters. Let r → ∞, then m → ∞.
- The self-readers of [SRB, Theorem 6.1] are words over {1, 2, Q} with a sparse third letter Q = 2^k + 1 (k ≥ 12), which ω counts as an odd letter. They agree with K on any prescribed prefix and satisfy |ω(J) − η|J|| ≤ C on every interval J with a fixed η ≠ 0. So their prefix errors, centred at the bias, tend to 0 while the bias does not.

---

## 7. What is not proved

- (Keane), (Dek), (UE) and (UB) are open. No ray with a biased limit is known over {1, 2}, and none is claimed.
- (Reach), (Σ), equal rates, ν̃ ≪ 𝔪̃, ergodicity of ν_sym and a_* = 0 are open.
- Theorem 2 gives no information about any named ray. Theorems 4–6 give none about K.
- Theorem 2 does not say that (Reach) and (Σ) imply balance. It says that under them two balance statements stand or fall together.

---

## References

Published notes (Johnny Paglino, kolakoski-results):
- [DZ] "A zero-one law for opposite-parity repeats, and Dekking's conjecture", results/structure/dekking-zero-one/NOTE.md (version 6). §§0.1–0.3, Lemma 0.3, Corollary 1.1, Theorem 11, Proposition 10.1, Proposition 10.2, Remark 10.2, §10.11, Theorems 16, 17, 22, 25, 37.
- [SH] "Invariant measures of the smooth Kolakoski hull", results/structure/smooth-hull/NOTE.md. §0.
- [SRB] "A self-reader with linearly many opposite seeds: a barrier for the opposite-seed route to Dekking's conjecture", results/structure/self-reader-barrier/NOTE.md. Theorem 6.1.

Literature:
- [BJM] C. Boisson, D. Jamet, I. Marcovici, On a probabilistic extension of the Oldenburger–Kolakoski sequence, RAIRO Theor. Inform. Appl. 58 (2024), Art. 11; arXiv:2301.01116. Theorem numbers from arXiv v1.
- [BS] M. Baake, B. Sing, Kolakoski-(3,1) is a (deformed) model set, Canad. Math. Bull. 47 (2004), 168–190; arXiv:math/0206098.
- [CH] J. Cassaigne, R. Henry, The complexity of smooth words over binary alphabets, arXiv:2603.10733 (preprint).
- [CH2] J. Cassaigne, R. Henry, Smooth sequences over two letters of same parity, arXiv:2611.38850 (preprint).
- [De] F. M. Dekking, What is the long range order in the Kolakoski sequence?, Report 95-100, TU Delft, 1995; in: The Mathematics of Long-Range Aperiodic Order, NATO ASI Ser. C 489, Kluwer, 1997, 115–125.
- [GS] P. Gohlke, T. Spindeler, Ergodic frequency measures for random substitutions, Studia Math. 255 (2020); arXiv:1810.11122. Proposition number from arXiv v2.
- [HMS] K. G. Hare, I. D. Morris, N. Sidorov, Extremal sequences of polynomial complexity, Math. Proc. Cambridge Philos. Soc.; arXiv:1201.6236.
- [JMPR] D. Jamet, I. Marcovici, L. Poirier, T. de la Rue, Frequency of patterns in smooth sequences over the alphabet {1,3}, arXiv:2604.11387 (preprint).
- [Mo] I. D. Morris, Mather sets for sequences of matrices and applications to the study of joint spectral radii, arXiv:1109.4615. §2.
- [Yu] Y. Yu, Kolakoski word frequencies (OEIS A000002): equidistribution under sparse independent flips, Zenodo record 24805727 (3 December 2026, preprint; not peer reviewed, as it states).
- [Yu2] Y. Yu, Kolakoski's density problem (OEIS A000002): block frequencies on arithmetic progressions under sparse run errors, Zenodo record 24805729 (2026). Not read.
- [Yu3] Y. Yu, The Kolakoski density problem (OEIS A000002): almost-sure parity balance under sparse independent errors, Zenodo record 24702416 (2026). Not read.
