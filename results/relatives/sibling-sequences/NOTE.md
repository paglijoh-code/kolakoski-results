# Sturmian and tier-3 siblings of the Kolakoski sequence satisfy the inheritance hypothesis

**Author:** Johnny Paglino

**Abstract.** The Kolakoski sequence K = 1,2,2,1,1,2,1,2,2,1,… is the fixed point of the rule "read a letter a at an odd position and write a copies of 1, read a letter at an even position and write a copies of 2". Varying the four words written (letter × parity of the read position, with word lengths depending only on the letter) gives a class of 7056 *siblings* of K. For a sibling with fixed point x and a letter b, the *inheritance hypothesis* (IH, also called the hidden-parity hypothesis) says that among the occurrences of b in x_1…x_m the odd and the even positions are asymptotically equally frequent: Δ_b(m) = Σ_{i≤m, x_i=b}(−1)^{i−1} = o(m). IH is the hypothesis under which the density of a letter in such a fixed point is determined by a quadratic equation. For K itself IH is exactly the open frequency problem (Keane's conjecture). We prove IH for two families of siblings: (i) 42 siblings whose fixed points are Sturmian (the Beatty words D_b(m)=⌊c(m+h)⌋), with |Δ_b(m)| = O(log m); they form exactly 8 distinct sequences (§5); and (ii) 126 siblings of a second family ("PC, tier 3"), whose fixed points are codings of a rotation on a torus (or on a product of a torus and a 3-adic group) with a fractal window, with Δ_b(m) = o(m); they form exactly 55 distinct sequences (§5, computer-assisted), all different from the 8. So IH is proved for 63 relatives of K. Sequences are counted up to a shift, exchange of the letters and finitely many changes. Family (ii) is computer-assisted: it rests on exact boundary-graph certificates, reproduced here. **These are results about siblings of K, not about K; for K the same method fails (§6).**

**Status:** Version 2. Proved; independently refereed (blind); computations rerun. Part (ii) is computer-assisted (exact arithmetic; the certificates are rerun by `check.sh`). The numbers 8 and 55 of distinct sequences are proved in §5; these proofs were added in this version, and each part was checked by a reader who did not write it. The number 55 is computer-assisted, and the bound “at least 55” also rests on the certificates of Theorem W.

**Disclosure.** This result was discovered with AI research tools, directed by the author. The proof was checked by an independent blind AI referee and all computations were rerun.

---

## 1. Rules, siblings, IH

**Rules.** A *rule* is a quadruple (w(0,1), w(0,2); w(1,1), w(1,2)) of nonempty words over {1,2}, written w(0,1),w(0,2)/w(1,1),w(1,2), with phase-blind lengths |w(q,a)| = L_a (q ∈ {0,1}) and 1 ≤ L_a ≤ 3. The word x = x₁x₂… is a *fixed point* if x = w(q₁,x₁)w(q₂,x₂)w(q₃,x₃)⋯ with phase q_i = (i−1) mod 2. If the letter x_i has not yet been written when it is read (i = 1, or i = 2 with L = 1), the generator takes the letter 1 if w(q,1) begins with 1, else the letter 2 if w(q,2) begins with 2, and the rule is *invalid* otherwise. K is the rule 1,11/2,22 (letter a at an odd position writes 1^a, at an even position writes 2^a). The class of such rules has 7056 members (the *siblings* of K): 1827 invalid, and 967 periodic and 4262 aperiodic on the first 3·10⁵ letters (a finite screen, `code/rgen.c`). The 168 rules treated below are aperiodic: their letter frequencies are irrational. Rules are named by their census number T…; e.g. T1230 = 1,11/2,21 and T20148 = 11,111/12,211 (see `data/`).

**Notation.** Fix a letter b (b′ the other one), ℓ = L_{b′}, δ = L_b − L_{b′}, D(m) = #{i ≤ m : x_i = b}, P(m) = Σ_{i≤m} L_{x_i}. Then P(m) = ℓm + δD(m) exactly, and the block of read i is x[P(i−1)+1..P(i)].
The *hidden parity* is Δ_b(m) = Σ_{i≤m, x_i=b}(−1)^{i−1}. **IH** means Δ_b(m) = o(m). (Since Δ_b + Δ_{b′} ∈ {0,1}, IH does not depend on which letter is used.)

**Block counts.** For a word w let N_b(w) be the number of letters b in it. A rule is *APC* ("affine phase counting") if N_b(w(q,a)) = α₀ + α₁[a=b] + α₂q for all q,a, equivalently ε = [N_b(w(0,b)) − N_b(w(0,b′))] − [N_b(w(1,b)) − N_b(w(1,b′))] = 0 (for K, b = 2: ε = 0 − (2 − 1) = −1). It is *PC* if moreover α₁ = 0 for some choice of letter b ("phase-only counting").

---

## 2. Theorem S: 42 Sturmian siblings

**PCO-1.** A rule has property PCO-1 for the letter b and phase s* if the blocks w(s*,1), w(s*,2) each contain exactly one b, at the same offset from the start (*start mode*, 1-based offset o) or at the same offset from the end (*end mode*, offset o′ ≥ 0 from the last letter), and the blocks of the other phase contain no b. Among the 4262 aperiodic rules exactly 54 have PCO-1 (reproduced by `check.sh`); 42 of them are *open* (δ = L_b − L_{b′} = ±1) and 12 are *closed* (lengths (1,3)/(3,1)). Theorem S concerns the 42 open ones (listed in `data/sturm42_rules.txt`; `data/sturm42_rules_words.txt` gives the words).

**Data.** Put (e,f) = (s*−2, o) in start mode and (s*−1, −o′) in end mode. The read i = 2j+e+1 (start mode) or 2j+e (end mode), j ≥ 1, has phase s*, so the b-positions of the output are exactly {P(2j+e)+f : j ≥ 1}. Let c ∈ (0,1/2) be the root of 2δc² + 2ℓc − 1 = 0, i.e. λ := ℓ+δc = (ℓ+√(ℓ²+2δ))/2 and c = 1/(2λ). Let
 h = (1 − eℓ − f − ce)/(1+c) if δ = +1, and h = (eℓ + f − ce)/(c−1) if δ = −1.

> **Theorem S.** Take an open rule with PCO-1 and the data above. Suppose 0 ≤ ch < 1 (the *lower case*) or 0 < ch ≤ 1 (the *upper case*), and, if δ = +1, that 2ck − h ∉ ℤ for every k ≥ 1. Then the word y with D_b(m) = ⌊c(m+h)⌋ (lower case) or ⌈c(m+h)⌉ − 1 (upper case) is a fixed point of the rule. Moreover if the rule's generated fixed point x agrees with y on positions 1..r, where P(r) ≥ r+1, then x = y. For all 42 open PCO-1 rules the hypotheses hold (exact arithmetic in ℚ(c)), the generator's fixed point is y, and consequently x is a Sturmian word.

*Proof.*
1. *Jumps.* As 0 < c < 1 and D_b(0) = 0, D_b grows by 0 or 1 at each step. The k-th b of y is at n_k = ⌈k/c − h⌉ (lower) or n_k = ⌊k/c − h⌋ + 1 (upper), k ≥ 1.
2. *The rule applied to y.* Let Y be the concatenation of w(q_i,y_i). Its block ends are P_y(i) = ℓi + δD_b(i). By PCO-1 its b-positions are P_y(2k+e) + f, k ≥ 1.
3. *Identity P_y(2k+e)+f = n_k.* The quadratic gives 1/c = 2ℓ + 2δc.
 - δ = +1: the choice of h gives c(e+h) = 1 − h − ℓe − f. Lower case: P_y(2k+e)+f = 2ℓk + ℓe + f + ⌊2ck + c(e+h)⌋ = 2ℓk + ⌊2ck−h⌋ + 1, while n_k = 2ℓk + ⌈2ck−h⌉; these agree iff 2ck − h ∉ ℤ. Upper case: the same computation gives 2ℓk + ⌈2ck−h⌉ against 2ℓk + ⌊2ck−h⌋ + 1, under the same condition.
 - δ = −1: the choice of h gives c(e+h) = h + ℓe + f. Lower case: P_y(2k+e)+f = 2ℓk + ℓe + f − ⌊2ck + c(e+h)⌋ = 2ℓk − ⌊2ck+h⌋ = ⌈2ℓk − 2ck − h⌉ = n_k with no condition. Upper case: both sides equal 2ℓk − ⌈2ck+h⌉ + 1.
4. *Fixed point.* Y and y are words over {1,2} with the same b-positions, so Y = y.
5. *Uniqueness.* All lengths are ≥ 1, so P(n) − n is nondecreasing. If x and y agree on 1..n with n ≥ r, they agree on blocks 1..n, which cover 1..P(n) ⊇ 1..n+1. Induct.
6. *The 42 rules.* The hypotheses are checked in exact arithmetic in ℚ(c) (`code/params.py`). For δ = +1 the condition 2ck − h ∈ ℤ can hold for at most one k (the √-parts must cancel, which fixes k) and no k ≥ 1 occurs for any of the 42. The generated fixed point equals the lower word for 6 rules, the upper word for 6, and both for the 30 rules with no integer point, verified to 10⁶ letters in exact integer arithmetic (`code/beatty.c`, output in `expected/`); the uniqueness step needs only r ≤ 2. ∎

*Remark (second fixed points).* The theorem identifies the *generator's* fixed point. It does not say the rule has only one fixed point: among the 12 rules with an integer point (δ = −1), in the 4 whose integer point is at m = 1 (T2409, T25368, T31413, T68466) both the lower and the upper Beatty word are fixed points; they differ in the first two letters and the generator's start convention (prefer letter 1) selects one. In the other 8, whose integer point is at m = 0 (T1821, T11184, T16593, T30237, T33600, T49008, T50871, T84930), the two words differ only in the first letter and only the generator's word is a fixed point. (Corrected in v1.1; Theorem S is unaffected.)

| (ℓ, δ) | λ (root of) | c | rules |
|---|---|---|---|
| (1, +1) | (1+√3)/2 (2x²−2x−1) | (√3−1)/2 ≈ 0.3660 | 4: T1230, T10590, T24909, T41874 |
| (2, −1) | 1+√2/2 (2x²−4x+1) | 1−√2/2 ≈ 0.2929 | 8: T1821, T2409, T11181, T11184, T16593, T16635, T25368, T33600 |
| (2, +1) | 1+√6/2 (2x²−4x−1) | √6/2−1 ≈ 0.2247 | 14 |
| (3, −1) | (3+√7)/2 (2x²−6x+1) | (3−√7)/2 ≈ 0.1771 | 16 |

(ℓ,δ) = (1,+1),(2,±1),(3,−1) are the only cases with L_b ∈ {1,2,3} and |δ| = 1. In each case ℓ²+2δ ∈ {3,6,2,7} is not a square, so c, λ are quadratic irrationals.

**Corollary S1 (IH with logarithmic error).** For the 42 rules, Δ_b(m) = Σ_{k≤D_b(m)} (−1)^{n_k−1}. With t = λk − h/2, n_k = ⌈2t⌉ is odd iff {t} ∈ (0,1/2] (lower case; in the upper case ⌊2t⌋+1 is odd iff {t} ∈ [0,1/2)). So Δ_b(m) is a Birkhoff sum of a centred indicator of an interval of length 1/2 for the rotation by λ mod 1. Since λ is a quadratic irrational its partial quotients are bounded, and the Ostrowski expansion with the Denjoy–Koksma inequality (variation 4) gives |S_N| ≤ 4Σa_i = O(log N); as D_b(m) ≤ m, |Δ_b(m)| = O(log m). Hence IH holds with a rate, and the density of b exists and equals c. By Kesten's theorem the error is unbounded since 1/2 ∉ ℤ + λℤ. (Numerically, max_{m≤10⁷}|Δ_b(m)| ≤ 0.52 log₂ m for five rules tested by the referee; for K itself the same quantity is about 0.2√m.)
(The standard citations, Denjoy–Koksma, Ostrowski and Kesten, are applied correctly and not re-proved.)

**Distinct sequences.** The 42 rules are 21 letter-exchange pairs and give **8 distinct sequences** up to shift, complement and finite change: by (ℓ,δ): 1 sequence from 4 rules, 1 from 8, 3 from (6,2,6), 3 from (8,4,4). Sequences of equal slope differ in the intercept h. One of the 8 (class of T1821, T2409, T11181, T11184, T16593, T16635, T25368, T33600) is also the fixed point of two *state-blind* rules, i.e. of plain substitutions (T15366 = 2,221/2,221 and T57918 = 112,1/112,1): for slope (2,−1) the Sturmian word is a substitution fixed point. T1821 and T2409 give the same sequence up to a shift of one. See §5.

---

## 3. Theorem W: 126 PC tier-3 siblings

**The rules.** *Tier 3* here means the 160 aperiodic APC rules that are not Sturmian and not "readable" (a rule is readable if its phase is a continuous function of the word; not used below). All 160 have L ∈ {2,3}, δ = ±1, α₂ = ±1 and P(n) ≥ 2n. The 126 of them that are PC, split into 12 (*3a*) and 114 (*3b*), are listed in `data/pc_3a.txt` and `data/pc_3b.txt` (b = 2). Theorem W holds for these 126 rules.

**Constants.** ρ is the root in (0,1) of δρ² + (ℓ−α₁)ρ − (α₀ + α₂/2) = 0 (so ρ ∈ ℚ(√d) with d ∈ {6,7} in 3a and d ∈ {3,10} in 3b), λ = ℓ+δρ, κ = α₁ − δρ, g(m) = D(m) − ρm (the discrepancy). N(κ) = ±1/2 in 3a, ±3/2 in 3b. For T20148 = 11,111/12,211: b = 2, α = (0,0,1), ℓ = 2, δ = 1, ρ = √6/2 − 1, κ = −ρ.

> **Theorem W.** For each of the 126 rules the fixed point x satisfies IH: Δ_b(m) = o(m). More precisely, there is a compact window W₁ ⊔ W₂ (in ℝ for 3a, in ℝ × O_v for 3b, O_v the ring of integers of the completion at a place v above 3) such that x_{m+1} is determined by the position of −m(ρ,ρ_v) in the compact group 𝕂 = (ℝ × O_v)/ℤ(1,1) (𝕂 = ℝ/ℤ for 3a) outside a set of m of density 0.

### 3.1 Lemma 1 (exact recursion) [all APC rules]

Let n ≥ 0, q = n mod 2, a = x_{n+1}, 0 ≤ r < L_a. Then x_{P(n)+r+1} = w(q,a)_{r+1} and
 g(P(n)+r) = κ·g(n) + t(q,a,r), t(q,a,r) = −α₂q/2 + N_b(w(q,a)[1..r]) − ρr.
*Proof.* D(P(n)) = Σ_{i≤n} N_b(w(q_i,x_i)) = α₀n + α₁D(n) + α₂⌊n/2⌋, ⌊n/2⌋ = n/2 − q/2, P(n) = ℓn + δD(n). Hence g(P(n)+r) = (α₁−δρ)D(n) + (α₀ + α₂/2 − ℓρ)n + t, and the quadratic gives α₀ + α₂/2 − ℓρ = δρ² − α₁ρ = −ρκ. So g(P(n)+r) = κ(D(n) − ρn) + t. ∎ Only the minimal polynomial of ρ is used, so the identity holds in every archimedean or p-adic embedding of ℚ(ρ).

**Reductions R1, R2.** *Descent:* given m ≥ 1 let n satisfy P(n) ≤ m < P(n+1) and set m₁ = n ≤ m/2 (as P(n) ≥ 2n). Iterating, g(m) = Σ_{i<J} κ^i t_i with |t_i| ≤ T := max|t| and J ≤ 1 + log₂m (g(0) = 0). (R1, density) If D(m)/m → ρ* then dividing the identity D(P(n)) = α₀n + α₁D(n) + α₂⌊n/2⌋ by P(n) gives the IH quadratic for ρ*. If |κ| > 1 then |g(m)| ≤ Cm^{log₂|κ|}, and |κ| ≤ 1.436 < 2 in tier 3, so D(m)/m → ρ. (R2, bounded discrepancy) For PC rules |κ| = ρ_b < 1 (take the letter b with α₁ = 0), so g is bounded; e.g. for T20148, −0.8285 ≤ g(m) ≤ 0.4615 (exactly: −7/5 + 7√6/30 ≤ D₂(m) − ρm ≤ −3/5 + 13√6/30).

### 3.2 Lemma 2 (window)

Assume |κ| < 1 (all 126). Let (W₁,W₂) be the unique non-empty compact solution of the graph-directed iterated function system
 W_c = ⋃ { f_{q,a,r}(W_a) : w(q,a)_{r+1} = c }, f_{q,a,r}(s) = κs + t(q,a,r) (translations in ℝ, or in ℝ × O_v for 3b).
It exists by the standard theory (Mauldin–Williams; Hutchinson in the single-set case). Then g(m) ∈ W_{x_{m+1}} for every m ≥ 0.
*Proof.* Base m = 0: x₁ is the first letter of w(0,x₁) and t(0,x₁,0) = 0, so s ↦ κs maps W_{x₁} into itself and its fixed point 0 = g(0) lies in W_{x₁}. Step m ≥ 1: write m = P(n) + r with n < m (this needs L ≥ 2); then g(m) = f_{q,a,r}(g(n)) ∈ f_{q,a,r}(W_{x_{n+1}}) ⊂ W_{x_{m+1}}. ∎ (It holds for any fixed point of the rule.)

For T20148 the system has 10 maps of ratio κ; the incidence matrix is [[3,5],[1,1]] with Perron–Frobenius root 2+√6 = 1/|κ|.

### 3.3 Lemma 3 (covering)

Since g(m) ≡ −ρm (mod 1) and ρ is irrational, the projection π of W₁ ∪ W₂ to the torus contains the dense orbit {−ρm}; it is compact, hence all of 𝕋; so Leb(W₁) + Leb(W₂) ≥ 1. (In 3b, the same argument on 𝕂, which is cocompact: ℤ(1,1) is discrete with fundamental domain [0,1) × O_v, so 𝕂 is a compact group with Haar measure Leb × Haar_v of total mass 1.)

### 3.4 Lemma 4 (null overlaps: the computer-assisted step)

**Claim.** W_c ∩ (W_{c′} + k) is Haar-null for every (c,c′,k) ≠ (c,c,0), k ∈ ℤ (k(1,1) in 3b).

*Boundary graph.* Vertices are triples (a,a′,z) standing for I = W_a ∩ (W_{a′} + z). Expanding both sides by the set equation gives edges (a,a′,z) → (a_i, a′_j, (t_j + z − t_i)/κ), one for each pair of maps i into a and j into a′, and I_v ⊂ ⋃_{v→v′} f(I_{v′}); hence h ≤ |κ|·A·h for h_v = Haar(I_v), where **A_{vv′} is the number of distinct maps producing the edge (multiplicity, not 0/1 adjacency)**. Pruning uses only necessary conditions for I_v ≠ ∅: z ∈ hull(W_a) − hull(W_{a′}) (for 3b also an exact 3-adic residue test z mod π^R ∈ S_a − S_{a′}, with residue sets S_c obtained by monotone outer iteration) and removal of vertices with no infinite forward path (a non-empty I_v has a non-empty successor). The graph is finite since 1/κ contracts at the conjugate embedding and at 2.
*Criterion.* If no start vertex reaches a diagonal vertex (c,c,0) and θ·sr(A) < 1, where θ = |κ| (3a) and θ = |κ|·mod_v(κ) = |κ|/3 (3b; the Haar module of s ↦ κs on ℝ × K_v is |κ|_∞·|N(κ)|₃ = |κ|/3, split: |κ_v|₃ = 1/3, ramified: |N(κ)|₃ = |3/2|₃ = 1/3), then h ≤ (θA)^n h → 0.
*Exact certificate.* Everything that decides the verdict is exact: arithmetic in ℚ(√d) with a sign test; the hulls of the window solved exactly (policy iteration on the min/max Bellman system, then the fixed point verified exactly; the Bellman map is a |κ|-contraction, so the verified fixed point is the hull); residues mod π^R; and the spectral condition by an exact positive vector u with θ(Au)_v < u_v for every v (Collatz–Wielandt). `code/wcert.py` implements this; its output for all 126 rules is `expected/cert_3a.txt`, `expected/cert_3b.txt`; every line ends "=> NULL".

| class | rules | place | boundary graph | criterion θ·sr |
|---|---|---|---|---|
| 3a, d=6 | 6 | real | 10 vertices (T20148) | 0.5426 |
| 3a, d=7 | 6 | real | 8 vertices | 0.4276 |
| 3b split, d=10 | 34 / 4 / 4 / 6 | above 3 | 6–36 vertices | 0.5811 / 0.7344 / 0.7965 / 0.8082 |
| 3b ramified, d=3 | 48 / 6 / 6 / 6 | above 3 | 15–44 vertices | 0.6340 / 0.8189 / 0.8248 / 0.8635 |

For T20148 the boundary graph has 10 vertices, characteristic polynomial x⁶(x−1)(x+1)(x²−2x−1), sr = 1+√2, so |κ|·sr = 0.5426 < 1, and the window boundary has box dimension log(1+√2)/log(2+√6) = 0.5904. The worst value over all 126 is 0.8635. The certificate is robust: R = 3, 4, 6 give identical verdicts for 3b. It is not issued for IH-failing controls (readable IH-failing rules give OVERLAP or no contraction).

### 3.5 Proof of Theorem W

*Coding.* By Lemmas 3–4 the projection W₁ ⊔ W₂ → 𝕂 is injective off the closed null set B = ⋃_{(c,c′,k)≠(c,c,0)} π(W_c ∩ (W_{c′} + k)) (a finite union of compacts), and Haar(W₁) + Haar(W₂) = 1. By Lemma 2, whenever −m(ρ,ρ_v) ∉ B, x_{m+1} = c ⟺ −m(ρ,ρ_v) ∈ π(W_c). The rotation by (ρ,ρ_v) on 𝕂 is uniquely ergodic (§3.6(c)); B is closed and null, so limsup (1/N)#{m ≤ N : −mρ ∈ B} ≤ Haar(B) = 0 (unique ergodicity and the portmanteau theorem), i.e. the exceptional m have density 0.
*IH.* ∂π(W_b) ⊂ π(W_b) ∩ π(W_{b′}) ⊂ B (two closed sets covering 𝕂), so 1_{π(W_b)} is continuous off the null closed set B. With F(e,y) = (−1)^e·1_{π(W_b)}(y) on ℤ/2 × 𝕂 we have Δ_b(m) = Σ_{j<m} F(j,−jρ) + O(#exceptional j < m). The rotation by (1,−(ρ,ρ_v)) on ℤ/2 × 𝕂 is uniquely ergodic (its only possible eigen-relation is 2kρ ∈ ℤ, excluded by irrationality), F is Riemann-integrable and ∫F = 0 (the two parity classes give opposite signs). By unique ergodicity and the Riemann-integrability criterion, Δ_b(m) = o(m). ∎

### 3.6 Details for 3b (the real × 3-adic window)

For the 114 rules in 3b the multiplicity of the real system is 3, so ℝ alone does not suffice and the window lives in ℝ × O_v with v a place above 3 at which κ contracts (the normalised module of κ_v is 1/3 for all 114, so the multiplicity in ℝ × K_v is 3 × (1/3) = 1). Lemmas 1–4 carry over with these four facts, each checked:
(a) *Cocompactness.* ℤ(1,1) is discrete and cocompact in ℝ × O_v (fundamental domain [0,1) × O_v), so 𝕂 is a compact group with Haar measure Leb × Haar_v of mass 1.
(b) *Haar scaling.* s ↦ κs + t scales Haar measure on ℝ × K_v by |κ|_∞·|N_{K_v/ℚ₃}(κ)|₃ = |κ|/3. This gives θ = |κ|/3 and multiplicity 1.
(c) *Unique ergodicity of the translation by (1,(ρ,ρ_v)) on ℤ/2^k × 𝕂^{(k)}, 𝕂^{(k)} = (ℝ × O_v)/2^kℤ(1,1).* A character trivial on the lattice has e(2^kξ) equal to a 3-power root of unity, so ξ ∈ ℚ; then ξρ ∈ ℚ forces ξ = 0; then a 2-power root of unity times a 3-power root of unity equal to 1 forces both to be 1; then the character is trivial on ℤ₃ + ℤ₃ρ_v = O_v. The last step needs that {1,ρ_v} generates O_v: automatic when 3 splits (O_v = ℤ₃, d = 10), and checked for all 66 ramified rules (d = 3: the √3-coefficient of ρ is a 3-unit).
(d) *Riemann integrability in 𝕂.* ∂π(W_b) ⊂ π(W_b) ∩ π(W_{b′}) ⊂ B as in ℝ, with B Haar-null by the certificate.
In 3b the integer k of Lemma 4 ranges over k(1,1), k ∈ ℤ; the vertex z has a real and a v-adic coordinate and both tests are applied. The translations t and ρ_v lie in O_v (asserted for all 114 in the code).

### 3.7 Hypotheses actually used

|κ| < 1 (3a) or |κ| < 1 with module 1/3 at v (3b), verified exactly; ρ ∉ ℚ (d ∈ {3,6,7,10}, squarefree, ≠ 1); translations in O_v; {1,ρ_v} generates O_v (ramified case); L ≥ 2; null overlaps (the certificate). None of the usual Rauzy-fractal hypotheses (primitive substitution, unimodular Pisot number, irreducibility, strong coincidence) is used: the window is built directly from the exact recursion.

---

## 4. Imported theorems

1. *Graph-directed IFS attractors*: existence and uniqueness of a non-empty compact solution for contractions on a complete metric space: R. D. Mauldin, S. C. Williams, *Hausdorff dimension in graph directed constructions*, Trans. Amer. Math. Soc. 309 (1988), 811–829; J. E. Hutchinson, *Fractals and self similarity*, Indiana Univ. Math. J. 30 (1981), 713–747 (single-set case).
2. *Unique ergodicity of a rotation on a compact metrisable abelian group* iff minimal iff no non-trivial character is 1 at the generator: P. Walters, *An Introduction to Ergodic Theory*, Springer GTM 79 (1982), Ch. 6 (rotations of compact groups); L. Kuipers, H. Niederreiter, *Uniform Distribution of Sequences*, Wiley (1974), Ch. 4.
3. *Averages of functions continuous almost everywhere* on a uniquely ergodic system (μ-continuity sets): Kuipers–Niederreiter, Ch. 3 §1.
4. For Corollary S1: the Ostrowski expansion and the Denjoy–Koksma inequality (Kuipers–Niederreiter, Ch. 2), and H. Kesten, *On a conjecture of Erdős and Szüsz related to uniform distribution mod 1*, Acta Arith. 12 (1966/67), 193–212 (bounded remainder sets for rotations).
These are textbook or standard results and are applied as stated. (A systematic prior-art check for Theorems S and W has not been done.)

## 5. Counting distinct sequences

Many rules generate the same sequence up to shift, complement and finite change. Say x ~ y if there is an integer c such that x_n = y_{n+c} for all large n, or x_n is the complement of y_{n+c} for all large n. This is an equivalence relation. `code/tcls.py` (with `TCLS_ALL=1`, exhaustive pairwise comparison) tests it only for |c| ≤ 5000 and on finite windows; it confirms a relation on ≥ 10⁵ consecutive letters. Result: the 42 Sturmian rules form **8 classes** (sizes 2, 4, 4, 4, 6, 6, 8, 8), and the 126 PC tier-3 rules form **55 classes** (sizes 1×14, 2×31, 3×3, 4×2, 5×2, 7×2, 9×1). Without a bound on c a finite test can report a wrong shift: with the letters exchanged, T101697 agrees with T20184 at the shift c = −86,328 on the 227,304 letters from n = 86,329 to n = 313,632, and not at the next one. (These two words are equivalent, at the shift c = 1.) The relations found are small (mostly |c| ≤ 2). This is a computation on finite windows. Both numbers are proved below, without using this test. IH itself is proved for each rule (it is a statement about each rule's own phases), so the counts only say how many distinct sequences the theorems cover.

**Proposition 5.1.** The fixed points of the 42 rules of Theorem S form exactly 8 classes of ~.

*[Added in version 2; checked by a separate reader.]* By Theorem S, for each rule there are a letter b, a slope c and an intercept h, with c and ch in one real quadratic field, such that D_b(m) = ⌊c(m+h)⌋ for all m ≥ 0, or D_b(m) = ⌈c(m+h)⌉ − 1 for all m ≥ 0. Both forms occur: 30 rules have both, 6 only the first, and 6 only the second (T1821, T25368, T30237, T33600, T68466, T84930). As c is irrational, c(m+h) is an integer for at most one m, so the two formulas give words that differ in at most two letters. Up to a finite change we may therefore use the first formula for every rule. In all 42 cases c < 1/2 (the largest is (√3−1)/2 = 0.3660…). Exchange the letters if necessary so that b = 2.

**Lemma 5.2.** Two such sequences, taken up to finite changes, with data (c, h), (c′, h′) are equivalent if and only if c = c′ and ch − c′h′ ∈ ℤ + cℤ.

*Proof.* Equivalent sequences have the same letter frequencies, up to an exchange of the letters. The frequencies c, c′ of the letter 2 are both below 1/2, so no exchange occurs and c = c′. If x_n = y_{n+k} for all large n, then ⌊cn + ch⌋ − ⌊cn + ck + ch′⌋ is constant for large n. If ch and ck + ch′ are different mod 1, this difference takes two values infinitely often, because the points cn mod 1 of every tail are dense. So ch − ch′ ∈ ck + ℤ. Conversely, if ch = ch′ + ck + j with integers k, j, the two floor sequences differ by the constant j. ∎

*Proof of Proposition 5.1.* `code/sturm_classes.py` applies Lemma 5.2 in exact arithmetic to the 42 pairs (c, ch) given by `code/params.py`. It finds 8 classes: one with 4 rules (ℚ(√3)), one with 8 rules (ℚ(√2)), three with 6, 2, 6 rules (ℚ(√6)) and three with 8, 4, 4 rules (ℚ(√7)). ∎

**Theorem 5.3 (computer-assisted).** The fixed points of the 126 rules of Theorem W form exactly 55 classes of ~. None of them is a class of a Sturmian sequence of Theorem S. So the 168 rules give exactly 63 sequences up to ~.

*[Added in version 2. Each part of the proof was checked by a reader who did not write it, and the counts were found by two separately written programs.]*

*Conventions.* The letter 2 has an irrational frequency ρ. If ρ > 1/2, exchange the letters, so ρ < 1/2; the complement of a fixed point is a fixed point of the complementary rule, and the window of this rule for the letter c is −W_{3−c}, so Theorem W and its certificates carry over. After this, equivalent sequences have the same ρ and no exchange is needed between them. Write D_x(n) for the number of 2s in x₁…x_n, P_x(n) for the length of the first n blocks, and g_x(n) = D_x(n) − ρn. Every block has 2 or 3 letters, so P_x(n) ≥ 2n and P_x(n+1) ≥ P_x(n) + 2. Rules with the same ρ have the same lengths L₁, L₂ (checked). For t ≥ 2 let F_t(x) be the smallest set of t-letter words that contains x₁…x_t and, with each word, all t-letter factors of its image in both phases. It contains every t-letter factor of x: one that starts at p ≥ 2, in block n, lies in the image of the t letters starting at n, and n < p because 2(n−1) < p. For t = 1 take both letters.

**Offset.** If D_x(n) − D_y(n+k) = j, then P_y(n+k) − k − P_x(n) = s, where s = L₁k − (L₂ − L₁)j − k. So as long as this difference is j, blocks of x and y with corresponding indices keep a fixed offset s.

**Lemma 5.4.** Let W₁, W₂ ⊂ ℝ be the real windows of §3.2 (for 3b, the real projections). For c = 1, 2 the limit values of g_x(m), as m → ∞ through the m with x_{m+1} = c, are exactly the points of W_c.

*Proof.* Work in E = ℝ (3a) or E = ℝ × O_v (3b), with the windows W_c there; projecting to ℝ at the end gives the claim, because the projections are compact and satisfy the real set equation. Limit values lie in W_c by Lemma 2. Conversely, countably many translates of W₁ ∪ W₂ cover E (Lemma 3), so by Baire's theorem one window has an interior point. The set equation of each window uses the other window (checked), and its maps are open contractions. So both windows have interior points, every point of W_c lies in arbitrarily small images of W₁ or W₂ inside W_c, and W_c is the closure of its interior. Let U ⊂ W_c be non-empty and open in E. The set B of §3.5 is closed and null, so U contains a non-empty open set U′ with π(U′) ∩ B = ∅. The orbit −m(ρ, ρ_v) enters the open set π(U′) for infinitely many m, because the rotation is minimal. For such m the point g(m) (in 3b with its 3-adic coordinate) lies in W_{x_{m+1}} and has the same projection as some u ∈ U′ ⊂ W_c. As π(u) ∉ B, x_{m+1} = c and g(m) = u ∈ U. ∎

**Step 1: at most 55 classes.** Let x, y be two of the sequences and k, j integers, with x_n = y_{n+k} for n₀ ≤ n ≤ N and D_x(n₀) − D_y(n₀+k) = j. Then the difference is j for n₀ − 1 ≤ n ≤ N, and the offset there is s. Suppose that for some h, for both phases and for every word in F_{2h+1}(x), the middle block of x is covered by the 2h+1 blocks of y written by the same letters at offset s, and agrees with them. Then blocks n₀+h, …, N−h of x agree with y. If P_x(n₀+h−1) ≤ N and N > 2h, this extends the agreement to P_x(N−h) ≥ 2(N−h), which is at least N + 1; by induction it holds for all n ≥ n₀. The program verifies this for 71 pairs (rule, representative), with h ≤ 1, n₀ ≤ 6 and |k| ≤ 2. The 126 − 71 = 55 representatives remain.

**Step 2: the shift is forced.** Suppose x_n = y_{n+k} for all large n. Then D_x(n) − D_y(n+k) is a constant j for large n, and g_x(n) = g_y(n+k) + kρ + j. By Lemma 5.4, W_c(x) = W_c(y) + kρ + j for c = 1, 2. The four end points min W_c, max W_c solve a system of max/min equations with contraction ratio |κ| < 1. The program solves it exactly in ℚ(√d) and checks the solution in every equation. Of the 1485 pairs of representatives, 924 have different ρ. For 492 more, the four end points do not differ by one number of ℤ + ρℤ. These 1416 pairs are not equivalent. For the other 69 pairs the common difference determines (k, j), as ρ is irrational.

**Step 3: no last mismatch.** Take one of the 69 pairs with its (k, j), and suppose x ~ y. Let M be a last mismatch: x_M ≠ y_{M+k} and x_n = y_{n+k} for all n > M. The difference of the counts is j for all n ≥ M, so the ends of block M of x and block M+k of y have offset s. Blocks M and M+k are written by different letters, the blocks to their right by equal letters. Start from all pairs of t-letter words with this property, one in F_t(x) and one in F_t(y), for both phases of M and with the phase of y shifted by k. Compare the two sequences where both are known, and extend both to the left letter by letter, using all letters allowed by F_t(x) and F_t(y). For each of the 69 pairs there are t ≤ 6 and d ≤ 7 such that no choice survives d extensions. So x and y disagree at a position inside the blocks of x with index at least M − d, that is, at a position greater than P_x(M−d−1). If P_x(M−d−1) ≥ M, this contradicts the choice of M.

Now suppose m is any mismatch with m ≥ d + 2 + |k| and P_x(m−d−1) ≥ m. If x ~ y, there is a last mismatch M ≥ m, and P_x(M−d−1) ≥ M holds too, because P_x grows by at least 2 at each step. This is a contradiction, so x and y are not equivalent. The program finds such an m ≤ 25 for each of the 69 pairs. So there are exactly 55 classes.

**Step 4: no Sturmian class.** For a Sturmian sequence with D(m) = ⌊c(m+h)⌋ or ⌈c(m+h)⌉ − 1, the limit values of D(m) − cm fill an interval of length exactly 1. The slopes are below 1/2 on both sides, so equivalence means equal slopes and translates the set of limit values. For a tier-3 sequence this set is W₁ ∪ W₂, by Lemma 5.4. Forty-eight of the 126 rules have ρ = 2 − √10/2, which is not one of the four Sturmian slopes. For the other 78 the length max(W₁ ∪ W₂) − min(W₁ ∪ W₂) is one of (1+√7)/3, (4+√6)/5, √3, 2, (3+√3)/2, 1+√3, 3, and never 1. ∎

*Remark.* Step 3 is needed. In 6 of the 69 pairs the two sequences are fixed points of the same rule. The two fixed points of 112,21/111,11 differ at only 24 of the first 60,000 letters, but at infinitely many.

*Computation.* `code/classes.py` (exact arithmetic, standard library, about 12 seconds) finds the classes and performs all checks of Steps 1 to 4. It does not use the finite test. A separately written program gives the same counts. The bound “at most 55” (Step 1) uses only this program. The bound “at least 55” and Step 4 use Lemma 5.4, hence Theorem W, and so they also rest on the certificates of `code/wcert.py`.

## 6. What is not claimed

- Nothing here concerns K. For K (b = 2, ε = −1, ρ = 1/2, κ = 0) the identity of Lemma 1 acquires the hidden parity: g(P(n)) = −(n mod 2)/2 − Δ(n)/2 exactly. Here g(m) = #₂(m) − m/2 is half of the excess of 2s over 1s. A compact window for K would therefore force Δ_K to be bounded. Then g would be bounded at every P(n), hence everywhere, since P(n+1) − P(n) ≤ 2. This is impossible: the excess of 2s over 1s in prefixes of K is unbounded (`results/discrepancy/range-theorem/NOTE.md`). (Numerically max|Δ_K| ≈ 0.2√m up to 10⁷.) The route of §3 is structurally inapplicable to K (and to all rules with ε ≠ 0, "tier 4"); this is a statement about the method.
- The 34 tier-3 rules that are APC but not PC ("3c", |κ| ∈ {1.293, 1.436}) are not covered: the density exists with a power rate, but IH is only numerical.
- Rates for Δ_b in Theorem W (sketched as O(m^{0.59+o(1)}) for T20148) are not proved here.
- The sources also prove deep column independence (the parity vector (M, P(M), …) mod 2 equidistributes jointly with the local word) for these rules; it is not part of this note.
- The 54 PCO-1 rules include 12 closed rules (lengths (1,3)/(3,1)) that are not covered.

## 7. Computations

`./check.sh` (about three minutes; Python 3 with NumPy and a C compiler) reproduces: the enumeration of the 7056 rules and the 54 PCO-1 aperiodic ones (`code/rgen.c`); the exact Beatty identification for the 42 open rules to 10⁶ letters (`code/params.py`, `code/beatty.c`); the exact boundary-graph certificates for the 126 PC rules (`code/wcert.py`); the 8 classes of Proposition 5.1 in exact arithmetic (`code/sturm_classes.py`); the exact classification of Theorem 5.3, 8 + 55 = 63 classes (`code/classes.py`); the tail-class counts 8 and 55 on finite windows (`code/tg.c`, `code/tcls.py`). Outputs are diffed against `expected/`.
