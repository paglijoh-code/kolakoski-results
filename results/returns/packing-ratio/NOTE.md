# The packing ratio of the Kolakoski tree: almost sure constancy, lower bounds, and an exponential alternative

**Author:** Johnny Paglino

**Abstract.** Let K = 1,2,2,1,1,2,1,2,2,1,… be the Kolakoski sequence. Expanding the run-length structure of K gives a tree of "types", each type (a letter and a binary phase ray) having one or two children. To each type attach the minimum cost u of a cut meeting every descending path, and the maximum cost l of an antichain of doubles, both normalised by powers of 3/2; the *packing ratio* is r = l/u on doubles (types with letter 2). We prove that for almost every phase ray the ratio equals a single extended constant R = C/c, the ratio of the global upper and lower length distortions; that R > 4.1101; that every double has ratio at least 3.0144 (computer-assisted), and in fact at least 3.5 (Section 6); and an *exponential alternative*: below R, bounded packing ratios have exponentially small probability, so to prove R finite it suffices to rescue 2^{n−o(n)} of the 2^n starting phases at one fixed cost bound. None of this decides whether the density of 2s in K is 1/2 (Keane's conjecture); it is a reformulation of a sufficient condition for uniform balance of all smooth words, with unconditional lower bounds on the relevant ratios.

**Status:** Version 1.2. Proved for Theorems 1 and 4; computer-assisted for Theorems 2, 3, 5 and 6; independently refereed (blind); computations rerun. The remark after Theorem 2 (R > 4.1101) was added in version 1.1 and checked by a separate reader.

**Disclosure:** This result was discovered with AI research tools, directed by the author. The proof was checked by an independent blind AI referee and all computations were rerun.

---

## 1. Setup

K = K₁K₂… = 1221121221…, indexed from 1, with P(m) = K₁+…+K_m and λ = 3/2.

A *type* is e = (a, x), a ∈ {1,2} a letter and x ∈ {0,1}^ℕ a phase ray, encoded as the bit a−1 followed by x; a *double* has a = 2. For i = 1,2 define on finite binary prefixes g_i(b, y) = (1−b, g_{1+b}^{i} y) (a permutation of prefixes at each depth; extended to rays). Put v = 1 + x₀. The ordered list τe of *children* of e consists of (v, σx) (σ the shift of rays) and, if a = 2, also (v, g_v σx). The first child deletes one typed bit. Iterating τ by concatenation spells successive run expansions, the bits of x specifying the initial letter at each level; no expansion contains a triple.

For K itself let e(m) = (K_{m+1}, (P^j(m) mod 2)_{j≥0}). The children of e(m) are exactly the types of the cuts P(m), …, P(m+1) − 1. Hence the all-one root o = e(1) has as its height-j row the cuts 1,…, N_j = P^j(2) − 1; these rows exhaust the positive cuts, and N_{j+1} ≤ 2N_j.

Count positions with multiplicity and put

 Tf(e) = λ^{-1} Σ_{y∈τe} f(y),  W_n = T^n 1,  C = sup_{n,e} W_n(e),  c = inf_{n, e double} W_n(e),  R = C/c

(n ≥ 0 included; R = ∞ if C = ∞ or c = 0). A vertex at depth j has weight λ^{-j}. Let

 u₀ = 1, u_{n+1} = min(1, Tu_n);  l₀ = 1_{double}, l_{n+1} = max(1_{double}, Tl_n).

Then u_n is the minimum weight of a cut meeting every descending path by depth n and l_n the maximum weight of an antichain of doubles by depth n. u_n decreases to u, l_n increases to l. On doubles put r_n = l_n/u_n, r = lim r_n (= ∞ if u = 0 or l = ∞), and A = min over doubles of r (minimum exists in the extended sense by lower semicontinuity and compactness). The r_n are cylinder functions (depending on finitely many typed bits), increasing in n.

**Facts used.**

(F1) If R < ∞ then, partitioning the leaves at depth n under a minimising cut or a maximising packing, c·l_n ≤ W_n ≤ C·u_n; in particular r ≤ R on doubles.

(F2) On any double and for n ≥ 2 the tile contains both letters and no 111, so its length is at most five times the number of doubles; hence u(e) ≤ W_n(e) ≤ 5 l(e) for doubles e and n ≥ 2.

(F3) Let π be the fair product measure on typed bits and F_j the σ-algebra of the first j bits. Then E_π[T^j f | F_j] = W_j ∫ f dπ. (The first j bits determine the path list at height j; along each path the unused bits undergo a prefix permutation, hence keep a fair marginal; no independence among paths is needed. T preserves integrals, and the W_j form a martingale. Any two nonnegative integrable fixed functions of positive integral are proportional, by convergence of conditional means; null sets pull back to null sets on individual branches.)

## 2. Almost sure constancy: r = R

**Theorem 1.** The increasing ratios r_n on doubles converge π-almost surely to the extended constant R. Consequently sup over doubles of r equals R. Quantitatively: if for some finite D and p > 0 we have π(r_n ≤ D | double) ≥ p at unbounded heights n, then R ≤ D.

*Proof.* The bounded function u satisfies u ≤ Tu, hence Tu = u almost everywhere. If ∫u = 0 then u = 0 almost surely, the ratios diverge almost surely on doubles, and (F1) excludes finite R. Otherwise a = ∫u > 0, and (F3) gives a W_j ≤ 1 on every finite cylinder, so C ≤ 1/a; the upper half of (F1) gives 1 ≤ C ∫u, so a = 1/C. Moreover u > 0 almost surely: the zero set of u is invariant under passage to the first child (using Tu = u a.e.), and the shift on independent bits is ergodic.

For an integer t ≥ 1 the bounded f_t = min(l, tu) is superharmonic almost everywhere (l ≥ Tl and u = Tu there); integrating forces equality, so f_t = b_t u a.e. with a constant b_t. Letting t grow, l/u is a single extended constant a.e.; if infinite, (F1) excludes finite R. Otherwise l is integrable and fixed a.e.; put b = ∫ l. Conditional means give b W_j ≥ 1 on double cylinders for j ≥ 1; j = 0 is covered by choosing a double with both first children unary, for which W₂ = 8/9, so b ≥ 1. Hence c ≥ 1/b; integrating the lower half of (F1) gives c ≤ 1/b. So the constant is b/a = C/c = R. Monotonicity of r_n gives the quantitative assertion. ∎

## 3. A lower bound for R

**Theorem 2 (computer-assisted).** R ≥ 169833088/41393349 > 4.1029.

*Proof.* Expand a letter 2 using the successive starting bits 100010110001000010001110010101010 (33 levels) and, separately, 001000001000100111010110 (24 levels); the literal lengths of the resulting words are 1,326,821 and 8,412. Then

 R ≥ (1326821/λ^{33}) / (8412/λ^{24}) = 169833088/41393349 > 4.1029

(both words start with the letter 2, so they are doubles; by definition C ≥ W₃₃ of the first and c ≤ W₂₄ of the second; no optimality of the witnesses is needed). `code/audit94.py` recomputes both lengths by literal expansion and checks the strict inequality in exact rationals. ∎

*Remark (a better witness).* *[Added in version 1.1; checked by a separate reader.]* The shorter word of `results/returns/contact-set/NOTE.md`, Proposition 6.5, gives c ≤ 41884043/λ^{45}. With C ≥ 1326821/λ^{33} the same argument gives

 R ≥ 1326821·λ^{12}/41884043 = 705127079061/171557040128 > 4.1101.

## 4. A universal lower bound for all doubles

**Theorem 3 (computer-assisted).** Every double e, including K's root o, satisfies r(e) ≥ q = 4782969/1586704 > 3.0144, and r_n(e) > 3 for all n ≥ 1,880,000,014. (Theorem 5 below gives the stronger bound r ≥ 3.5; this theorem is kept because its finite ingredient is a different, independent certificate.)

*Finite ingredient.* Take as targets the double cylinders with r₁₄ > 3. Of the 16,384 double prefixes with 14 phase bits, there are 260 targets, with minimum target ratio q. Every double reaches one of these targets within 17 generations (allowing height zero). Let A_h be the set of typed prefixes of length 15 + h avoiding the targets at every height 0,…,h; A₀ excludes exactly the 260 targets. With J(bx) = b followed by g_{1+b}x: 0z ∈ A_{h+1} iff z ∈ A_h; for 1z require its own first 15 bits to lie outside the targets and both z and Jz in A_h. The double counts are 1,822,656, 715,196, 144,588, 12,084 and 0 at heights 13 through 17. Two programs (`force94.cpp`, `both94.cpp`; the second handles unary z beginning 00 via the inverse from Jz beginning 01) agree at every height (`expected/force94.log`); `audit94.py` computes the threshold and target count separately from literal expanded lists.

*Infinite horizon.* If the minimum A of r on doubles is finite, at a minimiser and every descendant l = Au, l = Tl, u = Tu: indeed l ≥ Au everywhere (at unary vertices l and u both scale by 1/λ up to the first double, or both vanish on the all-zero ray) and at a minimising double 0 = l − Au ≥ T(l − Au) ≥ 0, so equality propagates to descendants. One of those descendants hits a target, whose ratio is ≥ q. If A = ∞ there is nothing to prove.

*Finite horizon.* Take s = 3.007 and F_m = (s u_m − l_m)₊. For 0 ≤ i ≤ m, F_m ≤ T^i F_{m−i}; at a positive vertex the gain dominates T^i(l_{m−i} − s u_{m−i})₊ (the positive-part calculation: for F = (su − l)₊, 0 ≤ F ≤ s, F ≤ TF and T^dF − F ≥ T^d(l − su)₊). At a target with at least 14 levels remaining, l_{m−i} − s u_{m−i} ≥ 1 − s/q > 0.002. Consider a block of 47 steps with m ≥ 61. At a vertex reaching its first double after a unary delay t ≤ 30, a target lies at some distance i ≤ t + 17; when F_m > 0, use the gain to that depth and then monotonicity. Since F_m ≤ sλ^{-t}, T^{47}F_{m−47} ≥ (1+γ)F_m with γ = 0.002 λ^{-17}/s > 6·10⁻⁷; this also holds at zero-F vertices, and for a longer delay one uses just the nonnegative gain and F_m ≤ sλ^{-30}.
Suppose a double start had r_n ≤ 3 at n = 47·40,000,000 + 14. Then l_n ≤ 3, u_n ≥ 1/3, F_n ≥ 0.007/3. For j ≤ n, W_j ≤ 15 by the double count (F2), with l_j ≤ l_n (j = 0,1 directly). Define B_j = T^{47j}F_{n−47j}(e) ≤ 15s. The normalised contribution from long delays is bounded by a = 15 s λ^{-30} < 0.000236, so B_{j+1} − a ≥ (1+γ)(B_j − a) for all 40,000,000 steps, with B₀ − a > 0.002. Each group of 2,000,000 steps more than doubles this difference (Bernoulli), and twenty groups contradict B_j ≤ 15s. Monotonicity finishes. ∎

(`audit94.py --full` checks the 260 targets, the value q, 1 − s/q > 0.002, 0.002(2/3)^{17}/s > 6·10⁻⁷ and 15s(2/3)^{30} < 236·10⁻⁶ in exact rationals.)

## 5. The packing ratio on K itself

The row of height n of the root o has P^n(2) − 1 positions; the programs `spine94.cpp`, `spine95.cpp` and `ring95.cpp` evaluate the ratio r_n(o) exactly (128-bit integers; `ring95` reuses the previous tree as the first child of the next root and uses a small transducer for the last d levels, with a recursion stack above it). For all heights up to 44 the least cut costs exactly 1, and two independent programs agree.

| height | r_n(o) (K) |
|---:|---:|
| 8 | 1.979576 |
| 20 | 2.358453 |
| 24 | 2.459964 |
| 44 | 2.783784 |
| 70 | 2.9947277635 |
| 71 | 3.0003316861 |

At height 44 the greatest packing costs exactly 2741389041269430336192/984770902183611232881; at height 71, the row has 6,246,336,808,526 letters and r₇₁(o) = 22530890330571985949582967526341184/7509466514979724803946715958257547. K first exceeds 3 at height 71 (heights 67–71 rest on one implementation, `ring95`; heights ≤ 66 on two). Over all types, at height 24 16,122,208 of the 16,777,216 double phases have ratio at most 3; by Theorem 1 the fraction below 3 must tend to zero, so 96% coverage at this depth must not be extrapolated to the limit. These tables are observations and do not determine R.

## 6. The exponential alternative and the bound A > 7/2

### 6.1 Exponential alternative

**Theorem 4.** Fix 1 ≤ D < s. Let B be any set of length-m prefixes in typed bits, all double, on which r_{m−1} ≥ s. Put b = ∫_B W_m dπ = 3^{-m} Σ_{p∈B} |τ^m p| (only the length is used; it is determined by m typed bits). Then for every n

 π(r_n ≤ D | double) ≤ (2D(s − 1/2)/(s − D)) · (1 − b)^{⌊n/m⌋}.

*Proof.* Take F_j = (s u_j − l_j)₊. Positivity of T and the two stopping recursions give F_{j+m} ≤ T^m F_j, and the left side vanishes on B by monotonicity. Hence ∫ F_{j+m} ≤ ∫_{B^c} T^m F_j = (1 − b)∫ F_j by (F3); the other steps cannot increase the integral, and ∫F₀ = s − 1/2. On a double with r_n ≤ D we have u_n ≥ 1/D, so F_n ≥ (s − D)/D; conditioning on doubles costs a factor two. ∎

For each D < R choose s strictly between D and R; some finite prefix has r_{m−1} > s, so the decay is exponential even when R = ∞. Conversely if R ≤ D every double passes at every height. Writing p_n(D) for the passing fraction,

 R ≤ D ⇔ limsup_n p_n(D)^{1/n} = 1,

with no intermediate case: subexponential but vanishing passing fraction for a fixed D does not occur. Hence to prove R < ∞ it would suffice to rescue 2^{n−o(n)} of the 2^n starts at one fixed cost bound, even on a subsequence.

*Numbers.* With m = 21 (heights-20 ratios), the common denominator of b is 3^{21} = 10,460,353,203:

| D | s | targets | numerator of b | bound at height 10⁶ |
|---:|---:|---:|---:|---:|
| 3 | 3.01 | 32,960 | 93,801,132 | 10^{−183} |
| 3.2 | 3.21 | 16,328 | 44,485,524 | 10^{−84} |
| 3.3 | 3.31 | 8,820 | 23,640,264 | 10^{−43} |
| 3.4 | 3.41 | 3,560 | 9,207,462 | 10^{−14} |
| 3.5 | 3.51 | 1,920 | 4,872,984 | 10^{−6} |

Each inequality is an integer power comparison (`code/mass95.cpp`, `code/audit95.py`).

### 6.2 An interval recursion for the minimum ratio

Fix a width k (phase bits besides the letter) and s ≥ 1. States are typed prefixes p of length k+1. Appending b ∈ {0,1} and forming the child list D_b(p) of prefixes of length k+1 (the first child drops the initial bit of pb; when present the second additionally applies the sibling permutation), start with I₀(p) = [1_{double}(p), s] and iterate

 J_b(p) = λ^{-1} Σ_{z ∈ D_b(p)} I_i(z) (Minkowski sum),  I_{i+1}(p) = I_i(p) ∩ hull(J₀(p) ∪ J₁(p)).  (1)

One empty child makes that choice empty; the hull of the empty set is empty; the hull is taken **before** intersecting, which permits mixing between the two choices. Any real weighted tree is retained at every iteration (induction: a real h = Th at a node with next bit b lies in J_b(p) hence in the hull). Let α_k be the infimum of s for which some double is never emptied; one checks α_k ≤ A and α_k is nondecreasing in k with α_k → A.

**Theorem 5 (computer-assisted).** A > 7/2. More precisely, every double tree contains a double descendant, possibly the root, at some depth i ≤ 107 with r_{107−i} > 7/2.

*Proof.* Run (1) at k = 20, s = 7/2 with outward rounding to units of 10⁻⁷ (outward rounding preserves every true interval). Every double interval is empty at step 107. Counts of empty doubles out of 1,048,576: 4,112 (round 20), 200,638 (round 40), 366,056 (60), 525,770 (80), 988,062 (100), 1,048,576 (107). If a minimising tree had A ≤ 7/2 its root would be present and (1) could never empty it, since the harmonic assignment l = Au on that tree (Section 4) is a real weighted tree. For the second statement, on a real tree use the interval [1_{double}, s] and the true child-sum operation with clamping and no mixing; if every double at depth i ≤ 107 passed its remaining-height ratio, every real interval would stay nonempty (unary vertices inherit feasibility by scaling a child's interval), contradicting the certificate. Three implementations are in `code/` (`relaxed95.cpp`: low bit first, hull before intersection; `verify95.cpp` modes 0,1,2: high bit first, with a separately structured transition table, both orders of intersection, and mixing); all give the same exclusion round (107). ∎

(The number of empty doubles at round 40 is 200,638; the round-50 count is 252,240.)

### 6.3 Certified deadlines

Track at each state three conservative bounds L ≤ l_j, U ≥ s u_j, G ≥ s u_j − l_j over all continuations: start L = 1_{double}, U = s, G = U − L; for either appended bit set L_b = max(1_{double}, λ^{-1}ΣL), U_b = min(s, λ^{-1}ΣU), G_b = min(U_b − L_b, λ^{-1}ΣG) using the appropriate child list, and keep min_b L_b, max_b U_b, max_b G_b (with safeguards: lower bounds capped at s, upper bounds floored at −s).

**Theorem 6 (computer-assisted).** Every double start has r_j > s at and after the height j in the following table; the last column bounds the largest double G in units of 10⁻¹⁵ (negative G suffices since u_j > 0).

| width k | s | j | integer upper bound |
|---:|---:|---:|---:|
| 16 | 3.0 | 247 | −38,126,357,188 |
| 17 | 3.1 | 345 | −94,520,431,684 |
| 18 | 3.2 | 468 | −14,574,845,210 |
| 19 | 3.3 | 634 | −55,523,618,290 |
| 20 | 3.4 | 1,002 | −9,924,425,190 |

Here j is a certified deadline, not the first true crossing. The updates round sums times 2/3 outward (C++ integer division of negative numbers truncates toward zero, giving the required ceiling); magnitudes before division stay below 4s·10¹⁵ + 3, safely in signed 64-bit arithmetic. The programs `gap95.cpp` and `verify95.cpp` (`expected/gap*.log`, `verify*.log`) reproduce the table. The earlier horizon in Theorem 3 (1,880,000,014 for s = 3) is replaced by the direct finite calculation here (j = 247).

## 7. What would close the argument (context)

If A = R < ∞ then every double has r = R, the sandwich c·l_n ≤ W_n ≤ C·u_n closes uniformly on doubles (the continuous gaps C u_n − c l_n decrease to zero on a compact space), the normalised lengths converge uniformly on all types, and the tile discrepancy 2|τ^{n+1}e| − 3|τ^n e| divided by λ^n tends to zero uniformly; partitioning any prefix of K into complete n-tiles (at least a third of the parent letters are doubles, since K has no 111) and a remainder of length ≤ 2^n then gives uniform balance of all smooth words, in particular the density 1/2 for K. This is an implication only: A = R < ∞ is *sufficient*; whether uniform balance implies R < ∞ or A = R is open. Unconditionally the note gives 7/2 < A ≤ R and R > 4.1101, and Theorem 4 shows that if R is infinite or A < R, bounded ratios have exponentially small mass at every fixed budget below R. If the frequency f of 2 in K exists, then W_n(o)^{1/n} → (1+f)/λ; for f ≠ 1/2 the ratio r_n(o) grows at least exponentially, so subexponential growth of r_n(o) (even along a subsequence) would exclude an existing biased frequency.

## References

None beyond the definitions above are used. For context: the conjecture that the density of 2s in K is 1/2 is due to W. Kolakoski and M. Keane (see M. S. Keane, *Ergodic theory and subshifts of finite type*, in Ergodic Theory, Symbolic Dynamics and Hyperbolic Spaces, Oxford University Press, 1991, pp. 35–70); uniform balance of all smooth words is conjectured by J. Cassaigne and R. Henry (arXiv:2603.10733, preprint, Remark 1.37) and would follow from Conjecture 1 of V. Chvátal ( *Notes on the Kolakoski sequence*, DIMACS Technical Report 93-84, 1993).
