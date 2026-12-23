# An entropy lower bound for the ancestor histories of the Kolakoski sequence

Author: Johnny Paglino

Version v1.2. Date: 2026-12-22.

**Disclosure.** This result was discovered with AI research tools, directed by the author. The proof was checked by an independent blind AI referee and all computations were rerun.

## Abstract

Let K = 1 2 2 1 1 2 1 2 2 1 … be the Kolakoski sequence. Every position of K has a chain of "ancestors": the positions whose runs generate it, level by level. We attach to each ancestor a finite label (its letter and the parities of the first few iterated partial sums at that ancestor). We prove that the joint law of the labels met along such a chain, sampled at depths 18 apart, has order-3 Rényi entropy (hence Shannon entropy) at least 9.87 bits per observation, up to an additive constant. Here the site is uniform among the first N letters. The theorem also holds for predictions that may use the exact starting cut; for those no bound above 18·log₂ 1.50008 < 10.54 bits is possible, since a cut has at most C₀·1.50008^{18n} paths of n segments below it. This is not an upper bound for the entropy of the joint law itself. The proof combines a finite computer-assisted counting lemma, a Hölder-type backward induction, and two imported quantitative facts about K: a lower bound for the density of 2s, and an upper bound on tile growth. As far as we know, no entropy lower bound for ancestor histories of K was known before. The note does not bear on Keane's conjecture on the letter frequencies of K.

## 1. Setting

**The sequence.** K = K₁K₂K₃… ∈ {1,2}^ℕ is the unique sequence starting 1 2 2 whose run-length encoding is K itself: K is the concatenation of runs of lengths K₁, K₂, …, with alternating symbols 1,2,1,2,… (Oldenburger 1939; Kolakoski 1965; for its structure see Dekking 1981 and Chvátal 1993). Put

 P(n) = K₁+…+K_n, P(0)=0, S(n) = 2P(n) − 3n, J(n) = max{m : P(m) ≤ n}.

Then S(n) = #2 − #1 among K₁…K_n, and P(n)/n − 1 is the frequency of 2 in K₁…K_n. Iterates are written P^j.

**Cuts and descent.** A *cut* is an integer i ≥ 0; it "carries" the next letter K_{i+1} and the phase bits

 x_j(i) = P^j(i) mod 2, j ≥ 0

(P⁰(i)=i). The *children* of the cut i are the K_{i+1} cuts in [P(i), P(i+1)); they are exactly the cuts i' for which the position i'+1 lies in the run number i+1 of K, whose symbol is 1+x₀(i). So all children of i carry the next letter 1+x₀(i). (Cut 0 is its own only child, and cut 1 is one of its own two children; both are ordinary cases below.) The *s-step descendants* of a cut c form the interval [P^s(c), P^s(c+1)); their number is the *s-tile length*

 L_s(c) = P^s(c+1) − P^s(c).

Conversely the *ancestor s steps up* of a cut i is J^s(i) (iterating the parent map). The sequence of next letters of the s-step descendants of c is the *s-tile word* of c. If D_s(c) = Σ(2w−3) over this word, then L_{s+1}(c) = (3L_s(c)+D_s(c))/2.

**Types and the transport rule.** Write a *type* as a pair e = (ℓ, x) with ℓ ∈ {1,2} and x = (x₀,x₁,…) ∈ {0,1}^ℕ. For c ∈ {1,2} define g_c on phase vectors by

 g_c(i, y) = (1−i, g_{1+i}^{c} y)  (i the first bit, y the rest; g_c applied c times means iterated c times).

(It is a permutation of {0,1}^d for every truncation to d bits, by induction on d.) For a cut i with next letter c=K_{i+1} and phase vector x(i) = (x_j(i))_j one has x(i+1) = g_c x(i): the first bit flips because i ↦ i+1, and P(i) advances by c steps of the lower level, each across the letter 1+x₀(i). The children of a type (ℓ,x) are, for t = 0,…,ℓ−1, the types (1+x₀, g_{1+x₀}^t (x₁,x₂,…)). This defines, for *every* type, whether or not it occurs in K, its descendants, its tile length L_s(e) and its tile word; for actual cuts it agrees with the definitions above. A type is a *double* if ℓ = 2, *unary* if ℓ = 1. A type with ℓ = 1 has one child; it stays unary as long as the phase bits meet 0, and becomes a double at the first phase bit equal to 1.

**Labels.** The *d-bit label* of a type (ℓ,x) is (ℓ, x₀,…,x_{d−1}). The *key* of an s-step ancestor is its letter and its first s phase bits; it determines its tile.

**The weight V.** For a type e put V(e) = max(5, L₉(e)). It depends only on the 9-bit label of e, hence is determined by every label of at least 9 phase bits.

**Rényi entropy.** For a probability law Q on a finite set, its order-3 Rényi entropy is H₃(Q) = −½ log₂ Σ_y Q(y)³. Since H₃ ≤ Shannon entropy H(Q), a lower bound for H₃ is a lower bound for H.

**The sample.** Fix N and k with 4^k = o(N), k → ∞. Choose a letter uniformly among the first N letters of K, i.e. a cut i ∈ [0,N), and let e_s be the key of its ancestor s steps up. Fix a residue class modulo 18 and let s₁ > s₂ > … > s_n be the depths in [k,2k) lying in it (n = k/18 + O(1)). An *observation* Y_j is either the whole key e_{s_j} or only its 18-bit label. Q denotes the law of (Y₁,…,Y_n) under the uniform choice of the site.

## 2. Imported inputs

Two quantitative facts about K are used, and only through the constants a and b.

**Input A (density).** liminf_{m→∞} P(m)/m ≥ 1.499975; i.e. the lower limit of the frequency of 2 in the first m letters is at least 0.499975. So P(m)/m ≥ a := 1.49997 for all large m, and consequently J(m) ≤ m/a + O(1), and J^j(N) ≤ a^{−j} N + O(1) uniformly in j.

**Input B (tile growth).** With b = 1.50008 there is a constant C₀ with L_j(e) ≤ C₀ b^j for all types e and all j ≥ 0.

*Status.* These are computer-assisted results proved separately from this note (Input A is the 50 ppm density certificate, an exhaustive search, released as [density-bound](../../density/density-bound/NOTE.md); Input B is the corresponding bound |D_j| ≤ 150·10⁻⁶ L_j + O(1) for tile words from a double with arbitrary phases, which gives L_{j+1} ≤ ((3+0.00015)/2) L_j + O(1) = 1.500075 L_j + O(1); unary types only postpone the start; this is Lemma 3 of [block-discrepancy](../../density/block-discrepancy/NOTE.md), whose proof uses only inequality (10) there, which holds for the tower in every phase state). They are not reproved here, and the Theorem below is conditional on exactly these two statements. For orientation, the best density bound we know of in the published literature is Nilsson's (Acta Phys. Polon. A 126 (2014), 549–552), which bounds the upper limit of the frequency of 2 by 0.50007969 (and, by symmetry, the lower limit by 0.49992031 from below); Input A is a sharper certificate.

## 3. Main result

**Theorem 1.** Let a = 1.49997, b = 1.50008, R = 3650. Assume Inputs A and B. Then for all large k, uniformly in the residue class and independently of N (with 4^k = o(N)),

 Σ_y Q(y)³ ≤ C · 2^{−2(9.87) n}.  (1)

Hence H₃(Q) ≥ 9.87 n − O(1) bits, and so also the Shannon entropy. For any family F of at most 2^{un} observation strings,

 Q(F) ≤ C^{1/3} · 2^{−(2/3)(9.87−u) n}.  (2)

This holds for a family F chosen after looking at all of K. In particular the 2^{9n} heaviest histories carry mass O(2^{−0.58 n}).

*Adaptive form.* Before the j-th segment of 18 steps, let a probability law q_j on the next observation be chosen; it may depend on the exact starting cut, on all earlier observations, and on all of K, but not on which of the next 18-step paths is taken. Then

 Pr{ Σ_{j=1}^n −log₂ q_j(Y_j) ≤ un } ≤ C^{1/3} 2^{−(2/3)(9.87−u) n}.  (3)

Here a zero prediction on the realized outcome costs +∞. Consequently, if a subpopulation of sites of mass p is selected (even after inspection), the normalised history law is pointwise ≤ Q/p and its order-3 entropy is at least 9.87n − (3/2)log₂(1/p) − O(1).

More precisely, the proof gives the exponent

 E(a,b,R) = 27 log₂(a²/b) − ½ log₂ R,

and E(1.49997, 1.50008, 3650) = 9.87351… For observations that keep at least 21 phase bits (in particular whole keys), the same argument with the unweighted bound 5926 in place of the weighted one gives 9.5239… (see §4). It says nothing about 18-bit labels.

**Remarks.**

1. *Benchmark.* By Input B a given cut has at most C₀b^{18n} paths of n segments below it, that is at most 18·log₂ b < 10.54 bits per observation. If q_j is the conditional law of the next label under the uniform law on these paths, the loss in (3) is at most 18n·log₂ b + O(1) for every path. So the constant 9.87 in the adaptive form (3) is within 0.67 bit of the best possible. For the joint law Q, which also contains the entropy of the starting cut, we claim no upper bound.
2. *What the theorem does not show.* It concerns the entropy of the choice of a path below a cut. It is not an entropy bound for a single deep key, it does not change the known density bounds, and it does not decide Keane's conjecture (that the frequency of 2 is ½).
3. *Comparison with a simpler argument.* A cruder counting argument that bounds the multiplicity of a label by 4 gives threshold 18 log₂(1.499975) − 2 = 8.5289 bits per observation, with a probability rate (8.53 − u) in the analogue of (3). That earlier argument is not reproduced here. The rate in (3) is (2/3)(9.87−u), so it is stronger than 8.53−u only for u > 5.84: the *threshold* improves from 8.53 to 9.87 bits, and for small u the rate does not improve.
4. *Role of a, b.* Theorem 1 uses A and B only through E(a,b,R); any admissible (a,b) with E > 9.87 gives the same statement.

## 4. Proof

### 4.1 The finite lemma

For a type e and a label f of 18 phase bits (resp. 21 for the unweighted statement), let m_e(f) be the number of 18-step descendants of e whose label is f. (So Σ_f m_e(f) = L₁₈(e).)

**Lemma 1 (finite lemma; computer-assisted).** For every type e,

 Σ_f m_e(f)³ ≤ 5926  (21-bit labels),  (4a)

 Σ_f m_e(f)³ V(f) ≤ 3650 · V(e)  (18-bit labels).  (4b)

The constant 5926 is attained: for the double e whose first 18 phase bits, packed least significant first, are 99293, and whose next 21 phase bits are 896, the 18-tile has 2770 positions, 1718 labels occurring once and 526 occurring twice, so Σm³ = 1718 + 8·526 = 5926. (This is reproduced by literal expansion in `code/constants_and_witness.py`.) The constant 3650 is a *pruning constant* of the search, not the extremum: the true supremum of Σm³V/V(e) at 18 bits lies in [3609.5, 3650] (a double with h = 14 phases has ratio 25267/7 ≈ 3609.6).

The floor 5 in V is needed: with floor 4 the corresponding statement with 3650 is false (an exploratory run of the same program).

*How the lemma is verified.* Since the claim is about all types, the search enumerates the following cases.

(a) *Reduction to doubles.* A unary type that becomes a double after 18−h steps (h = 2,…,18): its 18-tile is a prefix, with the same phases, of the corresponding double's tile; the weighted potential is V(e) = max(5, L_{h−9}(double)) if h > 9 and 5 otherwise. For the unweighted bound it suffices to treat doubles. Types that never reach a double within 18 steps, or reach one with h ≤ 1, have at most two endpoints, hence cost ≤ 8·77 (the maximum of L₉ over doubles is 77), far below 3650·5. Cut 0 and cut 1 are ordinary types.

(b) *The tile word and columns.* For a double followed by h phase bits (the root) the program builds the tile word of 18 (or h) expansion steps. The remaining phase bits give the *column*, i.e. the phase vector of the left edge of the tile at the lower levels; the labels of the other positions are obtained by walking across the tile word, applying at each letter c the permutation g_c. Positions are counted by their pair (letter, column).

(c) *Gap truncation.* Two positions have equal d-bit label iff they have the same letter and all intervening lengths l₀,…,l_{d−1} (of successively expanded gaps) are even. Of these, l₀ and l₁ need no phases; for j ≥ 2, l_j mod 2 is the parity of one alternating half of row j−2 of the gap, and the choice of half is immaterial once l_{j−1} is even. Row j−2 uses phases 0,…,j−3, so d-bit label classes depend on only d−3 input bits. The same holds when the gap starts inside the word, by the permutation property. Hence the search sets the top three column bits to zero. For d = 12 the nine bits that remain also determine V(f) for every f.

(d) *Increasing precision.* The search starts at precision d = 12, trying all 512 low column bits. A node whose cost is within the bound certifies all its refinements (splitting a label class only lowers Σm³ and does not change V). A node that fails the bound is refined by choosing the next input bit (both values), up to d = 21 (unweighted) or d = 18 (weighted; the weighted search allows 21 but no branch beyond 18 was ever taken, so its conclusion already holds at 18, and the weighted re-check is capped at 18). A failing node is never used as a certificate; at the maximum precision the actual cost is recorded and asserted ≤ the bound. Early exit from a row sum is used only to trigger refinement.

(e) *Reflection.* Reversing all rows flips the second phase of a double. The main search sets this bit to 0 and uses a symmetry to cover it; the two re-check programs enumerate both values of that bit and use no reflection.

Programs: `code/unweighted_search.cpp` (4a), `code/weighted_search.cpp` (4b), and two independent re-checks `code/unweighted_recheck.cpp`, `code/weighted_recheck.cpp`, which share the mathematical argument (c)–(d) but use a different implementation (the weighted re-check builds V by literal expansion and uses no reflection). `code/literal_check.cpp` expands everything literally (no tables, no gap truncation, no reflection) on small cases and compares with the table method. The correctness of (c) and (d) is the part of the verification that rests on a written argument rather than on running code; it should be checked by hand.

Remark (selection effect). In the weighted output at h = 17, 18 the printed maximum 3650.000 is a feature of the pruning at d = 12 (the largest passing coarse node lies exactly at the threshold). For the reported nodes the true maxima over all columns at 18 bits are 2316 (h = 17) and 1727, 1878 (h = 18). The exact weighted constant at 18 bits is unknown; it is ≥ 3609.5 and ≤ 3650. Replacing 3650 by 3609.5 would change 9.87 by less than 0.08 bit.

### 4.2 From Lemma 1 to a bound on path sums

**Hölder step.** Let q be a probability law on labels f (of 18 bits). For every type e,

 Σ_f m_e(f) q(f)^{2/3} V(f)^{1/3} ≤ (Σ_f m_e(f)³ V(f))^{1/3} (Σ_f q(f))^{2/3} ≤ R^{1/3} V(e)^{1/3}.  (5)

(Hölder with exponents 3 and 3/2 applied to the products (m V^{1/3}) · q^{2/3}, then (4b).) If q is a law on a *refinement* of the 18-bit labels (e.g. on whole keys, or on 21-bit labels), (5) still holds: splitting a class f into classes f' with m(f) = Σ m(f') gives Σ m(f')³ ≤ m(f)³ by convexity, and V(f') = V(f), because V reads only the letter and bits x₀…x₇.

**Backward induction.** Consider a cut c and n successive segments of 18 steps. Let predictions q₁,…,q_n be chosen sequentially as in (3). Define, for a cut e at the start of a block of m remaining segments, with the past fixed,

 G_m(e) = Σ_{paths of m segments from e} ∏_{j} q_j(Y_j)^{2/3} · V(end)^{1/3}.

Then G_m(e) ≤ R^{m/3} V(e)^{1/3}. Indeed G₀(e) = V(e)^{1/3}, and G_m(e) = Σ_f Σ_{children c with label f} q(f)^{2/3} G_{m−1}(c). By induction G_{m−1}(c) ≤ R^{(m−1)/3} V(c)^{1/3}, and V(c) = V(f) is a function of the label because labels contain ≥ 9 phase bits. The bound (4b) is used at every actual child, so the predictions may depend on the exact cut and on the whole past. Applying (5) gives G_m(e) ≤ R^{(m−1)/3} R^{1/3} V(e)^{1/3}. (This is why the lemma has the weight V: the invariant carries V(end)^{1/3}.) Since V ≥ 5 ≥ 1 the endpoint factor can be dropped:

 Σ_{paths of n segments from e} ∏_j q_j(Y_j)^{2/3} ≤ R^{n/3} V(e)^{1/3}.  (5')

### 4.3 Conversion to the sample from K

Let r be the smallest observed depth, so the segments end at depths r+18(n−1),…,r+18, r, starting from an (unobserved) cut at depth r+18n. By Input A the number of cuts at depth r+18n that are ancestors of sites in [0,N) is at most a^{−(r+18n)} N + O(1). Each path down to depth r has at most C₀ b^r completions down to depth 0 by Input B (this is the number of sites below its end). The factor V(e)^{1/3} is bounded by a constant, since V(e) ≤ max(5, C₀b⁹). The O(1) in the count is absorbed since r+18n ≤ 2k+17 and 4^k = o(N); the possible partial tile at the right end of [0,N) is accounted for in this O(1). Therefore

 E_N ∏_j q_j(Y_j)^{2/3} ≤ C₁ (b/a)^r (R^{1/3}/a^{18})^n ≤ C₂ 2^{−(2/3)·9.87 n},  (6)

using r = 18n + O(1) and 27 log₂(a²/b) − ½ log₂ R > 9.87 (exact arithmetic is checked in `code/constants_and_witness.py`; the value is 9.87351…). Here C does not depend on N or k.

**Proof of (3).** For a nonnegative variable, Σ_j −log₂ q_j(Y_j) ≤ un implies ∏ q_j^{2/3} ≥ 2^{−(2/3)un}. Markov's inequality applied to (6) gives (3).

**Proof of (1) and (2).** Take q_j to be the sequential conditional laws of the distribution on whole observation strings that is proportional to Q(y)³. Then E ∏ q_j(Y_j)^{2/3} = Σ_y Q(y) (Q(y)³/Z)^{2/3} = Z^{−2/3} Σ Q³ = (ΣQ³)^{1/3}, with Z = Σ_y Q(y)³. Thus (6) gives (ΣQ³)^{1/3} ≤ C₂ 2^{−(2/3)9.87n}, which is (1). For (2), Hölder gives Q(F) ≤ |F|^{2/3}(ΣQ³)^{1/3}, so Q(F) ≤ 2^{(2/3)un} C^{1/3} 2^{−(2/3)9.87n}. The population statement follows because a subpopulation of mass p has normalised law ≤ Q/p pointwise, so its sum of cubes is at most p^{−3}ΣQ³, i.e. the order-3 entropy drops by at most (3/2)log₂(1/p). There is no independence step anywhere in the argument. ∎

*An empirical-histogram corollary.* Take predictions given by the empirical histogram of the 18-bit typed labels. The number of such histograms grows only polynomially in n, so a union bound shows that, with probability exponentially close to 1, the empirical entropy of these histograms exceeds any fixed u < 9.87.

## 5. Notes on the status of the computations

1. The unweighted lemma (4a) alone gives the threshold 9.5239 in place of 9.8735 (R = 5926 in place of 3650 in E), for observations that keep at least 21 phase bits.
2. The first three programs of §4.1 were run to completion; the re-checks agree with them exactly, except for which of several roots attaining the same maximal ratio 3650 is *printed* at h = 18 (this depends on the number of threads). `check.sh` compares the output after normalising that line.
3. Input A and Input B are not verified by anything in this folder; their programs and checks are in [density-bound](../../density/density-bound/) and [block-discrepancy](../../density/block-discrepancy/).
4. The exponent depends on a and b only through 27 log₂(a²/b); `code/constants_and_witness.py` prints it.

## References

- R. Oldenburger, Exponent trajectories in symbolic dynamics, Trans. Amer. Math. Soc. 46 (1939), 453–466.
- W. Kolakoski, Problem 5304: Self generating runs, Amer. Math. Monthly 72 (1965), 674.
- V. Chvátal, Notes on the Kolakoski sequence, DIMACS Technical Report 93-84 (1993).
- J. Nilsson, Letter frequencies in the Kolakoski sequence, Acta Phys. Polon. A 126 (2014), 549–552.
- J. Nilsson, A space efficient algorithm for the calculation of the digit distribution in the Kolakoski sequence, J. Integer Seq. 15 (2012), Art. 12.6.7, arXiv:1110.4228.
- F. M. Dekking, On the structure of self-generating sequences, Sém. Théor. Nombres Bordeaux 1980–81, Exp. 31.
- J. Cassaigne, R. Henry, The complexity of smooth words over binary alphabets, arXiv:2603.10733 (preprint). (Cor. 1.22: smooth sequences have zero topological entropy; this is the only previously known entropy statement for these words and runs in the opposite direction.)
- Z. Breitner, M. Skórski, Analytic Formulas for Rényi Entropy of Hidden Markov Models, arXiv:1709.09699 (preprint), eqs. (5)–(6): the device of counting coincidences by integer moments of the probability.
