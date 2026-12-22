# Weighted Hellinger variation and convergence of Markov chain marginals

**Author:** Johnny Paglino

**Abstract.** Let p_s be the time-s law of a time-homogeneous Markov chain, and suppose all p_s are equivalent to p_0. Let D_s be the squared Hellinger distance between p_s and p_{s+1}. We show that if Σ s·D_s < ∞, then p_s converges in total variation to an invariant probability, absolutely continuous with respect to p_0. In particular no mass escapes, and no invariant law needs to be known in advance. The proof gives a maximal inequality: the probability, under p_n, that some later density ratio p_{n+j}/p_n leaves [e^{−ε}, e^{ε}] is at most C ε^{−2} Σ_{r ≥ n/2} r D_r for 0 < ε ≤ 1/2, simultaneously for all j ≥ 0. The weight s cannot be replaced by any weight w(s) = o(s): for each such w there is a shifted product measure with all p_s equivalent, Σ w(s)·D_s < ∞, and no limit. More precisely, for a weight w ≥ 0 the condition Σ w(s)·D_s < ∞ implies convergence for all such chains if and only if liminf_n n^{−2} Σ_{s≤n} w(s) > 0. The weight s is the classical Fejér–Hardy Tauberian weight, and convergence is easy when an invariant law dominating p_0 is known (see Prior art). What we did not find in the literature is the existence part (no escape of mass) and the maximal inequality.

**Status.** Version 2. Proved. The argument was refereed blind, and the referee's repairs are included. Section 3.1 (no weight o(s) suffices) was added in this version and checked by a separate reader. Two programs check the exact identities of the proof on a nonreversible three-state chain, the deterministic sums of the maximal bound on many test sequences, and the Hellinger losses in the counterexample.

**Prior art.**
- The weight s is the weight of Fejér's Tauberian theorem (as extended by Hardy and Littlewood; Hardy [H, §6.3]): a Cesàro-summable series with Σ n‖a_n‖² < ∞ converges, and this holds in a Hilbert space [MMT]. Applied to √p_n in L²(p_0), with ‖√p_{n+1} − √p_n‖² = D_n, it shows that under our hypothesis √p_n converges if and only if its Cesàro means do.
- If an invariant probability π with p_0 ≪ π is already known, the convergence follows quickly from the mean ergodic theorem in L¹(π), under much weaker hypotheses than ours (for example, with sup_{n≤k≤2n} H(p_n, p_k) → 0). Necessary and sufficient conditions for total variation convergence given an invariant law are in [SS]. Zero–two laws [OS], [Dr] and memory-loss results [CK] concern differences of marginals but do not give existence.
- Existence criteria for invariant densities of Markov operators ([E], weak precompactness, lower-bound functions) are of a different kind; none that we found is phrased through consecutive distances of the marginals. The shifted product example below has D_s of order s^{−2} and still escapes, so slow variation alone does not suffice.
- Likelihood ratios of the marginals along the path, viewed as reverse martingales, are a classical device (Blackwell–Freedman, Orey, Derriennic [Dr]); we did not find a quantitative use of it with Hellinger increments.
- In the shifted-product family the theorem reduces to Kakutani's criterion [Ka] combined with the discrete Hardy inequality (an observation of the referee); for nonsingular Bernoulli shifts see also [Ko]. We did not find this link stated.
- Our search was web-based (about 30 searches); some sources (Derriennic's paper, Hill, and a draft of Lynch–Sethuraman, the closest in method) could not be read; no MathSciNet or zbMATH search was done, and a specialist may know the statement. We claim only that we did not find it.

**Disclosure.** This result was discovered with AI research tools, directed by the author. The proof was checked by an independent blind AI referee and all computations were rerun.

---

## 1. Statement

Let P be a Markov kernel on a standard Borel space, and let p_s = p_0 P^s be the laws of the chain (X_s) started from p_0. Assume every p_s is equivalent to p_0, and write p_s also for its density with respect to p_0. Set

    D_s = ∫ (√p_{s+1} − √p_s)² dp_0,        E_n = Σ_{r ≥ max(1, ⌊n/2⌋)} r D_r.

**Theorem.** If Σ_{s≥1} s D_s < ∞, then p_s converges in total variation to an invariant probability π with π ≪ p_0. More precisely, there is a numerical constant C such that for n ≥ 2 and 0 < ε ≤ 1/2,

    p_n { x : sup_{j ≥ 0} |log (p_{n+j}(x) / p_n(x))| > ε } ≤ C ε^{−2} E_n.          (1)

The supremum compares the densities at a common state. The proof uses only the one-step Markov property and the fact that the compared laws are pushed forward by a common kernel. It is not a statement about arbitrary paths of probability vectors with finite weighted square increments: the common transition is essential.

π need not be equivalent to p_0. For example, on two states {A, B} let A stay with probability 1/2 and move to B otherwise, and let B be absorbing; from p_0 = (1/2, 1/2), all p_s are equivalent, D_s decays geometrically, and π = δ_B.

## 2. Proof

All estimates live on the path space of the chain started from p_0, and are read at the end on the marginal of X_n. C denotes numerical constants that may change from line to line.

### 2.1 Conditional increments

Fix n, a shift bound k and a horizon N > n. Let F_s = σ(X_s, …, X_N), a decreasing filtration. For n ≤ s ≤ N and 0 ≤ j ≤ k put

    h_{s,j} = √( p_{s+j}(X_s) / p_s(X_s) ),

and for s < N put v_{s,j} = h_{s,j} / h_{s+1,j}. Given X_{s+1} = y, the law of X_s is the backward kernel p_s(dx) P(x, dy) / p_{s+1}(dy). Testing against a bounded function of the future therefore replaces the input law p_s by p_{s+j}, and

    E[h_{s,j}² | F_{s+1}] = h_{s+1,j}²,        E[v_{s,j}² | F_{s+1}] = 1.

All quantities are positive almost surely by equivalence, and v_{s,0} = 1.

Since D_{s+i} = E(h_{s,i+1} − h_{s,i})², substituting h_{s,j} = h_{s+1,j} v_{s,j} and conditioning on F_{s+1} gives the exact identity

    d_{s+i} := D_{s+i} − D_{s+i+1} = E[ h_{s+1,i} h_{s+1,i+1} (v_{s,i+1} − v_{s,i})² ].   (2)

In particular D_s is nonincreasing (this is also the data-processing inequality).

**Mask.** Let I_s be the indicator that 1/2 ≤ h_{s+1,j} ≤ 2 for all 0 ≤ j ≤ k. It is F_{s+1}-measurable. Put

    U_{s,j} = I_s (v_{s,j} − 1),        Z_{s,j} = U_{s,j} − E[U_{s,j} | F_{s+1}].

From E[v² | F_{s+1}] = 1,

    E[U_{s,j} | F_{s+1}] = −E[U_{s,j}² | F_{s+1}] / 2.                               (3)

The Z_{s,j} are reverse martingale differences in s. On the mask h_{s+1,i} h_{s+1,i+1} ≥ 1/4, so by (2) and since centring contracts L²,

    ‖Z_{s,i+1} − Z_{s,i}‖₂ ≤ ‖U_{s,i+1} − U_{s,i}‖₂ ≤ 2 √d_{s+i}.                   (4)

All bounds below are uniform in k and N.

### 2.2 Squared errors and drift

Telescoping from U_{s,0} = 0 and taking the L² norm of the pointwise maximum,

    Σ_{s=n}^{N−1} E max_{j≤k} |U_{s,j}|² ≤ 4 Σ_{s≥n} ( Σ_{r≥s} √d_r )² ≤ 24 Σ_{r≥n} r² d_r ≤ C E_n.   (5)

The middle inequality is Cauchy–Schwarz with weights r^{−3/2}, then summing s^{−1/2} up to r. For the last, summation by parts gives Σ_{r≥n} r² d_r ≤ n² D_n + 2 Σ_{r>n} r D_r, and n² D_n ≤ C Σ_{⌊n/2⌋ ≤ r ≤ n} r D_r because D is nonincreasing. By (3), the expected sum over s of max_j |E[U_{s,j} | F_{s+1}]| is at most half the left side of (5).

### 2.3 One maximal bound for all shifts

We claim

    E max_{n ≤ a ≤ N, 0 ≤ j ≤ k} | Σ_{s=a}^{N−1} Z_{s,j} |² ≤ C E_n.                   (6)

The maximum over j inside the expectation is the point: a bound for each j separately would not suffice, and naive chaining in j costs Σ_i √D_{n+i}, which may diverge under the hypothesis (for example D_r = 1/(r² log² r)).

Split j into dyadic ranges J ≤ j < 2J, and split times at s = J. Doob's L² maximal inequality is applied to reverse sums of martingale differences on a fixed interval of s; its L² cost is at most twice the square root of the sum of the second moments.

*Times s ≥ J.* Write Z_{s,j} as the sum of its increments in i from 0 to j − 1. By the triangle inequality for the maximum over j, Doob for each i, and (4), the L² norm of the maximum over suffixes and over these j is at most

    4 Σ_{0 ≤ i < min(2J,k)} √( Σ_{s ≥ max(J,n)} d_{s+i} ) ≤ 8 J √D_{max(J,n)}.

The squares of these bounds sum over dyadic J to at most C E_n: for J < n by a geometric sum and the bound on n² D_n, for J ≥ n by monotonicity of D and the half-bands [J/2, J], which overlap only at endpoints.

*Times s < J.* Write Z_{s,j} = Z_{s,k} − (Z_{s,k} − Z_{s,j}). The sums of Z_{s,k} over all subintervals, simultaneously, form one reverse martingale; their L² maximal norm is at most four times the square root of the sum of their second moments, which is bounded by (5). This term is counted once for all J. For the difference, telescope backwards over i = j, …, k − 1. Its L² maximal norm for this J is at most

    4 Σ_{i=J}^{k−1} √( Σ_{n ≤ s < J} d_{s+i} ),

and it occurs only for J > n. Group i into dyadic bands I ≤ i < 2I with I ≥ J. Summing the d's in i first and using Cauchy–Schwarz, a band contributes at most 4√(I J D_I). With A_I = I √D_I the bound at J is at most

    4 Σ_{l ≥ 0} 2^{−l/2} A_{2^l J}.

By Young's inequality for the summable kernel 2^{−l/2}, the sum of the squares over dyadic J > n is at most C Σ_{dyadic I > n} A_I² ≤ C E_n.

A squared maximum over the pieces is at most the sum of the squared maxima, which proves (6). Nothing depends on k or N. Note that the band bounds use that the d's are the differences of a single nonincreasing sequence with Σ r D_r < ∞; this is where telescoping in s and in i is used.

### 2.4 Removing the mask

By (3), (5), (6) and Markov's inequality, with failure probability at most C ε^{−2} E_n the following hold together:
- the maximum in (6), before squaring, is at most ε/16;
- the sum over s of the maximal absolute conditional drifts is at most ε/16;
- the sum over s of max_j U_{s,j}² is at most ε/32.

On this event every |U_{s,j}| ≤ √(ε/32) < 1/2. Since |log(1+u) − u| ≤ 2u² for |u| ≤ 1/2, every suffix sum of log(1 + U_{s,j}) has absolute value at most ε/16 + ε/16 + 2·ε/32 = 3ε/16.

At the horizon, ‖h_{N,j} − 1‖₂ ≤ j √D_N by the triangle inequality for the Hellinger distance, so for fixed k, max_{j≤k} |log h_{N,j}| → 0 in probability as N → ∞. Also require this terminal maximum to be at most ε/16. Now argue backwards from s = N − 1. Then I_{N−1} = 1. If I_s = 1 for all s ≥ a, then U = v − 1 at those steps, and telescoping the logarithms from N down to a gives |log h_{a,j}| ≤ ε/4 for all j ≤ k. So h_{a,j} ∈ [1/2, 2] and I_{a−1} = 1. By induction no mask was active, and |log h_{n,j}| ≤ ε/4 for all j ≤ k. The event was defined with the masked variables, so the argument is not circular.

Since log(p_{n+j}/p_n)(X_n) = 2 log h_{n,j}, this gives |log(p_{n+j}/p_n)| ≤ ε/2 for all j ≤ k outside a set of p_n-measure at most C ε^{−2} E_n. Let N → ∞ and then k → ∞ to obtain (1).

### 2.5 Convergence

Let G be the good set in (1). For every j, the common mass of p_n and p_{n+j} is at least e^{−ε} p_n(G) ≥ e^{−ε}(1 − C ε^{−2} E_n). Since E_n → 0, the sequence p_n is Cauchy in total variation. The densities converge in L¹(p_0), so the limit π has a density with respect to p_0. And πP = lim p_{n+1} = π, because P contracts total variation. ∎

**Almost sure convergence.** Draw a point from π. For rational ε ∈ (0, 1/2] let A_n(ε) be the event that |log(p_i/p_j)| > 2ε for some i, j ≥ n. It decreases in n and lies in the event B_n(ε) of (1). By (1) and total variation convergence, π(A_n(ε)) ≤ p_n(B_n(ε)) + ‖p_n − π‖ → 0, where ‖·‖ is the supremum over events. So π(∩_n A_n(ε)) = 0 for every such ε. That is, log p_n is a Cauchy sequence π-almost surely and has a finite limit.

## 3. The weight cannot be lowered

Consider the deterministic left shift on one-sided binary sequences, started from independent bits with P(bit i = 1) = 1/2 + c_i, where c_i ↓ 0, c_0 ≤ 1/8, and Σ (c_{i+1} − c_i)² < ∞.

- Each p_s is the product with parameters c_{i+s}. By Kakutani's theorem [Ka], p_s is equivalent to p_0 because Σ_i (c_{i+s} − c_i)² < ∞.
- The Hellinger affinity of two products is the product of the factor affinities, so D_s ≤ Σ_i H²(c_{i+s}, c_{i+s+1}) ≤ C Σ_{i≥s} (c_i − c_{i+1})².
- Any total variation limit would be the fair product, by its finite marginals. If Σ c_i² = ∞, p_0 is singular to the fair product (Kakutani again), and every p_s is equivalent to p_0, so p_s cannot converge in total variation. In fact the overlap of p_s with p_0 tends to 0.

With c_i = c/√(i+1): Σ c_i² = ∞, D_s = O(s^{−2}), so Σ s^a D_s < ∞ for every a < 1, and there is no limit. With c_i = c/√((i+2) log(i+2)) (an observation of the referee): D_s = O(1/(s² log s)), so Σ (s / log s) D_s < ∞, and again Σ c_i² = ∞ and there is no limit.

In this family Σ s D_s is comparable to Σ i² (c_{i+1} − c_i)², and convergence holds exactly when Σ c_i² < ∞. The theorem is consistent with the discrete Hardy inequality Σ_{i≥1} c_i² ≤ 4 Σ_{i≥1} i² (c_i − c_{i+1})² (for c_i ↓ 0), so the weight s is the Hardy threshold.

### 3.1 No weight o(s) suffices

*[Added in version 2; checked by a separate reader.]* The chain is again the deterministic left shift on one-sided binary sequences, started from independent bits with P(bit i = 1) = 1/2 + c_i, and p_s is the product law with parameters c_{i+s}.

**Theorem 2.** Let w(s) ≥ 0 for s ≥ 1, W(n) = Σ_{1≤s≤n} w(s) (all sums over s in this section start at 1), and suppose liminf_n W(n)/n² = 0. (This holds if w(s) = o(s).) Then there is a chain that satisfies the hypotheses of the Theorem (homogeneous kernel, all p_s equivalent to p_0) with Σ_s w(s) D_s < ∞ for which p_s does not converge in total variation.

*Proof.* Choose 2 ≤ N_1 < N_2 < … with N_{j+1} > 4N_j and W(2N_j) ≤ 2^{−j} N_j². This is possible, since W(n)/n² is small along a sequence and W is nondecreasing. Put c_i − c_{i+1} = a N_j^{−3/2} for N_j ≤ i < 2N_j, and 0 for all other i, and let c_i be the sum of the drops from i on. Then c_0 = a Σ_j N_j^{−1/2} < ∞; choose a > 0 with c_0 ≤ 1/8. So c_i ↓ 0.
- *No limit.* For N_j/2 ≤ i < N_j we have c_i ≥ N_j · a N_j^{−3/2} = a N_j^{−1/2}. These ranges are disjoint, and each contributes at least a²/3 to Σ c_i². So Σ c_i² = ∞, and by Kakutani's theorem p_0 is singular to the fair product.
- *Equivalence.* Σ_i (c_i − c_{i+1})² = a² Σ_j N_j^{−2} < ∞, so Σ_i (c_{i+s} − c_i)² ≤ s² a² Σ_j N_j^{−2} < ∞, and p_s is equivalent to p_0 for every s. A limit in total variation would be absolutely continuous with respect to p_0 and would have the finite marginals of the fair product. This is impossible.
- *Weighted sum.* As above, D_s ≤ C Σ_{i≥s} (c_i − c_{i+1})². All terms are nonnegative, so

    Σ_{s≥1} w(s) D_s ≤ C Σ_i W(i) (c_i − c_{i+1})² ≤ C Σ_j N_j · W(2N_j) · a² N_j^{−3} ≤ C a² Σ_j 2^{−j} < ∞. ∎

**Corollary (which weights suffice).** Let w ≥ 0. The implication "Σ w(s) D_s < ∞ ⟹ p_s converges in total variation" holds for all chains that satisfy the hypotheses of the Theorem if and only if liminf_n n^{−2} Σ_{s≤n} w(s) > 0.

*Proof.* If the liminf is 0, use Theorem 2. If it is positive, there are κ > 0 and s_0 with W(s) ≥ κ s(s+1)/2 for all s ≥ s_0. D_s is nonincreasing (§2.1). Summation by parts gives

    Σ_{s≤S} w(s) D_s = Σ_{s<S} W(s) (D_s − D_{s+1}) + W(S) D_S,

and the same formula with the weight s in place of w(s). Comparing the two, Σ_{s≤S} s D_s ≤ κ^{−1} Σ_{s≤S} w(s) D_s + O(1), where the O(1) comes from the terms with s < s_0. So Σ s D_s < ∞, and the Theorem applies. ∎

## 4. Motivation

The theorem was proved for a question about the Kolakoski sequence: whether a hypothetical biased limit law of K could lose mass under the self-similarity of K. There the chain is the "ancestor" chain of a fixed law of the run-length tower, and the hypothesis is a weighted square bound on the fluctuations of tile lengths. The theorem shows that under that bound no mass escapes; with other, unpublished, project results this makes the law an atomic mixture of returning components. This does not settle the density question for K, and the weighted square bound is not known for K. The theorem itself is a general statement about Markov chains.

## 5. Computation

Both programs are Python 3 with the standard library only.
- `code/hellinger.py` checks, in exact and floating-point arithmetic, the backward identity E[v²|F] = 1 and the defect identity (2) on a nonreversible three-state chain (256 cases). It checks the two deterministic inequalities used in (5) and (6) on test arrays, and it prints n² times the sum of adjacent factor losses in the product example of §3 (stable near 0.00195, consistent with D_s ≍ s^{−2}).
- `code/maximal.py` (written by the referee) evaluates the three deterministic sums of §2.2–2.3 directly, not through the intermediate bounds, for nonincreasing sequences of several shapes (the threshold shape 1/(r² log² r), power laws, geometric, and random plateau sequences), n up to 300 and k up to 8192. It prints the ratios to E_n; all stay below 50.

`check.sh` reruns both and compares with `expected/`. The computations check identities and constants; the theorem does not depend on them.

## References
- [CK] I. Chevyrev, A. Korepanov, Rates of memory loss for null recurrent Markov chains, arXiv:2501.10169.
- [Dr] Y. Derriennic, Lois « zéro ou deux » pour les processus de Markov. Applications aux marches aléatoires, Ann. Inst. H. Poincaré Sect. B 12 (1976), 111–129.
- [E] E. Yu. Emel'yanov, Invariant densities and mean ergodicity of Markov operators, Israel J. Math. 136 (2003), 373–379.
- [H] G. H. Hardy, Divergent Series, Oxford, 1949, §6.3.
- [Ka] S. Kakutani, On equivalence of infinite product measures, Ann. of Math. 49 (1948), 214–224.
- [Ko] Z. Kosloff, On the zero-type property and mixing of Bernoulli shifts, Ergodic Theory Dynam. Systems 33 (2013); arXiv:1001.4261.
- [MMT] V. Mikhailets, A. Murach, O. Tsyhanok, A new look at old theorems of Fejér and Hardy, arXiv:2307.15511.
- [OS] D. Ornstein, L. Sucheston, An operator theorem on L¹ convergence to zero with applications to Markov kernels, Ann. Math. Statist. 41 (1970), 1631–1639.
- [SS] M. Scheutzow, D. Schindler, Convergence of Markov chain transition probabilities, Electron. Commun. Probab. 26 (2021); arXiv:2004.10235.
