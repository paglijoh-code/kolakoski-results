# A growth criterion for smooth tiles that implies Keane's conjecture

Author: Johnny Paglino

**Abstract.** Let K = 1,2,2,1,1,2,1,2,2,1,… be the Kolakoski sequence, and let F_j be the largest value of #2 − #1 over
the "tiles" of depth j of the smooth words (defined below; F_j is the largest excess of 2s over 1s in one block of the
j-fold expansion of a single letter, over all choices of phases). We prove: if F_j = o(1.49992^j) along some sequence of j
(equivalently, liminf F_j/1.49992^j = 0), then every limit of empirical measures of K, indeed every shift-invariant measure
on the space of smooth sequences, gives the letter 2 frequency exactly ½; in particular K has density ½ (Keane's
conjecture). More precisely, 2ĝ ≤ F_j/(1.5 − ĝ)^j for every j, where ĝ is the largest deviation of the frequency of 2 from ½
over all invariant measures. This is a **conditional criterion, not a proof of Keane's conjecture**: we do not prove any
bound on F_j. Computation gives F_j exactly for j ≤ 30 (F_30 = 379), growing like 1.25^j, far below 1.49992^j, but finite data
cannot prove the o(·) statement. The criterion is a rate-weakening of a sufficient condition (Chvátal's Conjecture 2) for the
same conclusion, and neither implies nor is implied by Chvátal's Conjecture 1 by the estimates used here. We also report the exact maximal tile length
C_n = max |u|/1.5^n for n ≤ 33; C_33 = 1326821·(2/3)³³ ≈ 2.05022.

**Status.** Version 1.1. Proved (Theorem T), with one imported bound (Nilsson/Chvátal, §3); independently refereed (blind); computations rerun.

**Disclosure.** This result was discovered with AI research tools, directed by the author. The proof was checked by an
independent blind AI referee and all computations were rerun.

---

## 1. Definitions

**Smooth words and sequences.** K is the unique sequence over {1,2} starting with 1 that equals its own sequence of run
lengths. A bi-infinite sequence x over {1,2} is *smooth* if every finite factor of it is a finite smooth word, i.e. none of
the iterated run-length words D(w), D²(w), … of a factor w contains three equal consecutive letters (D(w) is the run-length
word of w with a singleton end run deleted; an end run of length 2 is kept). Every finite factor of K is finite smooth, so every limit of the
empirical measures of K lives on the set X of smooth sequences. X is a closed shift-invariant subset of {1,2}^ℤ; M(X) is the set
of shift-invariant Borel probability measures on X (compact in the weak-* topology). Since a smooth sequence has no 111 or 222,
all of its runs have length 1 or 2, and the run-length sequence D x of x ∈ X is again in X (up to a shift; D^j x is defined for all j).

**Expansion and tiles.** For q ∈ {0,1} and a word w over {1,2}, E_q(w) is the word consisting of runs of lengths w[1], w[2], …
with alternating letters, the first run having letter 1+q. A *type of depth n* is t = (a, γ) with a ∈ {1,2} and
γ = (γ_0,…,γ_{n−1}) ∈ {0,1}ⁿ; its *tile* is u_t = u_n where u_0 = a and u_{j+1} = E_{γ_j}(u_j). There are 2^{n+1} types of
depth n. Write δ(w) = #2(w) − #1(w) and L_t = |u_t|. Put

* F_j = max over types t of depth j of δ(u_t) (for j ≥ 1 it equals the maximum of |δ(u_t)|, because the last phase γ_{j−1}
  complements u_t);
* C_n = max over types t of depth n of L_t/1.5^n.

**Blocks.** For x ∈ X and j ≥ 0 let x^{(j)} = D^j x. A letter a of x^{(j)} generates, in x^{(j−1)}, a run of a equal letters, each of
which generates a run in x^{(j−2)}, and so on; the word thus generated in x = x^{(0)} is exactly the tile u_t of the type t = (a, γ)
where γ_k + 1 is the first letter of the word generated at level k+1. We call it a *level-j block*; level-j blocks tile x.

**ĝ.** ĝ = sup{ |μ[2] − ½| : μ ∈ M(X) }, where μ[2] is the measure of the cylinder {x_0 = 2}. The supremum is attained: μ ↦ μ[2] is
affine and weak-* continuous on a compact convex set, so |μ[2] − ½| is maximal at an extreme point, i.e. an ergodic measure.

## 2. The theorem

**Theorem T.** For every j ≥ 0, 2ĝ ≤ F_j / (1.5 − ĝ)^j.

*Proof.* Take μ ∈ M(X) with |μ[2] − ½| = ĝ. Put μ_0 = μ and, recursively, let μ_{i} be the image of the normalised restriction of μ_{i−1}
to {x : a run of x starts at position 0}, under x ↦ D x (aligned so that the run starting at 0 becomes position 0). The set of run
starts has μ_{i−1}-measure ≥ ½ (no 111, 222), the induced map is the shift on the run-length sequence, so each μ_i is a
shift-invariant probability measure on X.

*Kac.* The run lengths of x^{(i−1)} are the letters of x^{(i)}, so the mean length of a run of x^{(i−1)} under the run-start measure is
∫ x^{(i)}_0 dμ_i = 1 + μ_i[2]. By Kac's lemma (the measure of the run starts is the reciprocal of the mean run length),
μ_{i−1}(run starts) = 1/(1 + μ_i[2]). Hence the set A_j of positions where a level-j block starts has measure
μ(A_j) = Π_{i=1}^{j} (1 + μ_i[2])⁻¹, and its Palm expectation of block length is E[L] = 1/μ(A_j) = Π_{i=1}^{j}(1 + μ_i[2]).
Each μ_i is an invariant measure on X, so μ_i[2] ≥ ½ − ĝ and

  E[L] ≥ (1.5 − ĝ)^j.

*Tower.* The level-j blocks are finite words and the level-j block starts are the base of a Kakutani tower whose column over x ∈ A_j is
the block u_{t(x)} starting at x; the columns cover almost every point. (No ergodic theorem is used; the identity is exact.)
Therefore μ[2] − μ[1] = ∫_{A_j} δ(u_{t(x)}) dμ, and 1 = ∫_{A_j} L_{t(x)} dμ, so

  μ[2] − μ[1] = E[δ(u_t)] / E[L],

with both expectations under the normalised restriction of μ to A_j. Since |δ(u_t)| ≤ F_j for every type t, and μ[2] − μ[1] =
2(μ[2] − ½),

  2ĝ = |E δ| / E[L] ≤ F_j / (1.5 − ĝ)^j. ∎

(The bound for E[L] is a bound on the mean length; there is no pointwise lower bound on tile lengths, since L_t = 1 for the type (1, 0ⁿ).)

## 3. The criterion

**Imported bound (N).** ĝ ≤ 0.00008. Source: Chvátal's walk lemma (V. Chvátal, *Notes on the Kolakoski sequence*, DIMACS Technical
Report 93-84 (1993), p. 5) says that every d-feasible smooth sequence has upper density of 1s at most u_d, and, by the
complement automorphism, of 2s. Apply this to a generic point of each ergodic invariant law on X and integrate over the ergodic decomposition; so the
bound holds for every invariant law on X. J. Nilsson (*Letter frequencies in the Kolakoski sequence*,
Acta Phys. Polon. A 126 (2014), 549–552, p. 552) computed u_34 = 455920839/911696379 = ½ + 7.969·10⁻⁵. (Nilsson states the bound
for K; its extension to every invariant measure on X is the walk lemma, and the identification of his u_34 with Chvátal's u_d at d = 34
rests on the definitions agreeing. The value u_34 is a published computation which we have not reproduced.)
Alternatively, J. Cassaigne and R. Henry (arXiv:2603.10733, Proposition 5.1) state liminf |u|₂/|u| > 1/2 − 0.00008 over all smooth words u; with
the complement this gives (N) and needs no identification of the indices of the two graphs.

**Corollary.** If liminf_j F_j / 1.49992^j = 0, then ĝ = 0, so every invariant measure on X gives 2 frequency ½, and the frequency of 2s
in K exists and equals ½ (Keane's conjecture).

*Proof.* If ĝ > 0 then (N) and Theorem T give, for every j, F_j ≥ 2ĝ (1.5 − ĝ)^j ≥ 2ĝ · 1.49992^j, so liminf F_j/1.49992^j ≥ 2ĝ > 0. For the
last claim, every limit point of the empirical measures of K is in M(X). ∎

Equivalently: if ĝ > 0 then F_j grows at least like (1.5 − ĝ)^j for every j. With Chvátal's u_22 alone (0.50084) the exponent would be 1.49916.

## 4. What is and is not known about F_j

* **Computation.** F_j (j ≤ 30, exact over all 2^{j+1} types): 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 6, 8, 8, 9, 10, 14, 16, 19, 24, 32, 36, 47,
  57, 73, 89, 110, 140, 178, 220, 282, 379 for j = 0,…,30; F_j/1.5^j = 0.0020 at j = 30; F_j ≈ 0.46·1.2465^j for j = 15–30 (a fit; local
  ratios 1.22–1.34). F_29 = 282 agrees with the value f_30 = 282 reported by Chvátal (p. 9) for the largest single-edge excess in his graph G_30 (lengths and δ of tiles do not depend on whether the letter of a block is aligned with its first or last position).
  So the data lie far below the threshold 1.49992^j. This is evidence, not a proof: no finite computation can establish
  F_j = o(1.49992^j).
* **Comparison with Chvátal.** Chvátal's Conjecture 2 asserts F_j = O(1.46157^j) (his f_{j+1}); this implies the hypothesis of the
  Corollary, so the Corollary's hypothesis is strictly weaker than Conjecture 2 in rate (and only needs it along a subsequence).
  Chvátal's Conjecture 1 asks for e_d = O(1.46157^d) for the largest excess e_d over *cycles* of his graph G_d; since e_d ≤ f_d
  it concerns a smaller quantity at the faster rate 1.46157, whereas the Corollary needs the larger quantity F_j at the slower rate
  1.49992, so neither condition implies the other by the inequalities used here. The gain over Conjecture 2 comes from
  replacing his lower bound for the weight of cycles by the Kac mean (1.5 − ĝ)^j. The result is a short consequence of Chvátal's
  inequality u_d ≤ ½ + e_d/(2w_d) together with Nilsson's value of u_34; we do not claim it as a new bound on the frequency.
* **Maximal tile length.** C_n = max_t L_t/1.5^n is non-decreasing in n and satisfies C_{n+1} = max_t [ f_n(t) + |δ(u_t)|/(3·1.5^n) ] with
  f_n(t) = L_t/1.5^n; and f_n(t) = 1 + (1/3)Σ_{j<n} δ(u_j)/1.5^j along the prefixes u_j of the tile. The lengths are exact integers; the quotients are rounded: C_n = 2.0347 (13), 2.0459
  (20), 2.0483 (23), 2.04970 (29), 2.04996 (31), 2.05008 (32), **2.05022 (33)**; the increments for n = 27…33 are 1–2·10⁻⁴. Whether sup_n C_n < ∞ is
  not known (Σ_j F_j/1.5^j < ∞ would imply it). Theorem T does not use C_n.

## References

* V. Chvátal, *Notes on the Kolakoski sequence*, DIMACS Technical Report 93-84 (1993). Conjectures 1 and 2, the walk lemma (p. 5), f_30 (p. 9).
* J. Nilsson, *Letter frequencies in the Kolakoski sequence*, Acta Phys. Polon. A 126 (2014), 549–552.
