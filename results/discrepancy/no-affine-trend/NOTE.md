# No affine trend for the Kolakoski sequence: local excursions about every line

**Author:** Johnny Paglino

**Abstract.** Let K = 1,2,2,1,1,2,… be the Kolakoski sequence and P(n) the sum of its first n terms. We show that K leaves every line locally: for each M there are a length L and a proportion δ > 0 such that, for all large N and all real b, at least δN starts i < N have |P(i+l) − P(i) − bl| > M for some l ≤ L. The slope b may depend on N. Second, if i is drawn from {1,…,N} with probability proportional to 1/i and l uniformly from {1,…,L}, the mean of log(2 + |P(i+l) − P(i) − bl|) tends to infinity as min(N,L) → ∞, even with b refitted for every N and L. For b = 3/2 the first statement is due to C. Liu and C. Liu (preprint 2612.05053), with explicit constants where ours are not; they also prove the second at b = 3/2 for uniform starts, as an upper limit in N followed by the limit in L. Third, the counts of every word of length at most 3 have the same local excursions, and their best affine fits have errors that diverge in the maximum norm and, for n drawn with probability proportional to 1/n, in mean square. The theorem of version 1, that P(n) − βn is unbounded for every real β, follows. For slopes other than 3/2 and for the word counts the proofs use Chvátal's computer-assisted density bound and the classical list of small Pisot numbers. Nothing is proved about the density of K.

**Status.** Proved, given the imports listed in Section 0. The source texts were refereed separately. The merged text, including every passage that had not been read before, was then checked step by step by a further independent referee, who found no gap and asked only for changes of wording and credit. Two short passages were rewritten afterwards on the referee's proposal. The scripts illustrate; only the exact inequalities of Lemma 3.2 enter a proof.

**Removed from version 1.** Part II: its straight-line case is replaced by Theorem B, and its other statements, which had proofs that were sketched in part, are no longer claimed (see `CHANGELOG.md`; the text is in version 1 in the repository history).

**Disclosure.** These results were discovered with AI research tools, directed by the author. The proofs were checked by independent AI referees, and the computations were rerun.

---

## 0. Notation and imports

K = k₁k₂k₃… is the sequence over {1,2} with k₁ = 1 that equals its own sequence of run lengths: run i has length k_i and consists of 1s for odd i, of 2s for even i. P(n) = k₁ + … + k_n and P(0) = 0, so run i occupies the sites P(i−1)+1, …, P(i). The function P is strictly increasing and n ≤ P(n) ≤ 2n. A *cut* n ≥ 0 lies between k_n and k_{n+1}, and K(a,b] = k_{a+1}…k_b. The *error* of (a,b] at slope β is P(b) − P(a) − β(b−a). R(n) = min{j ≥ 0 : P(j) ≥ n} is the index of the run containing site n. H_N = Σ_{t≤N} 1/t, and h(n) = #2 − #1 among the first n terms, so 2P(n) − 3n = h(n).

**Laws.** *Counting law on starts*: each cut 0 ≤ i < N has weight 1/N. *Log law on [1,N]*: Pr(n = t) = 1/(tH_N); then n is *log-distributed*.

**Imports.**
- **[Ch]**, computer-assisted, a technical report. A sequence over {1,2} is 1-feasible; it is d-feasible if its sequence of run lengths is (d−1)-feasible. In every 22-feasible sequence, hence in K, the upper density of 1s and that of 2s are below 0.50084. Used to locate limiting slopes (Lemma 4.2, Section 5.7.2) and for word counts ((6.2), Lemma 6.3).
- **[DP], [HM]**, not computer-assisted as far as we know: the list of Pisot numbers below the golden ratio. Used in Lemma 3.2, for limiting slopes ≠ 3/2 in Theorems A, B and 1. We have not opened either paper; an outside review reports that the printed list [HM, eq. (2)] agrees with the form used here.
- **[FE, Theorem 2]**, only for the rate in Theorem C2. It rests on the preprint [CH], whose density window comes from machine computations.

At slope 3/2 Theorems A and B use no import.

## 1. Results

**Theorem A** (counting law on starts; worst case over the length). For every M > 0 there are L ≥ 1, δ > 0 and N₀ such that for all N ≥ N₀ and all b ∈ ℝ

  #{0 ≤ i < N : max_{1≤l≤L} |P(i+l) − P(i) − bl| > M} ≥ δN.

So b may be chosen after N. A *stack* is a sequence x⁰, x¹, x², … of bi-infinite words over {1,2} such that for every j the word x^{j+1} has a run boundary at cut 0, and its run lengths, with the run that starts at cut 0 numbered 0, are x^j.

**Theorem A′** (worst case). There are no stack, real β and finite B such that every interval of every row has error at most B in absolute value at slope β.

For real b and integers N, L ≥ 1 put

  U_N(b,L) = (1/(NL)) Σ_{i=1}^{N} Σ_{l=1}^{L} log(2 + |P(i+l) − P(i) − bl|),  u_N(L) = inf_{b∈ℝ} U_N(b,L).

**Theorem B.**
- **(i)** (i log-distributed on [1,N], independent l uniform on [1,L])  inf_{b∈ℝ} 𝔼 log(2 + |P(i+l) − P(i) − bl|) → ∞ as min(N,L) → ∞.
- **(ii)** (N log-distributed on [1,X]; given N, i uniform on [1,N] and l independent and uniform on [1,L]; the slope may depend on N, X, L)  (1/H_X) Σ_{N≤X} u_N(L)/N → ∞ as min(X,L) → ∞.

**Corollary B.**
- **(a)** (i uniform on [1,N], l uniform on [1,L]) For every C there is L₀ such that for every L ≥ L₀ the set {N : u_N(L) > C} has lower logarithmic density at least C/log(2+L). In particular lim_{L→∞} limsup_{N→∞} inf_b U_N(b,L) = ∞.
- **(b)** (n log-distributed on [1,N])  inf_{b,c∈ℝ} 𝔼 log(2 + |P(n) − bn − c|) → ∞ as N → ∞.
- **(c)** Theorem B, (b) and the limit in (a) hold with |·|^p in place of log(2+|·|), for every p > 0.
- **(d)** (Y log-distributed on [1,X]; given Y, n uniform on [1,Y]) Let ω_Y = inf_{b,c∈ℝ} (1/Y) Σ_{n≤Y} log(2 + |P(n) − bn − c|). Then (1/H_X) Σ_{Y≤X} ω_Y/Y → ∞ as X → ∞, also with |·|^p, p > 0.
- **(e)** (Y log-distributed on [1,N]; given Y, n uniform on {0,…,Y−1}) Let V_Y be the variance of h(n). Then (1/H_N) Σ_{Y≤N} V_Y/Y → ∞ as N → ∞. This uses no import.

C_w(n) is the number of occurrences of the word w, overlaps allowed, inside k₁…k_n. The words of length 2 and 3 in K are 11, 12, 21, 22, 112, 121, 122, 211, 212, 221.

**Theorem C1** (counting law on starts; worst case over the length). For every M > 0 there are L ≥ 1, δ > 0 and N₀ such that for all N ≥ N₀, all real a and every word w of K with |w| ≤ 3,

  #{0 ≤ i < N : max_{1≤l≤L} |C_w(i+l) − C_w(i) − al| > M} ≥ δN.

Let ‖f‖_{N,∞} = max_{0≤n≤N} |f(n)|, and ‖f‖_{N,p} = (𝔼|f(n)|^p)^{1/p} for 1 ≤ p < ∞, with n log-distributed on [1,N]. Put D_{N,p}(f) = inf_{a,b∈ℝ} ‖f(n) − an − b‖_{N,p}.

**Comparison with P.** For every p ∈ [1,∞] there are C and N₀ such that for all N ≥ N₀, with L = R(N):

  (1.1) κD_{N,p}(P) − C ≤ D_{N,p}(C_w) ≤ κ′D_{N,p}(P) + C for the eight words other than 12 and 21,
  (1.2) λD_{L,p}(P) − C ≤ D_{N,p}(C_w) ≤ λ′D_{L,p}(P) + C for 12 and 21,

where (κ, κ′, λ, λ′) = (0.32, 1.7, 0.32, 0.34) for p = ∞ and (1/12, 3, 1/48, 1) for p < ∞.

**Theorem C2** (maximum norm; worst case). (1.1) and (1.2) hold for p = ∞. For all ten words w and all real a, b, sup_n |C_w(n) − an − b| = ∞. For all large N (not effective), D_{N,∞}(C_w) ≥ log₂log₂⌊(log₂N)^0.58488⌋/160000.

**Theorem C3** (averages; n log-distributed on [1,N]). (1.1) and (1.2) hold for 1 ≤ p < ∞, and D_{N,p}(C_w) → ∞ as N → ∞ for all ten words. So the mean square of C_w(n) − an − b tends to infinity even if a, b are refitted for every N.

**Theorem 1** (version 1). For every real β, sup_n |P(n) − βn| = ∞.

## 2. Comparison with earlier work

**Liu and Liu [LL]** (preprint, 20 December 2026). With D = #1 − #2, D(i+l) − D(i) = −2(P(i+l) − P(i) − 3l/2). Their Theorem 1 is Theorem A for the single slope 3/2, with explicit L and explicit lower density; there it is stronger than ours. New here: all other slopes, with one (L, δ, N₀), and Theorem A′. Their Theorem 2 is the last line of Corollary B(a) with b = 3/2 in place of the infimum. New here: the infimum over b, taken after N and L; X and L tending to infinity independently; a set of good N of positive lower logarithmic density; log-distributed cuts. The use of one logarithm, and the passage from a tight law through a median to a transfer function (Section 5.7.3), are also in their Lemma 4.2. Their proof of Theorem 1 uses the same mechanism as Section 4.3: extrema over nested windows as a short code for positions, the coprimality of 2 and 3, and a count over many scales. Section 4.3 follows [RT]. Their Corollary 2 is the limit in Corollary B(a) at b = 3/2 for the powers |·|^p, p > 0. We did not referee the paper; the authors report complete Lean proofs of both theorems.

**This series.** [FE] bounds the largest error on a prefix from below for all slopes at once, with a rate that rests on a preprint; it contains Theorem 1 but gives no bounded length, frequency or average. [MS] proves Corollary B(e) with a rate.

**Substitutions.** For fixed points of primitive substitutions, bounded discrepancy is characterised by the spectrum of the incidence matrix [Ad1, Ad2]; other eigenvalues on the unit circle may occur. In Section 4.4 all iterates have bounded error at once, which gives the Pisot property without primitivity. That tight sums come from a transfer function is Schmidt's theorem [Sc].

**Word counts.** In a short search we found no statement on the discrepancy of C_w for |w| ≥ 2. The identities of Lemma 6.1 are elementary, and were first observed numerically in unpublished work of this project.

## 3. Two lemmas used throughout

**Lemma 3.1 (two expansions).** The two *expansions* of a word w = w₁…w_m over {1,2} are the words made of runs of lengths w₁, …, w_m with alternating letters, one beginning with a 1 and one with a 2. They are complementary, have the same length ℓ = Σw_i, and their letter sums add to 3ℓ. Hence, if η ≥ 0 and |2β − 3| > 2η, at most one of them has mean letter within η of β.

*Proof.* At each site the two letters are 1 and 2. If both means were within η of β, their sum 3 would be within 2η of 2β. ∎

K(P(a), P(b)] is the expansion of K(a,b] that begins with a 1 if a is even and with a 2 if a is odd.

**Lemma 3.2 (given [DP], [HM]).** No Pisot number lies in [1.499, 1.501].

*Proof.* By [HM, eq. (2)], every Pisot number below the golden ratio is a root of x^r(1 + x − x²) = 1 or of x^r(1 + x − x²) = x² − 1 (r ≥ 1), or of x⁶ − 2x⁵ + x⁴ − x² + x − 1 (up to factors that vanish only at ±1). Let [a,b] = [1.499, 1.501]; the inequalities below are checked in exact fractions in `code/pisot_check.py`. On [a,b], 1 + x − x² > 0, so g_r(x) = x^r(1 + x − x²) increases in r. For r ≤ 3, g_r(x) ≤ g₃(x) ≤ b³(1 + a − a²) < 1 < a² − 1 ≤ x² − 1. For r ≥ 4, g_r(x) ≥ g₄(x), and g₄ decreases on [a,b], since its derivative is x³(4 + 5x − 6x²) < 0; so g₄(x) ≥ g₄(b) > b² − 1 ≥ x² − 1 > 1. So neither family has a root in [a,b]. The sextic is negative there by termwise bounds. ∎

The next Pisot number, 1.50159…, is so close that a density bound of about the precision of [Ch] is needed.

## 4. Proof of Theorem A

In a row x^j of a stack the letter x^j_u lies between the cuts u and u+1. Put P_j(u) = Σ_{0≤r<u} x^j_r for u ≥ 0 and P_j(u) = −Σ_{u≤r<0} x^j_r for u < 0. Then run u of x^{j+1} is the cut interval [P_j(u), P_j(u+1)), and the letters of the runs alternate with u. For u < v the error of the interval [u,v) is P_j(v) − P_j(u) − β(v−u).

### 4.1 Failure gives a bounded stack

**Lemma 4.1.** If Theorem A fails for M, there are a stack and a β ∈ [1,2] for which all intervals of all rows have absolute error at most 2M.

*Proof.* Call a start *bad* if the maximum in Theorem A exceeds M. Failure says: for every L, δ there are arbitrarily large N and a b with fewer than δN bad starts i < N. Take L = k, δ = 4^{−k}, and such N_k ≥ 8^k and b_k. Put J = ⌊k/4⌋, S = ⌊k/2⌋.

*A start with good images.* For integers S ≤ i < N_k/2^{J+1} and 0 ≤ j ≤ J the cut P^j(i) − S lies in [0, N_k). For fixed j it is injective in i, so at most (J+1)4^{−k}N_k ≤ 2^{−J−2}N_k values of i have a bad cut among P^j(i) − S, 0 ≤ j ≤ J (J+1 ≤ 2^J and 4^{−k} ≤ 2^{−2J−2} for k ≥ 1). There are at least 2^{−J−1}N_k − S values of i, and 2^{−J−2}N_k > S since N_k ≥ 8^k. So some i_k has all the cuts P^j(i_k) − S (0 ≤ j ≤ J) good.

*Intervals.* If a is good, then for a ≤ v < v′ ≤ a+k, subtracting the two errors measured from a gives |P(v′) − P(v) − b_k(v′−v)| ≤ 2M. So this holds for all v < v′ in [P^j(i_k) − S, P^j(i_k) − S + k], j ≤ J.

*Limit.* Put x^{j,k}_r = k_{P^j(i_k)+r+1} for −S ≤ r < k−S. Pass to a subsequence of k along which x^{j,k}_r converges for all j ≥ 0 and r ∈ ℤ, say to x^j_r. A good cut gives |P(a+k) − P(a) − b_k k| ≤ M, so b_k ∈ [1 − M/k, 2 + M/k]; pass to a further subsequence with b_k → β ∈ [1,2]. The error bound 2M passes to the limit for each interval.

*Stack property.* Run n+1 of K occupies the cuts [P(n), P(n+1)) and has length k_{n+1}. Hence the cut P^{j+1}(i_k) = P(P^j(i_k)) is a run boundary, and the runs from there on, and back from there, have lengths k_{P^j(i_k)+r+1}, r ∈ ℤ, as far as the window reaches. A bounded part of x^{j+1} depends on a bounded part of these data, so the limit has the stack property. ∎

*Law.* The law of P^j(i) is dominated by 2^{J+1} times the counting law on [0,N); the choice δ = 4^{−k} pays for this factor.

### 4.2 A bounded stack: notation and the range of β

By Lemma 4.1, Theorem A follows from Theorem A′. Suppose that a stack, β and B ≥ 1 contradict Theorem A′. For rows k ≤ i let σ_{k,i} = P_{i−1}∘…∘P_k (the identity for i = k) map cuts of row k to cuts of row i. These maps are strictly increasing, fix 0, and satisfy σ(v) − σ(u) ≥ v − u for u < v. If D_i = σ_{k,i}(v) − σ_{k,i}(u), then

  (4.1) D_{i+1} = βD_i + e_i, |e_i| ≤ B,

because D_{i+1} is the letter sum of the interval [σ_{k,i}(u), σ_{k,i}(v)) of row i. The *image* in row j+1 of an interval [u,v) of row j is [P_j(u), P_j(v)). Its word is an expansion of the word of [u,v); which of the two is decided by the row and the parity of u.

**Lemma 4.2 (given [Ch]).** β ∈ (1.49916, 1.50084).

*Proof.* The one-sided word x^{22}[0,∞) has run lengths x^{21}[0,∞), since cut 0 is a run boundary; this has run lengths x^{20}[0,∞), and so on. So x^{22}[0,∞) is 22-feasible. By the error bound its density of 2s exists and equals β−1, and that of 1s is 2−β. By [Ch] both are below 0.50084. ∎

### 4.3 The case β = 3/2

Put g_j(u) = 2P_j(u) − 3u. It is an integer, g_j(u) ≡ u (mod 2), and |g_j(u) − g_j(v)| ≤ 2B for all u, v. For a finite set A of cuts of row j let top(A) = max_A g_j. Fix integers m ≥ 4B and put I = 8m, T = 2^I. Fix a row k and a cut c ≥ 0 of row k. Write σ_j = σ_{k,k+j}. For c ≤ x < c+T and 0 ≤ j < I let

  Λ_j = [σ_j(c), σ_j(c+T+3m)],  Ω_j(x) = [σ_j(x), σ_j(x+3m)] ⊂ Λ_j  (closed sets of cuts of row k+j),
  δ_j(x) = top Λ_j − top Ω_j(x) ≥ 0.

**Lemma 4.3.** The map x ↦ (word of [x, x+3m) in row k; δ_0(x), …, δ_{I−1}(x)) is injective on c ≤ x < c+T.

*Proof.* Suppose x < x′ have equal codes. We show for 0 ≤ j ≤ I that the words of row k+j between the end cuts of Ω_j(x) and of Ω_j(x′) are equal, and that D_j := σ_j(x′) − σ_j(x) equals (3/2)^j(x′−x). This holds for j = 0. Suppose it holds for some j < I. As the words are equal, top Ω_j(x) − g(σ_j x) = top Ω_j(x′) − g(σ_j x′), where g = g_{k+j}. As δ_j(x) = δ_j(x′) and Λ_j is common, the tops are equal, so g(σ_j x) = g(σ_j x′). Hence σ_j x ≡ σ_j x′ (mod 2), and the equal words have equal images, the words of Ω_{j+1}(x) and Ω_{j+1}(x′). Also 2D_{j+1} = 3D_j + g(σ_j x′) − g(σ_j x) = 3D_j. At j = I we get 2^I D_I = 3^I(x′−x), so 2^I divides x′−x, but 0 < x′−x < 2^I. ∎

**Lemma 4.4.** Σ_{x=c}^{c+T−1} Σ_{j<I} δ_j(x) > TI/32.

*Proof.* The number of vectors in ℤ_{≥0}^I with sum at most I/16 is at most z^{−I/16}(1−z)^{−I} for 0 < z < 1. At z = 1/16 this is 2^{I/4}(16/15)^I < 2^{0.3432 I}. There are at most 2^{3m} words. So at most 2^{3m + 2.746m} < 2^{8m−1} = T/2 codes have Σδ_j ≤ I/16. By Lemma 4.3 more than T/2 starts have Σ_j δ_j(x) > I/16. ∎

**Lemma 4.5.** For R₀ ≥ T² and a cut y of row i put G_i(y) = top[y−R₀, y+R₀] − top[y−m, y+m] ≥ 0. For N ≥ 1 let E_i = [0, σ_{0,i}(N)) in row i, and let avg_i be the average over the cuts in E_i. There is N₀(m,B) such that for all N ≥ N₀ and all rows k, Σ_{j<I} avg_{k+j} G_{k+j} ≥ I/128.

*Proof.* (a) *Pointwise.* Let y ∈ Y_j(x) := [σ_j(x+m), σ_j(x+2m)). Since σ_j does not shrink intervals, [y−m, y+m] ⊂ Ω_j(x). Also y ∈ Λ_j, and Λ_j has length at most 2^j(T+3m) ≤ 2^{I−1}·2T = T² ≤ R₀, so Λ_j ⊂ [y−R₀, y+R₀]. Hence G_{k+j}(y) ≥ δ_j(x).

(b) *Sizes.* With r = 3/2, (4.1) gives |D_j − r^jD_0| ≤ BΣ_{i<j}r^i ≤ 2Br^j. So |Y_j(x)| ≥ r^j(m−2B) ≥ r^jm/2, and with n_i := σ_{0,i}(N) also n_{k+j} ≤ r^j(n_k+2B).

(c) *Multiplicity.* A cut y with σ_j(a) ≤ y < σ_j(a+1) lies in Y_j(x) exactly when x+m ≤ a < x+2m, so for at most m values x.

Take the A = ⌊(n_k−2m)/T⌋ chunks c = 0, T, …, (A−1)T of row k. For x < AT the sets Y_j(x) lie in E_{k+j}. By (a)–(c), Σ_{x<AT} δ_j(x)·r^jm/2 ≤ mΣ_{y∈E_{k+j}}G_{k+j}(y). Sum over j and use Lemma 4.4 and r^{−j} ≤ (n_k+2B)/n_{k+j}:

  ATI/32 ≤ Σ_{j<I} 2r^{−j} Σ_{y∈E_{k+j}} G_{k+j}(y) ≤ 2(n_k+2B) Σ_{j<I} avg_{k+j}G_{k+j}.

Since n_k ≥ N, the quotient AT/(n_k+2B) is at least 1/2 for N ≥ N₀(m,B), whatever k is. ∎

*Conclusion for β = 3/2.* Let Q be an integer with Q > 256B. Put m₁ = ⌈4B⌉ and m_{q+1} = 2^{16m_q} (this is T² for m = m_q). Let G^{(q)} be G of Lemma 4.5 with m = m_q, R₀ = m_{q+1}. For each cut y of each row the sum over q telescopes:

  Σ_{q=1}^{Q} G^{(q)}_i(y) = top[y−m_{Q+1}, y+m_{Q+1}] − top[y−m₁, y+m₁] ≤ top[y−m_{Q+1}, y+m_{Q+1}] − g_i(y) ≤ 2B.

Let H be a common multiple of 8m₁, …, 8m_Q, and N larger than all N₀(m_q,B). Lemma 4.5, applied to consecutive groups of 8m_q rows, gives Σ_{i<H} avg_iG^{(q)}_i ≥ H/128 for each q. Sum over q: QH/128 ≤ 2BH, so Q ≤ 256B, a contradiction. ∎

The code by window tops and the average over scales come from [RT]; [LL] use a similar code and count.

### 4.4 The case β ≠ 3/2

**Step 1. The word determines the image.** Fix an integer m with m|β−3/2| > B. Let 𝒲 be the set of words of length m that occur in some row; it is finite. The image of an occurrence of w ∈ 𝒲 is an interval of the next row, of length Σw ≥ m and error at most B, so its mean letter is within B/m of β. By Lemma 3.1 with η = B/m all occurrences of w, in all rows, have the same image; call it Φ(w).

**Step 2. A substitution.** For w ∈ 𝒲 with first letter w₀ define θ(w) as the list of the w₀ words Φ(w)[t, t+m), 0 ≤ t < w₀. They fit: |Φ(w)| = Σw is at least m, and at least m+1 if w₀ = 2. They occur in rows, so θ maps 𝒲 to words over 𝒲. Let X^j be the bi-infinite word over 𝒲 with X^j_u = x^j[u, u+m). For 0 ≤ t < x^j_u we have X^{j+1}_{P_j(u)+t} = Φ(X^j_u)[t, t+m). So the image of the interval [u,v) of row j, read in X^{j+1}, is θ applied to the word X^j[u,v).

For a word V over 𝒲 let |V| be its length and s(V) the sum of the first letters of its symbols. Then |θ(V)| = s(V). Put F(V) = s(V) − β|V|. F is additive, and F(θⁿV) = |θ^{n+1}V| − β|θⁿV|. If V occurs in some X^j, then F(V) is the error of an interval of row j, so |F(V)| ≤ B. All θⁿ(w), w ∈ 𝒲, occur in rows, and so do their factors.

**Step 3. Two returns.** *Some w ∈ 𝒲 occurs at least twice in θ^h(w) for some h ≥ 1.* Consider the directed multigraph on 𝒲 with an edge w → v for each occurrence of v in θ(w). Occurrences of w in θ^h(w) are paths of length h from w to w. If a vertex has two outgoing edges inside its strongly connected component, extend them to closed paths γ₁, γ₂ at that vertex, with different first edges; then γ₁^{|γ₂|} and γ₂^{|γ₁|} are different closed paths of the same length. Otherwise every component is a single vertex without edges or a simple cycle, and there are O(n^{|𝒲|}) paths of length n from any vertex. That is impossible: for a word V of X⁰ of length n₀ > B/(β−1), (4.1) gives |θⁿV| ≥ βⁿ(n₀ − B/(β−1)), which is exponential in n, and |θⁿV| counts the paths of length n from the symbols of V.

Write θ^h(w) = A w … = A U w …, where A is the prefix before one occurrence of w and AU the prefix before a later one. So U is nonempty and its first symbol is w. Put d_n = |θⁿU| ≥ 1.

**Step 4. Σ_n |d_{n+1} − βd_n| < ∞.** Fix 0 ≤ s < h and q ≥ 1. In θ^h(w) choose one of the two marked copies of w, then one of the two in the θ^h-image of that copy, and so on, q times. The prefix of θ^{hq}(w) before the final copy is the concatenation, over i = q−1, …, 0, of θ^{hi}(A) or θ^{hi}(AU), with the q choices independent. Apply θ^s. The 2^q resulting words are prefixes of θ^{hq+s}(w), so F of each lies in [−B,B]. Since the choices are independent and F is additive, the largest value minus the smallest is Σ_{i<q}|F(θ^{hi+s}U)|. So

  Σ_{i<q} |d_{hi+s+1} − βd_{hi+s}| ≤ 2B  for all q and all 0 ≤ s < h.

Summing over s gives Σ_n|e_n| ≤ 2hB, where e_n = d_{n+1} − βd_n.

**Step 5. β is a Pisot number.** Put λ = lim β^{−n}d_n = d_0 + Σ_n β^{−n−1}e_n and t_n = λβⁿ − d_n = Σ_{r≥0}β^{−r−1}e_{n+r}. Then Σ_n|t_n| ≤ (β−1)^{−1}Σ_n|e_n| < ∞. Also λ ≠ 0, since λ = 0 would give d_n = −t_n → 0, but d_n ≥ 1. Let D(z) = Σ_n d_nzⁿ. If 𝐌 is the incidence matrix of θ and a the vector of symbol counts of U, then D(z) = 1ᵀ(I−z𝐌)^{−1}a. So D ∈ ℚ(z), and each pole of D is the reciprocal of an eigenvalue of the integer matrix 𝐌. On the other hand

  D(z) = λ/(1−βz) − Σ_n t_nzⁿ.

The last series is a rational function bounded on |z| < 1, so it has no pole with |z| ≤ 1. As λ ≠ 0, 1/β is the only pole of D in |z| ≤ 1. So β is an eigenvalue of 𝐌, an algebraic integer. Write D = p/q₀ in lowest terms over ℚ. Then q₀(1/β) = 0, so q₀(1/β′) = 0 for every conjugate β′ of β, and 1/β′ is a pole of D. If β′ ≠ β then |1/β′| > 1. As β > 1, β is a Pisot number.

**Step 6.** By Lemma 4.2, β ∈ [1.499, 1.501], which contradicts Lemma 3.2. This proves Theorem A′ for β ≠ 3/2, hence Theorem A′, and Theorem A by Lemma 4.1. ∎

## 5. Proof of Theorem B

### 5.1 Reductions

**(ii) implies (i).** For fixed b, L let f(i) = (1/L)Σ_{l≤L} log(2+|P(i+l)−P(i)−bl|). Then

  (1/H_X)Σ_{N≤X} U_N(b,L)/N = (1/H_X) Σ_{i≤X} f(i) Σ_{N=i}^{X} 1/N² ≤ (2/H_X) Σ_{i≤X} f(i)/i,

as Σ_{N≥i} 1/N² ≤ 1/i² + 1/i ≤ 2/i. So the infimum in (i) with N = X is at least half the quantity in (ii), also if b is held at 3/2 in both. ∎

**Corollary B(a).** Given C, Theorem B(ii) gives m with (1/H_X)Σ_{N≤X} u_N(L)/N ≥ 2C for all X, L ≥ m. Since |P(i+l)−P(i)−3l/2| ≤ l/2, u_N(L) ≤ log(2+L). Hence 2C ≤ C + log(2+L)·Pr(u_N(L) > C) for N log-distributed on [1,X], for every X ≥ m. ∎

**Corollary B(b), (c).** Suppose N → ∞ along a sequence with b, c (depending on N) and 𝔼 log(2+|ρ(n)|) ≤ C₀, where ρ(n) = P(n) − bn − c. By Markov some fixed s has Pr(|ρ(n)| ≤ s) ≥ 1/2, so for large N there are n₁ < n₂ with |ρ| ≤ s, and |b| ≤ 2 + 2s. Put N′ = ⌊N/2⌋, L = ⌊log N⌋, i log-distributed on [1,N′], l uniform on [1,L]. Use log(2+|ρ(i+l)−ρ(i)|) ≤ log(2+|ρ(i+l)|) + log(2+|ρ(i)|). The second term has mean at most (H_N/H_{N′})C₀. For i ≥ L, i+l ≤ 2i ≤ N, so 1/i ≤ 2/(i+l) and the first term contributes at most 2(H_N/H_{N′})C₀. The starts i < L contribute at most log(2+(4+2s)L)·H_L/H_{N′} → 0. So the expectation in Theorem B(i) stays bounded with min(N′,L) → ∞, a contradiction. For powers use log(2+t) ≤ log 3 + t^p/p for t ≥ 0. ∎

**Corollary B(d).** Let N, L ≥ 1, let b, c be real and ρ(n) = P(n) − bn − c. Then P(i+l) − P(i) − bl = ρ(i+l) − ρ(i). As log(2+|s−t|) ≤ log(2+|s|) + log(2+|t|), and as the cuts i+l with l fixed and 1 ≤ i ≤ N are distinct elements of [1, N+L],

  u_N(L) ≤ U_N(b,L) ≤ (2/N)Σ_{n=1}^{N+L} log(2+|ρ(n)|).

Take the infimum over b, c: u_N(L) ≤ 2((N+L)/N)·ω_{N+L}. If N ≥ L, then (N+L)/N² ≤ 4/(N+L). If N < L, use u_N(L) ≤ log(2+L). So

  Σ_{N=1}^{X} u_N(L)/N ≤ H_L·log(2+L) + 8Σ_{Y=1}^{X+L} ω_Y/Y.

Given G > 0, Theorem B(ii) provides L such that (1/H_X)Σ_{N≤X}u_N(L)/N ≥ G for all X ≥ L. Fix this L, divide by H_X and let X → ∞. Since H_{X+L}/H_X → 1, the lower limit of (1/H_X)Σ_{Y≤X}ω_Y/Y is at least G/8. G was arbitrary. Powers are treated as in (c). ∎

**Corollary B(e).** With b held at 3/2, Theorem B(ii) needs no import, and the proof of (d) with p = 2 gives (1/H_N)Σ_{Y≤N} ω′_Y/Y → ∞ for ω′_Y = inf_c (1/Y)Σ_{n≤Y} |P(n) − 3n/2 − c|². This is a quarter of the variance of h(n) for n uniform on {1,…,Y}. As |h(n) − h(n−1)| = 1, its square root is at most (√V_Y + 1)/2. So ω′_Y ≤ (V_Y + 1)/2, and the claim follows. ∎

It remains to prove (ii). Sections 5.2–5.6 define a *tower* and prove that none exists; Section 5.7 shows that failure of (ii) would produce one.

### 5.2 Towers

σ is the shift on {1,2}^ℤ, (σW)(i) = W(i+1). Let 1.499 ≤ β ≤ 1.501. A **β-tower** consists of a shift-invariant Borel probability ν on {1,2}^ℤ, a Borel function H : {1,2}^ℤ → ℝ, and, on some probability space, random words W_j ∈ {1,2}^ℤ, random maps Y_j : ℤ → ℤ and random bits π_j ∈ {0,1} (j ≥ 0), such that almost surely (T1), (T2) hold, and (T3)–(T5) hold.

- **(T1)** Y₀(x) = x, Y_j(0) = 0, Y_j is strictly increasing, and Y_{j+1}(x′) − Y_{j+1}(x) = Σ_{Y_j(x)<r≤Y_j(x′)} W_j(r) for x < x′.
- **(T2)** W_{j+1} on (Y_{j+1}(x), Y_{j+1}(x′)] is the concatenation, over r from Y_j(x)+1 to Y_j(x′), of W_j(r) equal letters, which are 1s if π_j + r is odd and 2s if it is even.
- **(T3)** The law of (W_j, Y_j, π_j)_{j≥0} is invariant under S: W_j ↦ σ^{Y_j(1)}W_j, Y_j ↦ Y_j(·+1) − Y_j(1), π_j ↦ π_j + Y_j(1) mod 2.
- **(T4)** For every j and every Borel F ≥ 0, 𝔼 Σ_{0≤r<Y_j(1)} F(σ^r W_j) ≤ 2β^j ∫F dν.
- **(T5)** H(σW) = H(W) + W(1) − β for ν-a.e. W, and ∫ log(2+|H|) dν < ∞.

*Model:* n is a random cut of K, W_j(r) = k_{P^j(n)+r}, Y_j(x) = P^j(n+x) − P^j(n), π_j = P^j(n) mod 2. (Here W_j(r) lies between the cuts r−1 and r, unlike x^j_r in Section 4.)

By (T3), applying (T4) to S^x-images and adding, for T ≥ 1:

  (5.1) 𝔼 Σ_{0≤r<Y_j(T)} F(σ^r W_j) ≤ 2β^j T ∫F dν.

The set where (T5) fails at some shift of W is shift-invariant and ν-null; by (T4), as Y_j(1) ≥ 1, a.s. no W_j lies in it. So with H_j(r) = H(σ^r W_j), a.s. for all j and r < r′

  (5.2) H_j(r′) − H_j(r) = Σ_{r<i≤r′} (W_j(i) − β); in particular |H_j(r+1) − H_j(r)| ≤ 1.

Write h_j(x) = H_j(Y_j(x)). (This is not the discrepancy h.) For fixed j the process x ↦ h_j(x) is stationary, jointly in j, by (T3). From (T1) and (5.2),

  (5.3) Y_{j+1}(x′) − Y_{j+1}(x) = β(Y_j(x′) − Y_j(x)) + h_j(x′) − h_j(x),

and dividing by β^{j+1} and summing,

  (5.4) β^{−j}(Y_j(x′) − Y_j(x)) − (x′ − x) = Σ_{i<j} β^{−i−1}(h_i(x′) − h_i(x)).

### 5.3 Stopping costs one logarithm

Let A_j(x) = Σ_{i≤j} β^{−i}|h_i(x)|, A_{−1} = 0, A_∞ = lim A_j. We stop a cut when A_j crosses B, and charge each capped height q above √B β^{j/2} to at least q/2 sites around it.

**Lemma 5.1.** For B ≥ 4, Pr(A_∞(0) > B) ≤ 6/√B + 16 ∫_{2|H|>√B} (1 + 5 log(2+|H|)) dν. Hence Pr(A_∞(0) > B) → 0 as B → ∞.

*Proof.* Fix J and T. For 0 ≤ j ≤ J let U_j = {x ∈ [0,T) : A_{j−1}(x) ≤ B} (the starts not stopped before level j) and c_j(x) = min(β^{−j}|h_j(x)|, B).

(i) If A_J(x) > B, let τ be the first j with A_j(x) > B. Then x ∈ U_j for j ≤ τ, and Σ_{j≤τ} c_j(x) ≥ min(A_τ(x), A_{τ−1}(x) + B) ≥ B. Therefore B·#{x ∈ [0,T) : A_J(x) > B} ≤ Σ_{j≤J} Σ_{x∈U_j} c_j(x).

(ii) If x, x′ ∈ U_j, then (5.4) bounds |β^{−j}(Y_j(x′)−Y_j(x)) − (x′−x)| by A_{j−1}(x)+A_{j−1}(x′) ≤ 2B.

(iii) Put θ_j = √B β^{−j/2}. The terms with c_j(x) ≤ θ_j contribute at most TΣ_jθ_j ≤ 6T√B, since 1/(1−1.499^{−1/2}) < 6.

(iv) Let V_j be the set of x ∈ U_j with c_j(x) > θ_j. For x ∈ V_j put q = β^j c_j(x), so √B β^{j/2} < q ≤ Bβ^j and q ≤ |h_j(x)|. Let J_x be the set of integers r with |r − Y_j(x)| ≤ q/2. It has 2⌊q/2⌋+1 ≥ q/2 elements. On J_x, by (5.2), |H_j(r)| ≥ |h_j(x)| − q/2 ≥ q/2 > a_j := ½√B β^{j/2}. If r ∈ J_x ∩ J_{x′}, then |Y_j(x)−Y_j(x′)| ≤ Bβ^j, so |x−x′| ≤ 3B by (ii). Hence each r lies in at most 3B+1 ≤ 4B of the sets J_x. All J_x lie in [−Bβ^j/2, Y_j(T−1)+Bβ^j/2], which has at most Bβ^j+1 integers outside [0,Y_j(T)). So

  Σ_{x∈V_j} c_j(x) ≤ 2β^{−j} Σ_{x∈V_j} #J_x ≤ 8Bβ^{−j}( #{0≤r<Y_j(T) : |H_j(r)| > a_j} + Bβ^j + 1 ).

By (5.1) its expectation is at most 16BT ν(|H| > a_j) + 8B(B+1).

(v) Add over j ≤ J, divide by BT, use stationarity of A_J(x) in x, and let T → ∞ with J fixed: Pr(A_J(0) > B) ≤ 6/√B + 16 Σ_{j≥0} ν(|H| > a_j). Now let J → ∞. For fixed H the number of j ≥ 0 with β^{j/2} < 2|H|/√B is 0 unless 2|H| > √B, and is then at most 1 + 2log(2|H|/√B)/log β ≤ 1 + 5 log(2+|H|), as B ≥ 4 and 2/log 1.499 < 5. The integral tends to 0 by (T5). ∎

### 5.4 Good starts, and reading the height from the word

Fix B ≥ 4 with Pr(A_∞(0) > B) ≤ 1/16, and an integer m ≥ 2B. Call x **good** if A_∞(x) ≤ B and A_∞(x+3m) ≤ B; Pr(x good) ≥ 7/8. Let ℓ_j(x) = Y_j(x+3m) − Y_j(x) and let w_j(x) be the word of W_j on (Y_j(x), Y_j(x+3m)], of length ℓ_j(x). For good x, (5.4) gives |β^{−j}ℓ_j(x) − 3m| ≤ 2B, so

  (5.5) ℓ_j(x) ≥ 2mβ^j for all j ≥ 0.

**Lemma 5.2.** Let g : {1,2}^ℤ → ℝ depend only on the letters W(1−c),…,W(c), c ≥ 1, and let j satisfy mβ^j ≥ 2c. There is a function α of finite words (depending on g, β) such that for a_j(x) = α(w_j(x)) and all t > 0, Pr(x good, |a_j(x) − h_j(x)| ≥ t) ≤ 24 ν(|g − H| ≥ t).

*Proof.* Let w have length ℓ ≥ 4c and M = {u ∈ ℤ : ℓ/4 ≤ u ≤ 3ℓ/4}. For u ∈ M the letters u−c+1,…,u+c lie inside w; let p(u) = g(these letters) − Σ_{i≤u}(w(i) − β), and let α(w) be the lower median of p over M. For w = w_j(x) and r = Y_j(x)+u, (5.2) gives p(u) − h_j(x) = (g−H)(σ^r W_j). If |α(w) − h_j(x)| ≥ t, then |p(u) − h_j(x)| ≥ t for at least half of the u ∈ M. As #M ≥ ℓ/2 − 1 ≥ ℓ/4, by (5.5) these are at least ℓ/8 ≥ mβ^j/4 sites r in (Y_j(x), Y_j(x+3m)] with |g−H|(σ^rW_j) ≥ t. A site r lies in (Y_j(x), Y_j(x+3m)] for at most 3m values of x. So the expected number of x ∈ [0,T) with the event is at most (4/(mβ^j))·3m·2β^j(T+3m) ν(|g−H| ≥ t), by (5.1). Divide by T, use stationarity, let T → ∞. ∎

For ε > 0 let z_j(x) be the nearest integer to (a_j(x) − h_j(x))/ε (ties up). For good x, x′:

  (5.6) w_j(x) = w_j(x′) and z_j(x) = z_j(x′) imply |h_j(x) − h_j(x′)| ≤ ε.

**Lemma 5.3 (cheap codes).** Let ε, ξ > 0. There are c, g as in Lemma 5.2 such that for every m ≥ max(2B, 2c), every I and every T there is an outcome (outside any given null set) in which at least 3T/4 starts x ∈ [0,T) are good and have (z_0(x),…,z_{I−1}(x)) in a fixed set of at most 2^{ξI} vectors.

*Proof.* Let ω(0) = 0 and ω(z) = 1 + log₂(1+|z|) for z ≠ 0. For κ ≥ 2, S_κ := Σ_z 2^{−κω(z)} = 1 + 2Σ_{k≥1}(2(1+k))^{−κ} → 1 as κ → ∞. The number of vectors in ℤ^I with Σω(z_j) ≤ ηI is at most 2^{κηI}S_κ^I. Choose κ, then η, so that this is at most 2^{ξI}. Let ψ(t) = 0 for t < ε/2 and ψ(t) = 1 + log₂(3/2 + t/ε) for t ≥ ε/2, a nondecreasing function with ω(z_j(x)) ≤ ψ(|a_j(x) − h_j(x)|) and ψ(t) ≤ C_ε log(2+t).

*Choice of g.* Given η′ > 0 there is a cylinder function g with ∫ψ(|g−H|)dν ≤ η′: take s with ∫_{|H|>s} C_ε log(2+2|H|)dν ≤ η′/2, and a cylinder function g with |g| ≤ s and ν(|H|≤s, |g−H| ≥ ε/2) so small that its product with C_ε log(2+2s) is at most η′/2 (cylinder functions approximate H·1_{|H|≤s} in measure). On {|H|>s}, |g−H| ≤ 2|H|.

By Lemma 5.2 and integration of tails, 𝔼[1_{x good} ω(z_j(x))] ≤ 24η′ for every j ≥ 0 (note mβ^j ≥ m ≥ 2c). Take η′ = η/192. By Markov the probability that x is good and Σ_{j<I}ω(z_j(x)) > ηI is at most 1/8. So a start is good with code in the list with probability at least 3/4; take the expected number of such starts. ∎

### 5.5 No tower at β = 3/2

Take ε = 1/4, ξ = 1/2, then g, m, and later I, T. Suppose two starts x, x′ as in Lemma 5.3 have the same word w_0 and the same code. Let D_j = Y_j(x′) − Y_j(x). Assume w_j(x) = w_j(x′) (true for j = 0), j < I. By (5.3) and (5.6), |2D_{j+1} − 3D_j| ≤ 2ε < 1, so 2D_{j+1} = 3D_j, D_j is even, π_j + Y_j(x) ≡ π_j + Y_j(x′) mod 2, and by (T2) w_{j+1}(x) = w_{j+1}(x′). By induction D_I = (3/2)^I D_0 is an integer, so 2^I divides x′ − x. Hence each class (word, code) has at most T2^{−I}+1 members in [0,T), and 3T/4 ≤ 2^{3m+I/2}(T2^{−I}+1). Choose I with 2^{3m−I/2} < 1/4, then T large. Contradiction.

### 5.6 No tower at β ≠ 3/2

**The word fixes the phase.** Take m with also |2β−3| > 2B/m, and let x be good. The word w_{j+1}(x) is one of the two expansions of w_j(x) (by the parity φ_j(x) of π_j + Y_j(x)). Its length is ℓ_{j+1}(x) and its letter sum is ℓ_{j+2}(x), and by (5.3) and (5.5) |ℓ_{j+2}/ℓ_{j+1} − β| ≤ 2Bβ^{j+1}/(2mβ^{j+1}) = B/m. By Lemma 3.1 with η = B/m, w_{j+1}(x) is the only expansion of w_j(x) whose mean is within B/m of β: there is one partially defined map Ψ on words, the same for all good starts, with w_{j+1}(x) = Ψ(w_j(x)) for all j ≥ 0. Also φ_j(x) is determined by w_{j+1}(x) (by its first letter).

**Step A: β is an algebraic integer, a root of a polynomial with coefficients in {−1,0,1} and leading coefficient ±1.** Suppose not. Then the 2^I numbers Σ_{j<I} a_jβ^j, a ∈ {0,1}^I, are distinct for every I. Take ε = 1/50, ξ = 1/10, g from Lemma 5.3, m as above. Fix a member x of a class of starts from Lemma 5.3 with common w_0 and common code. For another member x′ put D_j = Y_j(x′) − Y_j(x). The words w_j agree for all j, so |D_{j+1} − βD_j| ≤ ε for j < I by (5.3), (5.6). With z = β^{−I}D_I,

  |β^jz − D_j| = |Σ_{i=j}^{I−1} β^{j−i−1}(D_{i+1} − βD_i)| ≤ ε/(β−1) ≤ 3ε, 0 ≤ j ≤ I.

So |β^jt − D_j| ≤ 4ε for j < I on the interval |t − z| ≤ εβ^{−I}. These intervals are disjoint for different x′, since |z − (x′−x)| ≤ 3ε and 8ε < 1. Let

  F(t) = Π_{j<I} cos²(πβ^jt) = |2^{−I} Σ_{a∈{0,1}^I} exp(2πi t Σ_j a_jβ^j)|².

On the intervals F ≥ d^I with d = cos²(4πε) > 0.93. Because the frequencies are distinct, the mean of F over [−T−1,T+1] tends to 2^{−I} as T → ∞ (I fixed), so ∫_{−T−1}^{T+1}F ≤ 5T2^{−I} for T ≥ T(I). The class therefore has at most (5T/(2ε))·(β/(2d))^I + 1 members. There are at most 2^{3m+ξI} classes, so 3T/4 ≤ 2^{3m}(125·T·(2^{0.1}·1.501/1.86)^I + 2^{ξI}). The base is below 0.87. Take I large, then T large. Contradiction.

**Step B: β is a Pisot number.** Fix m as in "the word fixes the phase". Consider the starts 0,1,…,S−1 with S > 2^{3m+1}. The expected number of good ones is at least 7S/8, so with positive probability more than S/2 > 2^{3m} are good, and two of these have the same w_0. There are finitely many choices, so there are fixed x < x′ and a fixed word v such that the event Ω*: "x and x′ are good, w_0(x) = w_0(x′), and W_0 is v on (x, x′+3m]" has positive probability. On Ω*, w_j(x) = w_j(x′) = Ψ^j(w_0) is a fixed word for every j, hence φ_j(x) is a fixed bit, and by (T2) and induction the word v_j of W_j on (Y_j(x), Y_j(x′)] is a fixed word: v_{j+1} is the expansion of v_j with first phase φ_j(x). So D_j = |v_j| = Y_j(x′) − Y_j(x) is a *deterministic* integer on Ω*, and D_j ≥ 1, since Y_j is strictly increasing.

Choose cylinder functions g_i of widths c_i with ν(|g_i − H| ≥ 1/i) ≤ 1/i. For all j with j ≥ 1 and 2c_1 ≤ mβ^j apply Lemma 5.2 with the largest i ≤ j such that 2c_i ≤ mβ^j; then i → ∞ with j. Let a_j be the resulting function of the word. On Ω* it has the same value at x and x′, so by (5.3)

  D_{j+1} − βD_j = h_j(x′) − h_j(x) = (a_j(x) − h_j(x)) − (a_j(x′) − h_j(x′)),

and by Lemma 5.2 the right side exceeds 2/i in modulus with probability at most 48/i on Ω*. The left side is deterministic, and Pr(Ω*) > 0, so D_{j+1} − βD_j → 0.

Let p(z) = Σ_k p_kz^k be the minimal polynomial of β, monic with integer coefficients (Step A). Since D_{j+k} = β^kD_j + o(1), Σ_k p_kD_{j+k} = p(β)D_j + o(1) = o(1), and it is an integer, so it vanishes for j ≥ j₀. Thus D_j = Σ_i C_iβ_i^j for j ≥ j₀, over the distinct conjugates β_1 = β, β_2,…. By a Vandermonde system with rational data, C_i is the image of C_1 ∈ ℚ(β) under β ↦ β_i. As D_j ≥ 1, they are not all zero; being conjugate, none is zero. Now Σ_{i≥2}C_i(β_i − β)β_i^j = D_{j+1} − βD_j → 0. By inverting the Vandermonde matrix on consecutive values, each C_i(β_i−β)β_i^j → 0, so |β_i| < 1 for i ≥ 2, and β is a Pisot number.

**Step C.** This contradicts Lemma 3.2. ∎

**Proposition 5.4 (given [DP], [HM]).** For 1.499 ≤ β ≤ 1.501 there is no β-tower. For β = 3/2 this needs no import.

### 5.7 Failure of Theorem B(ii) gives a tower

In this section "whp" means with probability tending to 1 as k → ∞. Suppose X_k, L_k → ∞ and (1/H_{X_k})Σ_{N≤X_k} u_N(L_k)/N ≤ C₀. For each N ≤ X_k choose b_k(N) with cost c_k(N) := U_N(b_k(N),L_k) ≤ u_N(L_k)+1. Let N be log-distributed on [1,X_k], given N let n be uniform on [1,N], and let l be uniform on [1,L_k], independent. C₁ = C₀+1, so 𝔼 c_k(N) ≤ C₁.

#### 5.7.1 The fitted slope is a slowly varying function of the cut

*Law of n.* Pr(n = t) = (1/H_{X_k})Σ_{N=t}^{X_k}N^{−2}, and this sum lies between 1/t − 1/X_k and 1/t + 1/t². So the law of n is at total variation distance O(1/H_{X_k}) from the log law on [1,X_k]. So whp statements for n and for a log-distributed cut are interchangeable. Also n, N → ∞ in probability.

*Range.* If b ∉ [0,3], then |P(i+l)−P(i)−bl| ≥ l and U_N(b,L) ≥ (1/L)Σ_{l≤L} log(2+l) → ∞. So b_k(N) ∈ [0,3] whp.

*Consistency.* Let Q_k → ∞ slowly, with exp(8Q_k³) ≤ √L_k, and 𝒢_k = {N ≤ X_k : b_k(N) ∈ [0,3], c_k(N) ≤ Q_k}. By Markov N ∈ 𝒢_k whp. **If N ≤ N′ ≤ Q_k²N are both in 𝒢_k, then |b_k(N) − b_k(N′)| ≤ 4/√L_k.** Indeed let s = exp(8Q_k³) − 2. For (i,l) uniform on [1,N]×[1,L_k], |P(i+l)−P(i)−b_k(N)l| > s has probability at most Q_k/log(2+s) ≤ 1/8, and the same with b_k(N′) at most (N′/N)Q_k/log(2+s) ≤ 1/8. Since l ≥ L_k/2 has probability at least 1/2, some (i,l) with l ≥ L_k/2 satisfies neither, and |b_k(N)−b_k(N′)|·L_k/2 ≤ 2s.

*Slope at a cut.* For t ≤ X_k let N*(t) be the least element of 𝒢_k that is ≥ t, and b̂_k(t) = b_k(N*(t)); if there is none, or t > X_k, put b̂_k(t) = 3/2. Whp N ∈ 𝒢_k and N ≤ Q_kn (as Pr(n < N/Q_k) ≤ 1/Q_k). Then n ≤ N*(n) ≤ N ≤ Q_kn, so

  (5.7) N*(n) ≤ Q_kn whp, and b̂_k(n) − b_k(N) → 0 in probability.

*Change of law to an iterate.* Fix j, d ≥ 0 and y = P^j(n)+d. The map n ↦ y is injective and y ≤ (2^j+d)n. For n log-distributed on [1,X_k] and any set E,

  (5.8) Pr(y ∈ E) ≤ (2^j+d)·Pr(n ∈ E) + Pr((2^j+d)n > X_k), and the last term tends to 0.

*Same slope at an iterate.* By (5.7) and (5.8), N*(y) ≤ Q_ky whp. As n ≤ y, N*(n) ≤ N*(y) ≤ Q_k(2^j+d)n ≤ Q_k²N*(n) for large k. Both are in 𝒢_k, so

  (5.9) b̂_k(P^j(n)+d) − b̂_k(n) → 0 in probability, for fixed j, d.

#### 5.7.2 Growth

**(5.10) P(n)/n − b̂_k(n) → 0 in probability** (n log-distributed). The variable N is itself log-distributed, and b̂_k(N) = b_k(N) when N ∈ 𝒢_k. So it is enough to show: for each fixed Q, P(N)/N − b_k(N) → 0 as k → ∞ and N → ∞, uniformly over N ∈ 𝒢_k with c_k(N) ≤ Q (such N have probability at least 1 − C₁/Q − o(1)). Let E(t) = P(t) − b_k(N)t, i uniform on [1,N], l uniform on [1,L_k], h ≥ 1 a fixed integer. Then |E(i+l) − E(i)| > s has probability at most κ(s) = Q/log(2+s). Replacing (i,l) by (i+h,l−h) changes the law by at most h/N + h/L_k in total variation, so |E(i+h) − E(i)| > 2s has probability at most 2κ(s) + h/N + h/L_k. Always |E(i+h) − E(i)| ≤ 2h. Finally Σ_{i=1}^{N}(E(i+h) − E(i)) = Σ_{q=1}^{h}(E(N+q) − E(q)) differs from hE(N) by at most 4h². Hence

  |E(N)|/N ≤ 2s/h + 4κ(s) + 2h/N + 2h/L_k + 4h/N.

Choose s, then h, then k and N large. This proves (5.10). By (5.8), (5.10) holds with n replaced by P^j(n), and with (5.9) P^{j+1}(n)/P^j(n) − b̂_k(n) → 0. Hence

  (5.11) P^j(n)/n − b̂_k(n)^j → 0 in probability, for each j.

By [Ch] and (5.10), b̂_k(n) ∈ (1.499,1.501) whp.

#### 5.7.3 The limit

Put k_r = 1 for r ≤ 0 and P(t) = t for t < 0. From (N,n,l) form W_j(r) = k_{P^j(n)+r}, Y_j(x) = P^j(n+x) − P^j(n), π_j = P^j(n) mod 2 for all j ≥ 0, the slope b̂_k(n), and

  Z = E(n) − E(n+l), E(t) = P(t) − b_k(N)t.

Here |Y_j(x)| ≤ 2^j|x| and 𝔼 log(2+|Z|) ≤ C₁, so the joint laws are tight. Pass to a subsequence along which (b̂_k(n), (W_j,Y_j,π_j)_j, Z) converges in law; keep the same letters for the limit and write β for the limit slope. By (5.7), β is also the limit of b_k(N). By 5.7.2, β ∈ [1.499,1.501] a.s.

*(T1), (T2)* involve finitely many coordinates at a time and hold in the prelimit as soon as all cuts involved are positive: run a = P^j(n)+r of K has length k_a, occupies (P(a−1),P(a)] and has letter 1 iff a is odd. They hold in the limit a.s.

*(T3) jointly with β:* the law of (β, tower) is invariant under (β, ·) ↦ (β, S·). In the prelimit S is the change n → n+1, which costs O(1/H_{X_k}) in total variation, and b̂_k(n+1) − b̂_k(n) → 0 by (5.9). S is continuous.

*(T4) jointly with β:* for continuous f ≥ 0 on [0,3] and a cylinder set C,

  (5.12) 𝔼 f(β) Σ_{0≤r<Y_j(1)} 1_C(σ^rW_j) ≤ 2𝔼[β^j f(β) 1_C(W_0)].

In the prelimit, up to o(1), the left side is Σ_n (1/(nH_{X_k})) Σ_y f(b̂_k(n)) 1_C(k_{y+·}), the inner sum over y ∈ [P^j(n), P^j(n+1)), at most 2^j values. By (5.11), whp P^j(n)+2^j ≤ 2b̂_k(n)^j n, and then 1/n ≤ 2b̂_k(n)^j/y. By (5.9), applied to the finitely many offsets d < 2^j, b̂_k(n) may be replaced by b̂_k(y) with total error o(1), as Σ_{y≤X_k} 1/(yH_{X_k}) = 1. The exceptional n have probability o(1), and so do the n with some y > X_k, as these have 2^j(n+1) > X_k. Each n has at most 2^j values y, so together they contribute o(1) to the left side, before any change of weight. **The intervals [P^j(n),P^j(n+1)) are disjoint for different n**, so the sum is at most 2Σ_{y≤X_k} (1/(yH_{X_k})) b̂_k(y)^j f(b̂_k(y)) 1_C(k_{y+·}) + o(1), which tends to the right side of (5.12). The left side converges because Y_j(1) ≤ 2^j and all functions are continuous.

*Conditioning.* Let ν_b be the conditional law of W_0 given β = b. For almost every b (for the law of β), the conditional law of the tower given β = b satisfies (T1), (T2) a.s.; it satisfies (T3), since both the joint law and the coordinate β are invariant; and it satisfies (T4) with ν = ν_b for all j and all cylinder sets C, by (5.12) (countably many conditions). Both sides are finite measures in the set, so the inequality passes from cylinder sets to Borel sets and to all Borel F ≥ 0. By (T3), as Y_0(1) = 1, ν_b is shift-invariant.

*(T5).* In the prelimit replace (n,l) by (n+1,l−1), with N kept. This costs at most 1/N + 1/L_k in total variation given N. It changes E(n) − E(n+l) into E(n+1) − E(n+l) = Z + k_{n+1} − b_k(N), and W_0 into σW_0. So in the limit (β, σW_0, Z + W_0(1) − β) has the law of (β, W_0, Z). Hence for a.e. b, given β = b: the law of (W_0,Z) is invariant under (W,z) ↦ (σW, z + W(1) − b), and 𝔼[log(2+|Z|) | β = b] < ∞. Fix such b and let κ_W be the conditional law of Z given W_0 = W. As σ is invertible, uniqueness of disintegration gives, for ν_b-a.e. W, that κ_{σW} is the translate of κ_W by W(1) − b. Let H(W) be the lower median of κ_W, H(W) = inf{s : κ_W((−∞,s]) ≥ 1/2}. Then H(σW) = H(W) + W(1) − b a.e. If |H(W)| > s, then κ_W(|z| ≥ s) ≥ 1/2, so ν_b(|H| > s) ≤ 2Pr(|Z| ≥ s | β = b), and ∫log(2+|H|)dν_b ≤ 2𝔼[log(2+|Z|) | β = b] < ∞. This is (T5).

So for a.e. b the conditional law given β = b is a b-tower with b ∈ [1.499,1.501]. This contradicts Proposition 5.4 and proves Theorem B. ∎

*Imports.* [Ch] enters only at the end of 5.7.2, the Pisot list only in Step C. If b is held at 3/2, or if the fitted slopes tend to 3/2, only Section 5.5 occurs and neither is used. No ergodic theorem is used.

## 6. Words of length at most 3

### 6.1 Exact reduction to P and R

**Lemma 6.1 (exact table).** Let r = R(n) and let E_w(n) = [k₁…k_n ends in w]. For all n ≥ 1:

| w | exact value of C_w(n) | A | B | C | range of C_w − (AP+BR+Cn) |
|---|---|---|---|---|---|
| 11 | 2n − P − ⌈r/2⌉ | −1 | −1/2 | 2 | [−1/2, 0] |
| 22 | P − n − ⌊r/2⌋ | 1 | −1/2 | −1 | [0, 1/2] |
| 12 | ⌊r/2⌋ | 0 | 1/2 | 0 | [−1/2, 0] |
| 21 | ⌈r/2⌉ − 1 | 0 | 1/2 | 0 | [−1, −1/2] |
| 112 | C_11 − E_11 | −1 | −1/2 | 2 | [−3/2, 0] |
| 211 | C_11 | −1 | −1/2 | 2 | [−1/2, 0] |
| 122 | C_22 | 1 | −1/2 | −1 | [0, 1/2] |
| 221 | C_22 − E_22 | 1 | −1/2 | −1 | [−1, 1/2] |
| 121 | 2⌊r/2⌋ − P + n − E_12 | −1 | 1 | 1 | [−1, 0] |
| 212 | 2⌈r/2⌉ + P − 2n − 1 − E_21 | 1 | 1 | −2 | [−1, 0] |

At n = 0 all quantities are 0, which lies in the printed range except for 21.

*Proof.* The prefix k₁…k_n has 2n−P ones and P−n twos, and meets ⌈r/2⌉ runs of 1s and ⌊r/2⌋ runs of 2s, the last run possibly cut short.
- A (cut) run of length ℓ ∈ {1,2} contains ℓ−1 copies of its doubled letter. Summing gives C_11 and C_22.
- The passage from run j to run j+1, 1 ≤ j < r, is a copy of 12 for odd j and of 21 for even j. This gives C_12 and C_21.
- Every 11 is followed by a 2, inside the prefix unless the 11 ends it; this gives 112, and similarly 221. Every 11 is preceded by a 2, since K begins with 12, and every 22 by a 1; this gives 211 and 122.
- A copy of 121 is a run of 2s of length one followed by a 1 inside the prefix. (It is always preceded by a 1.) Of the ⌊r/2⌋ runs of 2s, ⌊r/2⌋ − C_22 are seen in the prefix with length one. All of these count, except the last run if the prefix ends in 12.
- A copy of 212 is a run of 1s of length one, not the first run, followed by a 2 inside the prefix. Of the ⌈r/2⌉ − C_11 runs of 1s seen with length one, remove the first run and, if the prefix ends in 21, the last run.
- Ranges: 2⌊r/2⌋ − r is 0 or −1, and E_12 = 1 forces r even. 2⌈r/2⌉ − r is 1 or 0, and E_21 = 1 forces r odd. The other rows are immediate.
- All ten words occur in the prefix 1221121221, and 111, 222 do not occur in K. ∎

**Lemma 6.2 (inversion; the self-reading step).** P(R(n)) = n + θ(n) with θ(n) ∈ {0,1}, for all n ≥ 0. For every real β ≠ 0, with u(n) = P(n) − βn,

  R(n) = (n + θ(n) − u(R(n)))/β.

*Proof.* For n ≥ 1, with r = R(n), P(r−1) < n ≤ P(r) and P(r) − P(r−1) ≤ 2; at n = 0 both sides are 0. Then n + θ(n) = P(R(n)) = βR(n) + u(R(n)). ∎

The same function u appears on both sides, because the sequence of run lengths of K is K. Let c be real and v = u − c. For f = AP + BR, a = Aβ + B/β and b = c(A − B/β), Lemma 6.2 gives

  (6.1) f(n) − an − b = Av(n) − (B/β)v(R(n)) + Bθ(n)/β.

By [Ch], and by Lemma 6.2 with β = 3/2, there is an absolute C₀ such that for all n

  (6.2) |P(n) − 3n/2| ≤ 0.0009n + C₀ and |R(n) − 2n/3| ≤ 0.0006n + C₀.

**Lemma 6.3 (given [Ch]).** There is C₁ with |P(i+l) − P(i) − 3l/2| ≤ 0.001·l + C₁ for all i, l ≥ 0.

*Proof.* Let 𝒳 be the set of limits of shifts of K, as bi-infinite words. Let M_n be the largest number of 2s in a factor of K of length n. M_n is subadditive, so M_n/n → κ := inf_n M_n/n. A limit of empirical measures along factors with M_n twos has an ergodic component that gives the letter 2 mass κ. So some x ∈ 𝒳 has frequency κ of 2s to the right. In K the cuts P²²(i) have gaps at most 2²², and from each of them on K is 22-feasible (the run lengths are read from the cut P²¹(i), and so on). This passes to limits, so every point of 𝒳 is 22-feasible from some cut in [0, 2²²] on. Chvátal's bound gives κ < 0.50084. The same holds for 1s. So for n ≥ n₁ every factor of length n has between 0.4991n and 0.5009n twos, and shorter factors are paid for by C₁. ∎

### 6.2 Local excursions: proof of Theorem C1

Let L₁, δ₁, N₁ be the constants of Theorem A for the threshold 4M + 8. Choose k ≥ 1 with 1.4^k ≥ L₁. We take δ = 2^{−k}δ₁, N₀ = 2N₁ and L ≥ 2L₁, to be enlarged once more below. Call x *bad* if max_{1≤l≤L} |C_w(x+l) − C_w(x) − al| > M.

*Letters.* C_1(n) = 2n − P(n) and C_2(n) = P(n) − n. Use Theorem A with slope 2 − a, respectively 1 + a.

*Far slopes.* Let |w| ≥ 2. By Lemma 6.1, C_w = AP + BR + Cn + e with e bounded. Put g(β) = Aβ + B/β + C and a₀ = g(3/2). By Lemma 6.3 and P(R(n)) = n + θ(n) we have |R(i+l) − R(i) − 2l/3| ≤ 0.001·l + O(1). Hence |C_w(i+l) − C_w(i) − a₀l| ≤ 0.002·l + C₂ for all i, l. If |a − a₀| ≥ 0.04, the error at l = L is at least 0.038L − C₂. Enlarge L so that this exceeds M; then every start is bad. Now let |a − a₀| < 0.04.

*The eight words with A ≠ 0.* Here |A| = 1 and B ∈ {−1/2, 1}, so |g′| = |A − B/β²| ≥ 1 − 1/1.96 > 0.48 on [1.4, 1.6]. So a = g(β) for some β ∈ [1.4, 1.6]. For a cut x and l ≥ 0 put E(x,l) = P(x+l) − P(x) − βl and l′ = R(x+l) − R(x). R increases by 0 or 1 at each step, so 0 ≤ l′ ≤ l. Write Δ for the increment of a function over [x, x+l]. From P(R(x+l)) − P(R(x)) = l + Δθ we get l′ = (l + Δθ − E(R(x),l′))/β, and therefore

  C_w(x+l) − C_w(x) − al = A·E(x,l) − (B/β)·E(R(x),l′) + r, r = (B/β)Δθ + Δe.

The function e takes values in an interval of length 3/2 if B = −1/2 and of length 1 if B = 1, also at n = 0. So |r| ≤ max(0.5/1.4 + 1.5, 1/1.4 + 1) < 2. If x is not bad, then

  |E(x,l)| ≤ M + 2 + |E(R(x),l′)|/1.4 for all 0 ≤ l ≤ L₁.

Suppose none of x, R(x), …, R^{k−1}(x) is bad. Apply this k times; the lengths never increase. As |E(y,m)| ≤ 0.6m for all y, m, we get |E(x,l)| ≤ 3.5(M+2) + 0.6·1.4^{−k}L₁ ≤ 3.5M + 7.6 < 4M + 8 for all l ≤ L₁. So each of the at least δ₁N starts x < N that Theorem A supplies for the slope β has a bad R^i(x) with i < k. Now R^i(x) ≤ x < N, and R^i is at most 2^i-to-one, because at most two cuts have the same value of R. So the number of bad starts below N is at least δ₁N/(2^k − 1) ≥ δN.

*The words 12 and 21.* C_12 = ⌊R/2⌋, and C_21 = ⌈R/2⌉ − 1 for n ≥ 1, C_21(0) = 0. Here a₀ = 1/3, so a > 1/4. Since R(P(i)) = i,

  C_w(P(i+l)) − C_w(P(i)) − a(P(i+l) − P(i)) = −a(P(i+l) − P(i) − l/(2a)) + r, |r| ≤ 1

(|r| ≤ 1/2 except for the word 21 at i = 0). Apply Theorem A with slope 1/(2a) to the ⌈N/2⌉ ≥ N₁ starts 0 ≤ i < N/2. For at least δ₁N/2 of them some l ≤ L₁ makes the right side larger than (4M+8)/4 − 1 > M in absolute value. Then P(i) is bad, because P(i+l) − P(i) ≤ 2L₁ ≤ L. The cuts P(i) ≤ 2i < N are distinct. ∎

### 6.3 Comparison with P: proof of Theorems C2 and C3

**Lemma 6.4 (change of law n → R(n), given [Ch]).** Let 1 ≤ p < ∞ and I = [1.48, 1.52], and let v(j) = P(j) − βj − c with β ∈ I and c real. For N ≥ N₀(p), uniformly in β and c,

  (6.3) ‖v∘R‖_{N,p}^p ≤ 1.35·‖v‖_{N,p}^p + C/H_N.

Moreover ‖v∘R‖_{N,p}^p ≤ 2‖v‖_{N,p}^p for every N ≥ 1 and every function v.

*Proof.* The sites with R(n) = j are P(j−1) < n ≤ P(j). There are at most k_j ≤ 2 of them in [1,N], all at least P(j−1)+1 ≥ j, and j = R(n) ≤ n ≤ N. So the weight W_j = Σ_{n≤N, R(n)=j} 1/n satisfies W_j ≤ 2/j, which is the last claim. By (6.2), P(j−1)+1 ≥ 1.4991j − C, so there is an absolute j₀ with W_j ≤ 2/(1.498j) ≤ 1.336/j for j ≥ j₀. Therefore

  H_N‖v∘R‖^p ≤ 1.336·Σ_{j≤N}|v(j)|^p/j + 2Σ_{j<j₀}|v(j)|^p/j.

We compare the last sum with the first. Consecutive values of v differ by k_j − β, of absolute value below 1. So for j < j₀ ≤ i ≤ j₁, |v(j)|^p ≤ 2^p(|v(i)|^p + j₁^p). Averaging over j₀ ≤ i ≤ j₁ with weights 1/i,

  2Σ_{j<j₀}|v(j)|^p/j ≤ 2^{p+1}H_{j₀}·( Σ_{i≤N}|v(i)|^p/i / log(j₁/j₀) + j₁^p )  (N ≥ j₁).

Fix j₁, depending on p only, with 2^{p+1}H_{j₀}/log(j₁/j₀) ≤ 0.014. ∎

For p = ∞ the bound is ‖v∘R‖_{N,∞} ≤ ‖v‖_{N,∞}, because 0 ≤ R(n) ≤ n.

**Lemma 6.5 (wrong slopes are very bad).** Let 1 ≤ p ≤ ∞. Suppose |f(n) − a₀n| ≤ ε′n + C for all n, and |a − a₀| ≥ Δ. Then inf_b‖f − an − b‖_{N,p} ≥ (Δ/2 − ε′ − o(1))·‖n‖_{N,p} − C, where o(1) → 0 as N → ∞ for fixed p and Δ, uniformly in a.

*Proof.* For p = ∞, ‖n‖_{N,∞} = N, and twice the left side is at least |f(N) − aN − f(0)| ≥ (Δ − ε′)N − C. Let p < ∞. The left side is at least |a − a₀|·inf_b‖n − b‖ − ε′‖n‖ − C, so it is enough that inf_b‖n − b‖ ≥ (1/2 − o(1))‖n‖. First, ‖n‖^p = H_N^{−1}Σ_{n≤N}n^{p−1} ≥ c_pN^p/H_N, so ‖n‖ ≥ c_p′N/H_N. Let S = {n ≤ N/H_N²}. The log-law mass of S tends to 1, since log(N/H_N²) ~ log N, and ‖n·1_S‖ ≤ N/H_N² = o(‖n‖). So ‖n − b‖ ≥ ‖(n − b)1_S‖ ≥ (1 − o(1))|b| − o(‖n‖). Also ‖n − b‖ ≥ ‖n‖ − |b|. The larger of the two bounds is at least (1/2 − o(1))‖n‖. ∎

**Proof of (1.1) and (1.2).** The two norms are treated together. C denotes constants depending only on p, and N is large. Let q = q′ = 1 for p = ∞ and q = 1.35, q′ = 2 for p < ∞. By Lemma 6.4, for v = P − βn − c with β ∈ I,

  (6.4) ‖v∘R‖_{N,p} ≤ q‖v‖_{N,p} + C and ‖v∘R‖_{N,p} ≤ q′‖v‖_{N,p}.

By (6.2), D_{N,p}(P) ≤ 0.0009‖n‖_{N,p} + C. If ‖P − βn − c‖_{N,p} ≤ D_{N,p}(P) + 1, then β ∈ I for large N: otherwise Lemma 6.5 with Δ = 0.02 gives ‖P − βn − c‖_{N,p} ≥ 0.009‖n‖_{N,p} − C, which is larger.

*Eight words.* By Lemma 6.1 we may replace C_w by f = AP + BR, at the cost of a bounded error and a change of slope. Put g₀(β) = Aβ + B/β and a₀ = g₀(3/2). On I the derivative A − B/β² has constant sign and modulus at least 1 − 1/1.48² > 0.54, so g₀(I) contains [a₀ − 0.0108, a₀ + 0.0108]. Also |B/β| ≤ 1/1.48 < 1 = |A|, so A − B/β ≠ 0.

Lower bound. Let a, b be real and m = ‖f − an − b‖_{N,p}. By (6.2), |f(n) − a₀n| ≤ 0.0015n + C. If |a − a₀| > 0.01, Lemma 6.5 gives m ≥ 0.003‖n‖_{N,p} − C ≥ D_{N,p}(P) − C. Otherwise a = g₀(β) with β ∈ I. Take c = b/(A − B/β) and v = P − βn − c. By (6.1) and (6.4),

  ‖v‖_{N,p} ≤ m + 1 + ‖v∘R‖_{N,p}/1.48 ≤ m + C + (q/1.48)‖v‖_{N,p}.

Since 1 − 1/1.48 > 0.32 and 1 − 1.35/1.48 > 1/12, m ≥ κ‖v‖_{N,p} − C ≥ κD_{N,p}(P) − C.

Upper bound. Choose β, c with v = P − βn − c and ‖v‖_{N,p} ≤ D_{N,p}(P) + 1; then β ∈ I. By (6.1) with a = g₀(β) and b = c(A − B/β), D_{N,p}(f) ≤ (1 + q′/1.48)‖v‖_{N,p} + 1, and 1 + q′/1.48 ≤ κ′.

*The words 12 and 21.* Here C_w = R/2 + O(1), and N/2 ≤ L = R(N) ≤ N, so H_L ≤ H_N ≤ 2H_L.

Upper bound. Choose β, c with v = P − βn − c and ‖v‖_{L,p} ≤ D_{L,p}(P) + 1; then β ∈ I. For n ≤ N we have R(n) ≤ L, and for p < ∞ the sites n ≤ N with R(n) = j have total weight Σ1/n ≤ 2/j. So ‖v∘R‖_{N,p} ≤ q′‖v‖_{L,p}. By Lemma 6.2, R(n) − n/β + c/β = (θ(n) − v(R(n)))/β, so D_{N,p}(R) ≤ (q′‖v‖_{L,p} + 1)/1.48. Halve: q′/2.96 ≤ λ′.

Lower bound. Let a, b be real and m = ‖R − an − b‖_{N,p}. If |a − 2/3| > 0.01, Lemma 6.5 with ε′ = 0.0006 gives m ≥ 0.004‖n‖_{N,p} − C. As ‖n‖_{N,p} ≥ ‖n‖_{L,p} (for p < ∞ the log law on [1,L] is the one on [1,N] conditioned on n ≤ L), m/2 ≥ 0.002‖n‖_{L,p} − C ≥ D_{L,p}(P) − C. Otherwise 0.656 < a < 0.677. Put g(j) = j − aP(j) − b. For j ≤ L−1 the sites P(j) < N are distinct and R(P(j)) = j, so g(j) is the value of R − an − b at the site P(j). Also |g(L) − g(L−1)| = |1 − ak_L| < 1.
- For p = ∞ this gives ‖g‖_{L,∞} ≤ m + 1.
- For p < ∞, P(j) ≤ 2j gives Σ_{1≤j<L}|g(j)|^p/j ≤ 2H_N·m^p, and |g(L)|^p/L ≤ 2^p|g(L−1)|^p/(L−1) + 2^p/L. Hence ‖g‖^p_{L,p} ≤ (1 + 2^p)·2(H_N/H_L)·m^p + 2^p ≤ 4(1 + 2^p)·m^p + 2^p, so ‖g‖_{L,p} ≤ 12m + 2.

Divide by a > 0.656: D_{L,p}(P) ≤ ‖g‖_{L,p}/0.656. So m/2 ≥ 0.328·D_{L,∞}(P) − C, respectively m/2 ≥ (0.328/12)·D_{L,p}(P) − C, and 0.328/12 > 1/48. ∎

**Rest of Theorem C2.** If |C_w(n) − an − b| ≤ C for all n, then all increments have error at most 2C at slope a, against Theorem C1 with M = 2C. For the rate, [FE, Theorem 2] says that for all large N the maximum minus the minimum of P(x) − bx over 0 ≤ x ≤ N exceeds log₂log₂t_N/24600 for all b, where t_N = ⌊(log₂N)^0.58488⌋. The fitted maximum error is half of this width, so D_{N,∞}(P) > log₂log₂t_N/49200. As N/2 ≤ R(N) ≤ N, log₂log₂t_{R(N)} = log₂log₂t_N − o(1). Use (1.1), (1.2) and 49200/0.32 = 153750 < 160000; the constants C are absorbed since log₂log₂t_N → ∞. ∎

**Rest of Theorem C3.** D_{N,p}(P)^p is the infimum in Corollary B(b) with |·|^p in place of the logarithm, so D_{N,p}(P) → ∞ by Corollary B(c). Since R(N) → ∞, (1.1) and (1.2) give D_{N,p}(C_w) → ∞ for all ten words. ∎

## 7. Proof of Theorem 1

If |P(n) − βn| ≤ C for all n, no start is counted in Theorem A for M = 2C and b = β. ∎

## 8. Scope

**Where K and {1,2} enter.** For the self-reading word over {1,3} the argument of Section 4.4 ends, correctly, with a Pisot slope 2.2055…, and Lemma 3.2 is the step that fails. If runs 22 are written 21, the two expansions no longer have letter sums adding to 3ℓ, and Lemma 3.1 fails. Without self-reading, unbounded error for P does not give it for C_w: repeat the blocks 221 and 2211, constant on bands 4^k ≤ i < 4^{k+1} of block indices i and alternating with k. Then C_121 ≡ 0, while P has slopes 5/3 and 3/2 on alternate bands. What fails is Lemma 6.2.

**What is not proved.**
- *Density.* Nothing here concerns the existence or value of the density of 2s or of any word. A biased K with growing errors is not excluded.
- *Recurrence.* None is proved or assumed. The images P^j(i) leave short windows, so the count of Theorem A for starts in short windows [N, N+H) is not obtained.
- *Rates.* Theorems A, B, C1 and C3 rest on compactness and give no rate and no explicit L or δ. The rate in C2 is imported, not effective.
- *Typical behaviour.* The length l in Theorem A depends on i and b. The averages may come from a small share of large increments. That inf_b U_N(b,L) is large for every large N is not proved.

## References

- [Ad1] B. Adamczewski, *Balances for fixed points of primitive substitutions*, Theoret. Comput. Sci. 307 (2003), 47–75.
- [Ad2] B. Adamczewski, *Symbolic discrepancy and self-similar dynamics*, Ann. Inst. Fourier 54 (2004), 2201–2234 (cited without a full reading).
- [Ch] V. Chvátal, *Notes on the Kolakoski sequence*, DIMACS Technical Report 93-84 (1993). https://archive.dimacs.rutgers.edu/TechnicalReports/abstracts/1993/93-84.html
- [CH] J. Cassaigne, R. Henry, *The complexity of smooth words over binary alphabets*, preprint, arXiv:2603.10733.
- [DP] J. Dufresnoy, C. Pisot, *Étude de certaines fonctions méromorphes bornées sur le cercle unité. Application à un ensemble fermé d'entiers algébriques*, Ann. Sci. École Norm. Sup. (3) 72 (1955), 69–92.
- [FE] J. Paglino, *How closely can a prefix of the Kolakoski sequence follow a biased trend?*, `../fit-error-rate`.
- [HM] K. G. Hare, M. J. Mossinghoff, *Negative Pisot and Salem numbers as roots of Newman polynomials*, Rocky Mountain J. Math. 44 (2014), 113–138. https://doi.org/10.1216/RMJ-2014-44-1-113
- [LL] Chunqing Liu, Chuyu Liu, *Local discrepancy and divergent interval moments in the classical Kolakoski sequence*, preprint 2612.05053v1 on hexagonmath.org, 20 December 2026. https://hexagonmath.org/pdf/2612.05053
- [MS] J. Paglino, *The mean square of the Kolakoski discrepancy is unbounded*, `../mean-square`.
- [RT] J. Paglino, *The 1s–2s discrepancy of the Kolakoski sequence is unbounded*, `../range-theorem`.
- [Sc] K. Schmidt, *Cocycles on ergodic transformation groups*, 1977. Known to us only from quotations.
