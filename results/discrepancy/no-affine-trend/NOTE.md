# No affine trend for the Kolakoski sequence: local excursions about every line

**Author:** Johnny Paglino

*Version 3 (22 December 2026). Added in this version: an explicit bound for all slopes (Theorem A*, Section 8, Appendix A), one logarithm for the run count and the word counts (Theorem C4, Section 9), the double pairs 1122 and 2211 (Theorems D1, D2, Section 10), and Appendix B. Everything proved in version 2 is kept.*

*Version 3.1 (23 December 2026) adds Theorem E, on all smooth sequences at slope 3/2 (Section 12). Nothing else is changed, apart from the pointers to it.*

*Version 4 (24 December 2026) adds Theorems D4 and D5 on the words 1122 and 2211 one at a time (Section 10A), with pointers to them. No earlier statement is changed.*

**Abstract.** Let K = 1,2,2,1,1,2,… be the Kolakoski sequence and P(n) the sum of its first n terms. We show that K leaves every line locally: for each M there are a length L and a proportion δ > 0 such that, for every N and every real b, at least δN starts i < N have |P(i+l) − P(i) − bl| > M for some l ≤ L. The slope b may depend on N. In version 3 the constants are explicit: L = 1/δ = 2^2^2^2^(24600(M+2)) for integer M, and 2^2^(24600M) at the slope 3/2. Second, if i is drawn from {1,…,N} with probability proportional to 1/i and l uniformly from {1,…,L}, the mean of log(2 + |P(i+l) − P(i) − bl|) tends to infinity as min(N,L) → ∞, even with b refitted for every N and L. For b = 3/2 the first statement is due to C. Liu and C. Liu (preprint, 20 December 2026), who give explicit constants of tower type; they also prove the second at b = 3/2 for uniform starts, as an upper limit in N followed by the limit in L. Third, the counts of every word of length at most 3 have the same local excursions, and their best affine fits have errors that diverge in the maximum norm and in every mean of a power. In version 3 one logarithm already diverges, for these counts and for the number of runs, with the slope refitted for every N. Fourth, for the counts of 1122 and 2211, the sum of the two has the same divergence; a bounded cost for one of them alone would make the parity of the index readable from the letters in a limit law of K. Version 4 adds two conditional results for one word alone: in such a limit law the letters read backwards have a law that is not equivalent to the law read forwards; and the cost diverges for each word alone if K is recurrent and some smooth word does not occur in K. The theorem of version 1, that P(n) − βn is unbounded for every real β, follows. For slopes other than 3/2 the proofs use Chvátal's computer-assisted density bound and the classical list of small Pisot numbers; Section 0 says which statements use them. Version 3.1 adds a theorem on all smooth sequences, not only K: in a long stretch of derivative rows the exceptions to one bound for |#2 − #1| are either not rare or very large (Theorem E). Nothing is proved about the density of K.

**Status.** Proved, given the imports listed in Section 0. Sections 3–7, the parts of Sections 0–2 not marked as added, and the old part of Section 11 are the text of version 2, which an independent referee checked step by step; in version 3 only the proof of Lemma 6.3 is replaced and cross-references are added. The parts added in version 3 were proved in separate source texts, each checked by an independent referee. The merged text of version 3, including Remark 9.5 and Appendix B, was then checked step by step by a further independent referee, who found no gap; the referee's repairs (one constant in Section 9.6, one cut-off in Section 10.6, wording and credits) are built in. The scripts illustrate; only the exact inequalities of Lemma 3.2 and Appendix A enter a proof. Section 12 is new in version 3.1. Its Corollary (a) was proved first, by an AI research assistant. An AI referee checked that proof and found and proved the stronger form, Theorem E. A second AI referee checked both, proved Theorem E again with its constants, and found no gap. Neither referee was blind. A blind AI reader then read the text of Section 12 as printed here line by line, rebuilt the proof with its constants, and found no gap. The repairs asked for by this reader concern wording only and are entered. *New in version 4:* Section 10A. Theorem D4 and Theorem D5 were each proved in an earlier write-up and rebuilt by an AI reader who was not blind and found no gap. The last part of Proposition 10.7 repairs a gap in its source. A blind AI reader then read all new parts in the present text, rebuilt Theorem D4 and Proposition 10.7 before seeing the sources, checked every step of the proof of Theorem D5, and found no gap. The repairs asked for are clarifications and are entered. The theorems, and parts (a) and (b) of the proposition, are computer-assisted, through Proposition 9.2. Proposition 9.2 and its imports were not read again in this round, and of [OM] only the statement used was opened, not its proof.

**Removed from version 1.** Part II: its straight-line case is replaced by Theorem B, and its other statements, which had proofs that were sketched in part, are no longer claimed (see `CHANGELOG.md`; the text is in version 1 in the repository history).

**Disclosure.** These results were discovered with AI research tools, directed by the author. The proofs were checked by independent AI referees, and the computations were rerun.

---

## 0. Notation, laws and imports

K = k₁k₂k₃… is the sequence over {1,2} with k₁ = 1 that equals its own sequence of run lengths: run i has length k_i and consists of 1s for odd i, of 2s for even i. P(n) = k₁ + … + k_n and P(0) = 0, so run i occupies the sites P(i−1)+1, …, P(i). The function P is strictly increasing and n ≤ P(n) ≤ 2n. A *cut* n ≥ 0 lies between k_n and k_{n+1}, and K(a,b] = k_{a+1}…k_b. The *error* of (a,b] at slope β is P(b) − P(a) − β(b−a). R(n) = min{j ≥ 0 : P(j) ≥ n} is the index of the run containing site n, and J(n) = max{j ≥ 0 : P(j) ≤ n} is the number of runs completed by site n; J(n) ∈ {R(n) − 1, R(n)} and J(P(j)) = j. H_N = Σ_{t≤N} 1/t, and h(n) = #2 − #1 among the first n terms, so 2P(n) − 3n = h(n). e(t) = exp(2πit).

**Laws.** Every average and every probability in this note is taken under one of the following laws, named at each statement.
- *Counting law on starts* (Theorems A, A*, C1): each cut 0 ≤ i < N has weight 1/N; the length l is worst case.
- *Log law on [1,N]*: Pr(n = t) = 1/(tH_N); then n is *log-distributed* ("harmonic").
- *Three-stage law* (Theorems B(ii), C4, D1, D2): N log-distributed on [1,X]; given N, i uniform on [1,N]; l independent and uniform on [1,L]; a fitted slope may depend on N.
- *Uniform length*: l uniform on [1,L], independent of the start.
- *Limit laws*: weak limits of the laws of the letters around a log-distributed cut (Sections 5.7, 9, 10); for these the law is named in each statement.
Each proof says where it changes the law (**change of law**). No statement concerns a fair-coin model, a typical cut in the sense of an ergodic theorem for K, or independent ancestor digits.

**Imports.**
- **[Ch]**, computer-assisted, a technical report. A sequence over {1,2} is 1-feasible; it is d-feasible if its sequence of run lengths is (d−1)-feasible. In every 22-feasible sequence, hence in K, the upper density of 1s and that of 2s are below 0.50084. Used to locate limiting slopes (Lemma 4.2, Sections 5.7.2, 9.2, 10.4) and for word counts and explicit bounds (Lemma 6.3, (6.2)).
- **[DP], [HM]**, not computer-assisted as far as we know: the list of Pisot numbers below the golden ratio. Used only through Lemma 3.2. We have not opened either paper; an outside review reports that the printed list [HM, eq. (2)] agrees with the form used here.
- **[FE, Theorem 2]**, only for the rate in Theorem C2. It rests on the preprint [CH], whose density window comes from machine computations.
- **[DZ, (7.1)]**, computer-assisted (a public note of this series): every smooth word of length at least 2²⁰ contains 1122, and 2211, starting at cuts of each of the four tags (i, P(i)) mod 2, so at positions of both parities. Used only for α > 0 in Theorem D2(i). Only the recurrence of the two words is needed, not the tags.

Both [Ch] and the absence of Pisot numbers in [1.499, 1.501] were also recomputed independently (Appendix B); no proof here rests on those recomputations.

**Which statements use [Ch] and the Pisot list.**

| Statement | [Ch] | Pisot list | Other |
|---|---|---|---|
| Theorems A, A′, A*, B (with fitted or other slopes), 1 | yes | yes | — |
| Theorem A and Theorem B with b = 3/2; Corollary B(a)–(d) with b = 3/2; Corollary B(e); Corollary A* | no | no | — |
| Lemmas 6.1, 6.2, 10.1; Theorem D2(iii); Corollary D3.2 | no | no | — |
| Theorem D2(i) | no | no | [DZ], only for α > 0 |
| Lemma 6.3, (6.2), Lemma 6.4, comparisons (1.1), (1.2) | yes | no | — |
| Theorems C1, C3, C4 | yes | yes | — |
| Theorem C4 with the slope held at its central value (Remark 9.5) | no | no | — |
| Theorem C2 | yes | yes | rate: [FE], [CH] |
| Theorems D1, D2(ii); Corollary D3.1 | yes | yes | — |
| Theorem D4; Proposition 10.7(a), (b) | yes | yes | [OM], by hand, only for the example in 10.7(a) |
| Theorem D5 | yes | yes | through Theorem D1; [TP, Proposition D1], by hand |
| Proposition 10.7(c) | no | no | — |
| Theorem E and its Corollary | no | no | — |

## 1. Results

**Theorem A** (counting law on starts; worst case over the length). For every M > 0 there are L ≥ 1, δ > 0 and N₀ such that for all N ≥ N₀ and all b ∈ ℝ

  #{0 ≤ i < N : max_{1≤l≤L} |P(i+l) − P(i) − bl| > M} ≥ δN.

So b may be chosen after N. A *stack* is a sequence x⁰, x¹, x², … of bi-infinite words over {1,2} such that for every j the word x^{j+1} has a run boundary at cut 0, and its run lengths, with the run that starts at cut 0 numbered 0, are x^j.

**Theorem A′** (worst case). There are no stack, real β and finite B such that every interval of every row has error at most B in absolute value at slope β.

**Theorem A*** (added in version 3; counting law on starts; worst case over the length). Let M ≥ 1 be an integer and B(M) = 2^(2^(2^(2^(24600(M+2))))). For every N ≥ 1 and every real b,

  #{0 ≤ i < N : max_{1≤l≤B(M)} |P(i+l) − P(i) − bl| > M} ≥ N/B(M).

**Corollary A*** (added in version 3; no import). For b = 3/2 the same holds with B(M) replaced by 2^(2^(24600M)).

Theorem A* contains Theorem A, with L = 1/δ = B(⌈M⌉) and N₀ = 1; Section 4 is kept because it also proves Theorem A′. The bound is far from sharp, but not as far as one might hope at N = 1: the start 0 alone shows that any admissible B(1), B(2), B(3) is at least 93, 789, 1497 (for M = 2, the start 0 stays within 2 of the slope 1183/788 up to l = 788). (`code/explicit_check.py` computes these three values.) If only N ≥ B is required, the least B for M = 2 is at least 59, since B = 58 fails at N = 59 for some b, and B = 59 passes for every b and every N from 59 to 10⁵; that it passes for all N is not proved. (`code/explicit_check.py`, part E, takes about a second.)

For real b and integers N, L ≥ 1 put

  U_N(b,L) = (1/(NL)) Σ_{i=1}^{N} Σ_{l=1}^{L} log(2 + |P(i+l) − P(i) − bl|),  u_N(L) = inf_{b∈ℝ} U_N(b,L).

**Theorem B.**
- **(i)** (i log-distributed on [1,N], independent l uniform on [1,L])  inf_{b∈ℝ} 𝔼 log(2 + |P(i+l) − P(i) − bl|) → ∞ as min(N,L) → ∞.
- **(ii)** (three-stage law: N log-distributed on [1,X]; given N, i uniform on [1,N] and l independent and uniform on [1,L]; the slope may depend on N, X, L)  (1/H_X) Σ_{N≤X} u_N(L)/N → ∞ as min(X,L) → ∞.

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

For a function f on the cuts and integers N, L ≥ 1 put

  U_N(f,L) = inf_{a∈ℝ} (1/(NL)) Σ_{i=1}^{N} Σ_{l=1}^{L} log(2 + |f(i+l) − f(i) − al|),  V_X(f,L) = (1/H_X) Σ_{N≤X} U_N(f,L)/N.

So V_X(P,L) is the quantity of Theorem B(ii); the law is the three-stage law, and the slope a is fitted for each N.

**Theorem C4** (added in version 3; three-stage law, slope fitted for each N). As min(X,L) → ∞:
- **(i)** inf_{|b|≤1} V_X(P + bJ, L) → ∞, where b is one number for all N ≤ X; and V_X(J, L) → ∞.
- **(ii)** V_X(C_w, L) → ∞ for each of the ten words w of length 2 or 3.
- **(iii)** For f = P + bJ (uniformly in |b| ≤ 1), f = J and f = C_w: (a) (i log-distributed on [1,X], l independent and uniform on [1,L], one slope) inf_a 𝔼 log(2 + |f(i+l) − f(i) − al|) → ∞; (b) (n log-distributed on [1,X]) inf_{a,c} 𝔼 log(2 + |f(n) − an − c|) → ∞ as X → ∞; (c) (a) and (b) hold with |·|^p for every p > 0; (d) (Y log-distributed on [1,X]; given Y, n uniform on [1,Y]) (1/H_X) Σ_{Y≤X} W_Y(f)/Y → ∞ as X → ∞, where W_Y(f) = inf_{a,c} (1/Y) Σ_{n≤Y} log(2 + |f(n) − an − c|).

So Theorem C4 (iii)(b), (c) gives D_{N,p}(C_w) → ∞ for every p > 0, where Theorem C3 has p ≥ 1. It does not give the comparisons (1.1), (1.2), and it says nothing about excursions at a positive proportion of starts (Theorem C1).

For c ∈ {0,1} let F_c(j) = #{1 ≤ i < j : i ≡ c (mod 2), k_ik_{i+1} = 22}, the double 2s with an odd start (c = 1) or an even start (c = 0). By Lemma 10.1, C_1122(n) = F_1(J(n)) and C_2211(n) = F_0(J(n)).

**Theorem D1** (added in version 3; three-stage law, slopes fitted for each N). V_X(C_1122 + C_2211, L) → ∞ as min(X,L) → ∞. Hence max{V_X(C_1122,L), V_X(C_2211,L)} ≥ ½V_X(C_1122 + C_2211, L) → ∞, with the slopes of the two counts fitted separately. Which of the two is large may depend on (X,L).

*Limit laws of K.* Let X₀ be the set of W ∈ {1,2}^ℤ all of whose factors are factors of K, σ the shift, (σW)(r) = W(r+1), and σ̃(W,ε) = (σW, 1−ε) on X₀ × {0,1}. For i log-distributed on [1,X] let (W,ε) = ((k_{i+r})_{r∈ℤ}, i mod 2), with k_r = 1 for r ≤ 0. A **K-law** is a weak limit ν̃ of these laws as X → ∞ along a subsequence, and ν is its image on X₀. ν̃ is σ̃-invariant. Put q(W) = ν̃(ε = 0 | W); then q∘σ = 1 − q. A σ-invariant set S is *locked* if there is s : S → {±1} with s∘σ = −s ν-a.e. on S, that is, −1 is an eigenvalue of almost every ergodic component of ν in S. The set {|2q−1| > 0} is locked, by s = sign(2q−1). An ergodic law has *type T* if −1 and (−1)^{W(1)} are both measurable coboundaries (as in [SH]).

**Theorem D2** (added in version 3; three-stage law, then the K-law). Let w ∈ {1122, 2211}, X_k, L_k → ∞ and sup_k V_{X_k}(C_w, L_k) < ∞. Along a subsequence the laws of the letters and the parity around a log-distributed cut of [1,X_k] converge to a K-law ν̃ with these properties.
- **(i)** There are Borel σ-invariant α : X₀ → (0, 1/6] and F : X₀ → {|z| = 1} with F∘σ = e(−α)F ν-a.e. Here α is the limit of the fitted slopes; if the slopes are a prescribed constant a, then α = a.
- **(ii)** ess sup_ν |2q − 1| = 1. In particular the locked part of ν has positive mass.
- **(iii)** On {α = p/q₀ in lowest terms, q₀ even} (for example α = 1/18) ν is locked, and there is also a ν-a.e. solution s′ = ±1 of s′(σW) = (−1)^{W(1)}s′(W). So almost every ergodic component of ν in this set has type T.

**Corollary D3** (added in version 3). Let w be either word.
1. If ess sup_ν |2q − 1| < 1 for every K-law ν̃, then V_X(C_w, L) → ∞ as min(X,L) → ∞. It is enough that no K-law has a locked part of positive mass.
2. (No import.) With the slope held at 1/18 for all N, V_X(C_w, L) → ∞ unless some K-law ν is locked and of type T on almost every ergodic component. So it is enough that in every K-law a positive mass of ergodic components does not have −1 as an eigenvalue.

**Theorem D4** (added in version 4; three-stage law, then the K-law; computer-assisted through Proposition 9.2). Let w ∈ {1122, 2211}, X_k, L_k → ∞ and sup_k V_{X_k}(C_w, L_k) < ∞. Let ν be the letter law of a K-law obtained as in Theorem D2, and Rν its image under reversal.
- **(i)** ν and Rν are not equivalent, that is, they do not have the same null sets.
- **(ii)** If the letter means of neighbouring rows are a.s. equal in the limit tower (μ₁ = μ₀, Section 10A), then ν and Rν are mutually singular. This holds in particular if the mean letter is ν-a.e. constant.

So V_X(C_w, L) → ∞ for both words if every K-law satisfies the open hypothesis (S) of Section 10.7 or has ν equivalent to Rν. We call this condition (S″).

The *column* of a cut n is the sequence (n, P(n), P²(n), …) mod 2. A word is *smooth* if its run lengths, the run lengths of those, and so on, are again words over {1,2} [TP].

**Theorem D5** (added in version 4; three-stage law, slopes fitted for each N; computer-assisted through Theorem D1). Suppose that some cut M ≥ 3 has the same column as cut 2. Then V_X(C_1122, L) → ∞ and V_X(C_2211, L) → ∞ as min(X,L) → ∞. There is such a cut if K is recurrent and some smooth word does not occur in K [TP, Corollary C1 and Theorem D].

No cut as in Theorem D5 is known, and neither (S″) nor the recurrence of K is proved. Under the same hypothesis the natural frequency of 1122 alone, if it exists, decides the density of 2 [TP, version 5, Theorem D3].

Without a hypothesis it is open whether V_X(C_w, L) → ∞ for one word alone. Theorem D2 reduces it to the readability of the parity in K's limit laws, which is also open (Section 10.7). The hypothesis of D3.1 is not neutral for Keane's question (Section 11).

**Theorem 1** (version 1). For every real β, sup_n |P(n) − βn| = ∞.

**Theorem E** (added in version 3.1; worst case; all smooth sequences, slope 3/2) is stated and proved in Section 12.

## 2. Comparison with earlier work

**Liu and Liu [LL]** (preprint, 20 December 2026). With D = #1 − #2, D(i+l) − D(i) = −2(P(i+l) − P(i) − 3l/2). Their Theorem 1 is Theorem A for the single slope 3/2, with explicit L and explicit lower density. As we read their parameters ((6), (9), (10) there), their length comes from a recursion R_{i+1} = R_i + 2·3^{h_i}, h_i = 8q²2^{R_i}, iterated 8m(m+1)q² times with q = 4(m+3), m = ⌈M⌉: a tower whose height grows with M (their M bounds D, so it corresponds to 2M here). Corollary A* gives a double exponential at slope 3/2, for every N ≥ 1; the gain comes only from the polynomial bound (F3) on the number of factors, as in [RT]. [LL] also prove a polynomial bound, 2²³m¹² for the factors of length m, and use it for their Theorem 2 but not for Theorem 1. New here: all other slopes, with one (L, δ, N₀) (Theorem A) and with explicit constants (Theorem A*), and Theorem A′. Their Theorem 2 is the last line of Corollary B(a) with b = 3/2 in place of the infimum. New here: the infimum over b, taken after N and L; X and L tending to infinity independently; a set of good N of positive lower logarithmic density; log-distributed cuts; and Theorems C4, D1, D2. The use of one logarithm, and the passage from a tight law through a median to a transfer function (Section 5.7.3), are also in their Lemma 4.2. Their proof of Theorem 1 uses the same mechanism as Section 4.3: extrema over nested windows as a short code for positions, the coprimality of 2 and 3, and a count over many scales. Section 4.3 follows [RT]. Their Corollary 2 is the limit in Corollary B(a) at b = 3/2 for the powers |·|^p, p > 0. We did not referee the paper; the authors report complete Lean proofs of both theorems; the formalization is not part of the public release. The preprint is cited by its number on hexagonmath.org; it is not an arXiv number (arXiv:2612.05053 is an unrelated paper).

**This series.** [FE] bounds the largest error on a prefix from below for all slopes at once, with a rate that rests on a preprint; it contains Theorem 1 but gives no bounded length, frequency or average. [MS] proves Corollary B(e) with a rate. [RT] proves that h has range greater than log₂log₂N/6150 on the prefix [0,N]. Lemma 8.2 is its proof with the origin moved to an arbitrary cut, and Corollary A* is the resulting local statement at a positive proportion of starts.

**Substitutions.** For fixed points of primitive substitutions, bounded discrepancy is characterised by the spectrum of the incidence matrix [Ad1, Ad2]; other eigenvalues on the unit circle may occur. In Section 4.4 all iterates have bounded error at once, which gives the Pisot property without primitivity. That tight sums come from a transfer function is Schmidt's theorem [Sc]. Section 8.3 is a finite form of Section 4.4: a bounded number of rows and an explicit closeness of an integer sequence to a geometric one give a Pisot number by a norm and a discriminant bound. This step is routine; we did not find it stated in this form.

**Factors and eigenvalues.** For a minimal and uniquely ergodic subshift, bounded discrepancy of a factor v makes its frequency an additive topological eigenvalue: the discrepancy is a coboundary by the theorem of Gottschalk and Hedlund, and one reduces it modulo 1 [BC, Proposition 2.9]; see also [BCE, Remark 3.9 and Section 5.2], where the link is called an old topic. Theorem D2(i) is a measurable analogue for the limit laws of K, with a random slope and only tight errors (one logarithm), so those results do not apply to it.

**Word counts.** In a short search we found no statement on the discrepancy of C_w for |w| ≥ 2, or of the number of runs. The identities of Lemmas 6.1 and 10.1 are elementary, and the first were observed numerically in unpublished work of this project.

## 3. Two lemmas used throughout

**Lemma 3.1 (two expansions).** The two *expansions* of a word w = w₁…w_m over {1,2} are the words made of runs of lengths w₁, …, w_m with alternating letters, one beginning with a 1 and one with a 2. They are complementary, have the same length ℓ = Σw_i, and their letter sums add to 3ℓ. Hence, if η ≥ 0 and |2β − 3| > 2η, at most one of them has mean letter within η of β.

*Proof.* At each site the two letters are 1 and 2. If both means were within η of β, their sum 3 would be within 2η of 2β. ∎

K(P(a), P(b)] is the expansion of K(a,b] that begins with a 1 if a is even and with a 2 if a is odd.

**Lemma 3.2 (given [DP], [HM]).** No Pisot number lies in [1.499, 1.501].

*Proof.* By [HM, eq. (2)], every Pisot number below the golden ratio is a root of x^r(1 + x − x²) = 1 or of x^r(1 + x − x²) = x² − 1 (r ≥ 1), or of x⁶ − 2x⁵ + x⁴ − x² + x − 1 (up to factors that vanish only at ±1). Let [a,b] = [1.499, 1.501]; the inequalities below are checked in exact fractions in `code/pisot_check.py`. On [a,b], 1 + x − x² > 0, so g_r(x) = x^r(1 + x − x²) increases in r. For r ≤ 3, g_r(x) ≤ g₃(x) ≤ b³(1 + a − a²) < 1 < a² − 1 ≤ x² − 1. For r ≥ 4, g_r(x) ≥ g₄(x), and g₄ decreases on [a,b], since its derivative is x³(4 + 5x − 6x²) < 0; so g₄(x) ≥ g₄(b) > b² − 1 ≥ x² − 1 > 1. So neither family has a root in [a,b]. The sextic is negative there by termwise bounds. ∎

The next Pisot number, 1.50159…, is so close that a density bound of about the precision of [Ch] is needed. Appendix B gives a check of Lemma 3.2 by a finite search that does not use the list (version 3; not used in any proof).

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

**Lemma 6.3 (given [Ch]; the proof is replaced in version 3).** For all cuts u ≤ v, |P(v) − P(u) − (3/2)(v−u)| ≤ 0.00084(v−u) + 2⁴³. In particular |P(i+l) − P(i) − 3l/2| ≤ 0.001·l + C₁ for all i, l ≥ 0, with C₁ = 2⁴³.

*Proof.* Consider the machine with the 2²¹ states c ∈ {1,2}²¹. It reads a letter, expands it 21 times, where c_t is the colour of the next run at level t, updates the colours, and so writes a word of at most 2²¹ letters. From any state an infinite input word gives a 22-feasible output: the input is 1-feasible, and each of the 21 expansions starts at a run boundary and writes full runs, so it adds one level. Let z be the output along a closed path. Repeating the path for ever gives the output z^∞, which is 22-feasible, so by [Ch] #₁(z) and #₂(z) are both less than 0.50084|z|. Every finite path splits into simple closed paths and a remaining path with fewer than 2²¹ steps, and the output of a step depends only on the state and the letter. So for the output w of any finite path, #ₓ(w) ≤ 0.50084|w| + 2⁴² (x = 1, 2). Now let a, a′ be the cuts with P²¹(a) ≤ u < P²¹(a+1) and P²¹(a′) ≤ v < P²¹(a′+1). All P^t(a), 1 ≤ t ≤ 21, are run boundaries, so K(P²¹(a), P²¹(a′)] is an output of the machine (a = 0 is allowed). It differs from K(u,v] by at most 2²¹ letters at each end. Hence #ₓ(K(u,v]) ≤ 0.50084(v−u) + 2⁴³. Finally P(v) − P(u) − (3/2)(v−u) = #₂ − (v−u)/2 = −(#₁ − (v−u)/2). ∎

[Ch] is applied here to periodic 22-feasible words, not only to K; this is the form in which [Ch] states it. Version 2 proved a weaker form (0.001 in place of 0.00084, a constant that was not explicit) through limits of shifts of K.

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

**Rest of Theorem C3.** D_{N,p}(P)^p is the infimum in Corollary B(b) with |·|^p in place of the logarithm, so D_{N,p}(P) → ∞ by Corollary B(c). Since R(N) → ∞, (1.1) and (1.2) give D_{N,p}(C_w) → ∞ for all ten words. ∎ (Theorem C4(iii)(b), (c), proved in Section 9, gives this divergence for every p > 0, without the comparison.)

## 7. Proof of Theorem 1

If |P(n) − βn| ≤ C for all n, no start is counted in Theorem A for M = 2C and b = β. ∎

## 8. Proof of Theorem A* and Corollary A* (added in version 3)

This section makes Section 4 finite. Lemma 8.1 replaces the compactness of Lemma 4.1 by one root whose first J images are good; Lemma 8.2 is the local range theorem at slope 3/2 with explicit constants; Proposition 8.3 follows Section 4.4 for a finite number of rows and ends at an exact Pisot number. The numerical constants and the arithmetic that compares them are in Appendix A.

**Conventions.** For fixed b, M and an integer L, a cut a is *good* if |P(a+l) − P(a) − bl| ≤ M for 1 ≤ l ≤ L. If a is good, every interval inside [a, a+L] has error at most 2M in absolute value, by subtraction. K[u,v) = k_{u+1}…k_v for cuts u ≤ v.

### 8.1 Elementary facts

(F1) P is strictly increasing and n ≤ P(n) ≤ 2n. So Pʲ(v) − Pʲ(u) lies between v−u and 2ʲ(v−u) for u ≤ v.

(F2) *Images.* Run n+1 of K occupies the cuts [P(n), P(n+1)), has length k_{n+1}, and consists of 1s if n is even and of 2s if n is odd. So the *image* K[P(u),P(v)) of K[u,v) is made of runs of lengths k_{u+1},…,k_v with alternating letters, and starts with 1 or 2 according to the parity of u. The two possible images of a word are its two expansions (Lemma 3.1).

(F3) *Complexity* [RT]. K has at most 64ℓ⁵ factors of length ℓ ≥ 1. As 111 is not a factor, t consecutive letters contain at least (t−2)/3 letters 2, so their image has length t′ with t′−2 ≥ (4/3)(t−2). Hence the s-th image of three letters has length at least 2+(4/3)^s. Let s = ⌈log_{4/3} ℓ⌉. Given K[n,n+ℓ), let a be the cut with P^s(a) ≤ n < P^s(a+1). The s-th image of k_{a+2}k_{a+3}k_{a+4} has length at least ℓ+2, so K[n,n+ℓ) lies in the s-th image of k_{a+1}…k_{a+4}. It is determined by these 4 letters, the s parities of a, P(a), …, P^{s−1}(a), and the offset n − P^s(a) < 2^s. This gives at most 16·4^s ≤ 64·4^{log_{4/3}ℓ} ≤ 64ℓ⁵ words. (`code/explicit_check.py`, part B, compares with the true counts and checks (F2) on K.)

### 8.2 A root, and the central slope

**Lemma 8.1.** Let J ≥ 0, L ≥ 1 and N ≥ 1. If fewer than N/((J+1)2ᴶ) of the cuts 0 ≤ i < N are not good, then some i ≥ 0 has Pʲ(i) good for all 0 ≤ j ≤ J.

*Proof.* Take the integers 0 ≤ i < N/2ᴶ; there are at least N/2ᴶ of them (if N < 2ᴶ, only i = 0). By (F1), Pʲ(i) ≤ 2ʲi < N for j ≤ J, and Pʲ is injective. So at most J+1 times the number of non-good cuts below N, hence fewer than N/2ᴶ, of these i have a non-good cut among i, P(i), …, Pᴶ(i). ∎

*Law.* **Change of law**: the law of Pʲ(i), for i uniform on the roots below N/2ᴶ, is not the counting law on [0,N); it is dominated by 2ᴶ times it. The factor (J+1)2ᴶ pays for this, and only one root is needed.

Recall h(n) = 2P(n) − 3n. It is an integer, h(n) ≡ n (mod 2), |h(n+1)−h(n)| = 1, and

  (8.1) P(v) − P(u) = (3/2)(v−u) + (h(v)−h(u))/2.

For an integer A ≥ 1 let s, m_q, u_q, I_q, T_q (0 ≤ q ≤ s), J₀ and L₀(A) be the constants (A.1) of Appendix A. In particular m₀ = 16(A+1), I_q = 32⌈log₂m_q⌉, T_q = 2^{I_q}, m_{q+1} = 4T_q², J₀ = I_{s−1} and m_s = 2^{2J₀+2}.

**Lemma 8.2 (local range theorem).** log₂log₂L₀(A) ≤ 6150A. There is no cut i such that for every 0 ≤ j ≤ 2J₀−2 the oscillation (maximum minus minimum) of h on [Pʲ(i), Pʲ(i)+L₀(A)] is at most A.

This is the proof of [RT] with the origin moved to an arbitrary root; it is also the finite form of Section 4.3.

*Proof.* The size bound is (A.2). Suppose i is such a cut. Let i_j = Pʲ(i), M₀ = 4m_s = 2^{2J₀+4}, and M_j = Pʲ(i+M₀) − i_j ≤ 2ʲM₀. Let E_j = [i_j, i_j+M_j) be the j-th image of [i, i+M₀). For j ≤ 2J₀−2 we have M_j+m_s ≤ 2^{4J₀+2}+2^{2J₀+2} < L₀, so h has oscillation at most A on [i_j, i_j+M_j+m_s]. If an interval of row k in E_k has length D₀ and its successive images have lengths D₁, D₂, …, then (8.1) gives D_{t+1} = rD_t+ε_t with r = 3/2, |ε_t| ≤ A/2, and therefore

  (8.2) rᵗ(D₀−A) ≤ D_t ≤ rᵗ(D₀+A)  as long as rows k, …, k+t−1 are among 0, …, 2J₀−2.

For a finite set S of cuts let top(S) = max_S h. For a cut y ≥ i_j of row j let H_ρ(y) = max{h(t) : t ≥ i_j, |t−y| ≤ ρ}. ("Row j" is the range of Pʲ above i_j; all rows are parts of K.)

*The code.* Fix q < s and write m, I, T for m_q, I_q, T_q. Then m ≥ 16, m ≥ 2A and I = 32⌈log₂m⌉. Fix a row k < J₀ and a cut c ≥ i_k of row k. For c ≤ x < c+T and 0 ≤ j < I let (closed sets of cuts)

  Λ_j = [Pʲ(c), Pʲ(c+T+3m)],  Ω_j(x) = [Pʲ(x), Pʲ(x+3m)] ⊂ Λ_j,  δ_j(x) = top Λ_j − top Ω_j(x) ≥ 0.

(i) *The map x ↦ (K[x,x+3m); δ₀(x), …, δ_{I−1}(x)) is injective on [c,c+T).* Let x < x′ have the same code. We claim for 0 ≤ j ≤ I that Pʲ(x′)−Pʲ(x) = rʲ(x′−x) and that the words between the end cuts of Ω_j(x) and of Ω_j(x′) agree. This holds for j = 0. Suppose it holds for j < I. By (8.1), h relative to its value at the left end is determined by the word, so top Ω_j(x) − h(Pʲx) = top Ω_j(x′) − h(Pʲx′). The tops are equal because the δ_j are equal and Λ_j is common. So h(Pʲx) = h(Pʲx′). Then Pʲx ≡ Pʲx′ (mod 2), so by (F2) the next words agree, and by (8.1) the difference is multiplied by exactly 3/2. At j = I the integer (3/2)ᴵ(x′−x) shows that 2ᴵ divides x′−x, but 0 < x′−x < 2ᴵ.

(ii) *Σ_{x∈[c,c+T)} Σ_{j<I} δ_j(x) > TI/32.* By (F3) there are at most 64(3m)⁵ ≤ m⁹ ≤ 2^{9I/32} words. The number of vectors in ℤ_{≥0}ᴵ with sum at most I/16 is at most z^{−I/16}(1−z)^{−I} at z = 1/16, which is 2^{I/4}(16/15)ᴵ < 2^{0.3432I}. So fewer than 2^{0.6245I} ≤ 2^{I−1} = T/2 codes have Σδ_j ≤ I/16 (as I ≥ 128). By (i) more than T/2 starts have Σ_jδ_j(x) > I/16.

(iii) *Transfer.* Put R = m_{q+1} = 4T² and Δ_l = (1/M_l) Σ_{y∈E_l} (H_R(y) − H_m(y)) ≥ 0, an average over the cuts of E_l (**change of law**: from starts x of row k to cuts y of row k+j, weighted by length). *Then Σ_{j<I} Δ_{k+j} ≥ I/256.* Use the chunks c = i_k+tT, 0 ≤ t ≤ ⌊M_k/T⌋−2, and let X be the union of the sets [c,c+T). Since M_k ≥ M₀ ≥ 4T, |X| ≥ M_k−2T ≥ M_k/2. As 3m < T, all windows Λ_j lie in the closure of E_{k+j}. For x ∈ X let Y_j(x) = [Pʲ(x+m), Pʲ(x+2m)) ⊂ E_{k+j} and take y ∈ Y_j(x). By (F1) [y−m,y+m] ⊂ Ω_j(x), and Λ_j has length at most 2ʲ(T+3m) ≤ T² ≤ R. So H_R(y) − H_m(y) ≥ δ_j(x). By (8.2), |Y_j(x)| ≥ rʲ(m−A) ≥ rʲm/2 and M_{k+j} ≤ rʲ(M_k+A) ≤ 2rʲM_k; the rows used are at most k+I−1 ≤ 2J₀−2. For fixed j a cut y with Pʲ(a) ≤ y < Pʲ(a+1) lies in Y_j(x) only if x+m ≤ a < x+2m, so for at most m values x. Hence

  (rʲm/2) Σ_{x∈X} δ_j(x) ≤ m M_{k+j}Δ_{k+j} ≤ 2m rʲ M_k Δ_{k+j},  so  Σ_{x∈X} δ_j(x) ≤ 4M_kΔ_{k+j}.

Sum over j < I and use (ii): 4M_kΣ_jΔ_{k+j} ≥ |X|I/32 ≥ M_kI/64.

(iv) *Contradiction.* Write Δ^{(q)}_l for Δ_l at scale q. Sum (iii) over 0 ≤ k < J₀. Each row l ≤ 2J₀−2 occurs at most I_q times, so Σ_{l≤2J₀−2}Δ^{(q)}_l ≥ J₀/256. Sum over q < s; the radii telescope pointwise:

  4AJ₀ = sJ₀/256 ≤ Σ_{l≤2J₀−2} (1/M_l) Σ_{y∈E_l} (H_{m_s}(y) − H_{m₀}(y)) ≤ (2J₀−1)A,

because the cuts involved lie in [i_l, i_l+M_l+m_s], where h oscillates by at most A. This is false. ∎

*Proof of Corollary A*.* Let b = 3/2, A = 4M, L = L₀(A), J = 2J₀−2. If a is good, |h(t)−h(a)| ≤ 2M on [a,a+L], so the oscillation there is at most 4M = A. By Lemma 8.2 no i has Pʲ(i) good for all j ≤ J. By Lemma 8.1, for every N ≥ 1 at least N/((J+1)2ᴶ) ≥ N/L starts are not good. And L ≤ 2^(2^(24600M)) by (A.2). A larger value in place of L weakens the statement. ∎

### 8.3 Slopes away from 3/2

Let M ≥ 1 be an integer and e, Λ, m, w, J, L the constants (A.3) of Appendix A: e = 24600(M+1), Λ = 2^(2^e), m = 2MΛ, w = 64m⁵, J = 2^(3w³), L = 2ᴶ(5M+m).

**Proposition 8.3 (given [Ch] and [DP], [HM]).** For every real b there is no cut i such that Pʲ(i) is good (for b, M, L) for all 0 ≤ j ≤ J.

*Proof.* Suppose there is one.

**Step 0. Position of b.** By Lemma 8.2 with A = 4M+4, Λ ≥ L₀(A) =: L₀ and 2J₀ ≤ log₂Λ ≤ J (A.4); also L ≥ Λ. If |b−3/2| ≤ 1/Λ, then for a good cut a and t ∈ [a,a+L₀] we get |P(t)−P(a)−(3/2)(t−a)| ≤ M+1, so |h(t)−h(a)| ≤ 2M+2 and the oscillation of h is at most A on [Pʲ(i),Pʲ(i)+L₀] for all j ≤ 2J₀−2. This contradicts Lemma 8.2. So |b−3/2| > 1/Λ, that is

  (8.3) m|b−3/2| > 2M.

A good cut and Lemma 6.3 give |b−3/2| ≤ 0.00084+(M+2⁴³)/L < 0.00085. So b ∈ (1.49915, 1.50085).

**Step 1. The window decides the image.** Let n₀ = 5M and, for j ≤ J, R_j = [Pʲ(i), Pʲ(i+n₀+m)], S_j = [Pʲ(i), Pʲ(i+n₀)). The length of R_j is at most 2ᴶ(n₀+m) = L, so every interval inside R_j has error at most 2M. Take two occurrences of a word of length m, in R_j and in R_{j′} with j, j′ < J. Their images lie in R_{j+1}, R_{j′+1}, have the same length ℓ ≥ m, and have letter sums within 2M of bℓ. If the images were different, they would be the two expansions of the word, whose sums add to 3ℓ (Lemma 3.1), so 2ℓ|b − 3/2| ≤ 4M, against (8.3). So there is a map Φ with image = Φ(word), the same for all rows j < J.

**Step 2. A closed alphabet.** For u ∈ S_j let Xʲ_u = K[u,u+m). This window lies in R_j, since Pʲ(i+n₀)+m ≤ Pʲ(i+n₀+m). Let Xʲ be the word (Xʲ_u)_{u∈S_j} over the alphabet of length-m factors of K, which has at most w symbols by (F3). For a symbol v with first letter v₀ that occurs in some Xʲ, j < J, let θ(v) be the list of the v₀ words Φ(v)[t,t+m), 0 ≤ t < v₀; they fit since |Φ(v)| ≥ m+v₀−1. Then Xʲ⁺¹ = θ(Xʲ) for j < J; this uses only rows j ≤ J−1, and the images of the cuts of S_j tile S_{j+1}.
Let 𝒲_n be the set of symbols in X⁰, …, Xⁿ. These sets increase and have between 1 and w elements, so 𝒲_n = 𝒲_{n+1} for some n ≤ w−1. Put 𝒲 = 𝒲_n. As w < J, θ is defined on 𝒲, and it maps 𝒲 to nonempty words over 𝒲. So all iterates θⁿ, n ≥ 0, are defined on words over 𝒲, all Xʲ (j ≤ J) are words over 𝒲, and every symbol of 𝒲 occurs in some Xᵏ with k ≤ w−1. From here on θ is an abstract substitution; |θⁿV| makes sense for all n, also beyond J, but an error bound is used only for rows ≤ J.

For a word V over 𝒲 let F(V) = |θ(V)| − b|V|. It is additive. |θ(V)| is the sum of the first letters of the symbols of V. So if V is a factor of Xʲ, j ≤ J, then F(V) is the error of an interval in S_j, and |F(V)| ≤ 2M. In particular

  (8.4) |F(V)| ≤ 2M if V is a factor of θⁿ(v), v ∈ 𝒲, n ≤ J−w+1,

because θⁿ(v) is a factor of Xᵏ⁺ⁿ when v occurs in Xᵏ, k ≤ w−1.

**Step 3. Two returns.** *There are v ∈ 𝒲 and 1 ≤ h ≤ w² such that v occurs twice in θ^h(v).* Let G be the directed multigraph on 𝒲 with one edge v→v′ for each occurrence of v′ in θ(v). Out-degrees are 1 or 2. Occurrences of v in θ^h(v) correspond to paths of length h from v to v. If some v has two outgoing edges inside its strongly connected component, complete each to a closed path at v of length at most w. These paths γ₁, γ₂ have different first edges, and γ₁^{|γ₂|}, γ₂^{|γ₁|} are two closed paths of the same length h ≤ w². Otherwise a path is determined by its first vertex, the at most w−1 times at which it changes component, and one of at most two edges at each of these times. So there are at most Σ_{t<w} C(n,t)2ᵗ ≤ (1+2n)^{w−1} paths of length n from a vertex, and |θⁿX⁰| ≤ 5M(1+2n)^{w−1}. But D_n := |θⁿX⁰| = |Xⁿ| for n ≤ J satisfies D_{n+1} ≥ bD_n − 2M, so D_n ≥ bⁿ(5M − 2M/(b−1)) ≥ 0.9M·bⁿ. At n = 8w² ≤ J this gives 0.18·1.49915^{8w²} ≤ (1+16w²)^{w−1}, which is false (A.4).

Write θ^h(v) = Av… = AUv…, with A the prefix before one of the two occurrences and AU the prefix before the later one; U is not empty. Put d_n = |θⁿU| ≥ 1 and e_n = d_{n+1} − bd_n = F(θⁿU) for n ≥ 0.

**Step 4. The errors are summable over an explicit range.** Let 0 ≤ s < h and q ≥ 1 with hq+h ≤ J−w+1. In θ^{hq}(v) choose one of the two marked copies of v in θ^h(v), then one of the two copies in the θ^h-image of that copy, and so on, q times. The part before the final copy is the concatenation over t = q−1, …, 0 of θ^{ht}(A) or θ^{ht}(AU), with independent choices. Apply θˢ. The 2^q words obtained are prefixes of θ^{hq+s}(v), so by (8.4) their F-values lie in [−2M,2M]. The largest minus the smallest is Σ_{t<q}|F(θ^{ht+s}U)|. So this sum is at most 4M, and summing over s,

  (8.5) Σ_{n<hq} |e_n| ≤ 4Mh ≤ 4Mw².

**Step 5. A block with tiny errors.** Let ε = 2^(−2w³), N₁ = 4Mw²/ε and q = wN₁. Then hq+h+w ≤ J (A.4), so (8.5) applies. Its range contains N₁ disjoint blocks of w consecutive indices. So for some n₁ ≥ 0

  (8.6) Σ_{t<w} |e_{n₁+t}| ≤ ε.

Let r ≤ w be the degree of the minimal polynomial χ of the integer sequence (d_n)_{n≥0}: the monic polynomial of least degree with χ(S)d = 0, S the shift. It is the same over ℚ and over ℂ. Let 𝐌 be the incidence matrix of θ on 𝒲. Then d_n = 1ᵀ𝐌ⁿa with a the vector of symbol counts of U, so χ divides the characteristic polynomial of the integer matrix 𝐌. By Gauss's lemma χ ∈ ℤ[x], and its roots are eigenvalues of 𝐌. Column sums of 𝐌 are at most 2, so all roots have modulus at most 2. Hence for a monic divisor of χ over ℂ the sum of the moduli of its coefficients is at most 3ʷ.

Put λ = b^{−r}d_{n₁+r} and t_j = λbʲ − d_{n₁+j} for 0 ≤ j ≤ r. Then t_j = Σ_{j≤l<r} b^{j−l−1}e_{n₁+l}, so |t_j| ≤ ε. For any polynomial Q of degree at most r, Q(S)d at n₁ equals λQ(b) − Σ_jQ_jt_j. With Q = χ,

  (8.7) |λχ(b)| ≤ 3ʷε.

**Step 6. Every root of modulus at least 1 is very close to b.** Let γ be a root of χ with |γ| ≥ 1, γ ≠ b, and χ_γ = χ/(x−γ). The sequence χ_γ(S)d is annihilated by S−γ, so it equals c_γγⁿ with c_γ = Σ_j(χ_γ)_jd_j, and c_γ ≠ 0 because χ is minimal. By (8.7),

  (8.8) |c_γ| ≤ |c_γγ^{n₁}| = |λχ(b)/(b−γ) − Σ_j(χ_γ)_jt_j| ≤ 3ʷε(1+1/|b−γ|).

*Lower bound.* The coefficients of χ_γ lie in ℤ[γ], so c_γ is a nonzero algebraic integer. Its images under the embeddings of ℚ(γ) are the c_γ′, γ′ the conjugates of γ, which are roots of χ. As |θ(V)| ≤ 2|V|, d_j ≤ 2ʲ|U| ≤ 2^{w+w²} for j ≤ w. So |c_γ′| ≤ 3ʷ2^{w+w²}. The norm is an integer ≠ 0, so

  |c_γ| ≥ (3ʷ2^{w+w²})^{−w} ≥ 2^(−w³−2.6w²).

Let ρ = 4^(−w²). If |b−γ| ≥ ρ, then (8.8) gives |c_γ| ≤ 2·3ʷε/ρ ≤ 2^(1+1.6w+2w²−2w³), which is smaller than the lower bound (A.4). So **every root γ of χ with |γ| ≥ 1 satisfies |γ−b| < ρ.** (For γ = b this is trivial.)

**Step 7. A Pisot number near b.** χ has a root of modulus at least 1, since otherwise d_n → 0, while d_n ≥ 1. Let γ be one and g ∈ ℤ[x] its minimal polynomial, monic, of degree D ≤ w, a divisor of χ. Suppose g had two different roots within ρ of b. The discriminant of g is a nonzero integer, and all differences of roots are at most 4, so 1 ≤ (2ρ)²·4^{D(D−1)−2}, hence 2ρ ≥ 4^{1−D(D−1)/2} > 4^{−w²/2}, against ρ = 4^(−w²). So γ is the only root of g with modulus at least 1. The complex conjugate of γ has the same property, so γ is real, and γ > 1 as it is near b. So γ is a Pisot number, and |γ−b| < ρ puts it in [1.499,1.501]. This contradicts Lemma 3.2. ∎

*Proof of Theorem A*.* By Proposition 8.3 and Lemma 8.1, for every N ≥ 1 and b, at least N/((J+1)2ᴶ) of the cuts 0 ≤ i < N are not good for (b, M, L). With B* = 2^(2J) we have (J+1)2ᴶ ≤ B* and L ≤ B*, as 5M+m ≤ 2ᴶ. Enlarging L to B* keeps non-good cuts non-good, so the claim holds with B*, and with every larger number. Finally B* ≤ B(M) by (A.5). ∎

**What costs the four exponentials.** Λ: two (Lemma 8.2). J is exponential in a power of Λ: one more, from the size of the norm in Step 6. L = 2ᴶ·…: one more, because an interval followed through J rows grows at a geometric rate. A bound with three exponentials would need J polynomial in w in Steps 5–6; removing the last one would need a way to follow only short intervals.

*Where K and {1,2} enter.* Starts of runs of K are exactly the images under P (Lemma 8.1), and the parity rule (F2); the complementary expansions have mean 3/2, whose denominator is 2 (Lemma 8.2(i)); the band of Lemma 6.3 contains no Pisot number. For the self-reading word over {1,3}, Steps 1–7 run off the centre 2 and end at its Pisot slope 2.2055… (`code/explicit_check.py`, part C: a closed alphabet of 56 windows, h = 6, minimal polynomial x³ − 2x² − 1); Lemma 3.2 is the line that fails there. If runs 22 are written 21, the two images of a word are not complementary, and Step 1 fails.

## 9. Proof of Theorem C4 (added in version 3)

The proof of Theorem B(ii) controls the heights h_j along the images of a cut by a stopping argument (Lemma 5.1). For f = P + bJ with b ≠ 0 the heights along the images no longer control the error of the first row, and repeated triangle inequalities would spend a second logarithm. The new step is a backward estimate (Section 9.4): the first logarithm is used once backwards, through the ancestors of a cut, to control the initial error, and once forwards, as in Section 5, for the code. Neither use assumes independent ancestor digits.

### 9.1 Reductions

Adding a bounded function or an affine function to f, or multiplying f by a fixed nonzero number, changes U_N(f,L) and V_X(f,L) by at most a constant.

*Words.* By Lemma 6.1, and as R = J or J + 1, every count of a word of length 2 or 3 is ±(P + bJ) plus an affine function plus a bounded remainder, or J/2 plus a bounded remainder (`code/runs_check.py`, part 2, gives the ranges):

| words | count, up to an affine function and O(1) | b |
|---|---|---|
| 11, 112, 211 | −(P + J/2) | 1/2 |
| 22, 122, 221 | P − J/2 | −1/2 |
| 121 | −(P − J) | −1 |
| 212 | P + J | 1 |
| 12, 21 | J/2 | — |
| 1, 2 | ∓P | 0 |

All |b| ≤ 1. So (ii) follows from (i).

*The run count J* (**change of law**: uniform pairs (i,l) to uniform pairs of run indices (j,t)). For 1 ≤ j ≤ ⌊N/2⌋ and 1 ≤ t ≤ ⌊L/2⌋ the pairs i = P(j), l = P(j+t) − P(j) are distinct, satisfy 1 ≤ i ≤ N, 1 ≤ l ≤ L, and J(i+l) − J(i) = t. Since ⌊N/2⌋ ≥ N/3 for N ≥ 2, keeping only these pairs loses a factor at most 9 when N, L ≥ 2. The residual is t − al with l = P(j+t) − P(j), and t ≤ l ≤ 2t. If |a| ≥ 1/4, then |t − al| = |a|·|l − t/a| and log(2 + |y|/4) ≥ log(2 + |y|) − log 4. If |a| < 1/4, then |t − al| ≥ t/2 ≥ |l − 3t/2|. So U_N(J,L) ≥ (u_{⌊N/2⌋}(⌊L/2⌋) − log 4)/9, and keeping the even N = 2m in the harmonic sum,

  V_X(J,L) ≥ (H_{⌊X/2⌋}/(18H_X))·(V_{⌊X/2⌋}(P,⌊L/2⌋) − log 4).

As H_{⌊X/2⌋}/H_X → 1, V_X(J,L) → ∞ follows from Theorem B(ii) alone. The slope may depend on N throughout.

*Other laws.* The proofs of (ii) ⇒ (i) in Section 5.1 and of Corollary B(b), (c), (d) use only that the increments are bounded and that log(2+|s−t|) ≤ log(2+|s|) + log(2+|t|). The increments of P + bJ lie in [0,3] for |b| ≤ 1, those of J and of C_w in [0,1]. So (iii)(a)–(d) follow from (i) and (ii), uniformly in |b| ≤ 1; in (d) the terms N < L now cost at most H_L log(2+3L). For the same reason the analogue of Corollary B(a) holds: as U_N(f,L) ≤ log(2+3L), the set {N : U_N(f,L) > C} has lower logarithmic density at least C/log(2+3L) for L large (a remark of the referee).

It remains to prove inf_{|b|≤1} V_X(P + bJ, L) → ∞. Fix f = P + bJ and suppose that X, L → ∞ along a sequence and b = b_{X,L} ∈ [−1,1] with V_X(f,L) ≤ C₀. Pass to a subsequence with b → b_*; below b denotes the actual value before the limit and b_* in the limit, and g_b(t) = t + b/t converges uniformly on [1.4,1.6].

### 9.2 The limit law

We follow Section 5.7 with f in place of P and point out the changes. For N ≤ X let a_N ∈ [0,3] be a slope with cost at most U_N(f,L) + 1 (the increments of f lie in [0,3], so slopes outside [0,3] are not better). The law is the three-stage law of Section 5.7: N log-distributed on [1,X], n uniform on [1,N] given N, l uniform on [1,L]; the marginal of n is within O(1/H_X) of the log law on [1,X].

*Slopes* (as 5.7.1; only bounded increments are used). With Q → ∞ slowly, exp(8Q³) ≤ √L, and good N defined by cost at most Q, good N ≤ N′ ≤ Q²N have |a_N − a_{N′}| ≤ 4/√L. Let â(t) be the slope at the least good N ≥ t (default 0; this default has probability tending to 0). Then â(n) − a_N → 0 in probability, and â(P^j(n) + d) − â(n) → 0 for fixed j, d (**change of law** along P^j, injective, (5.8)). Also â(J^j(n)) − â(n) → 0 (**change of law** along J^j: J^j is at most 2^j to one and J^j(t) ≤ t, so the image of the log law has mass at most 2^j/(yH_X) at y).

*Growth.* As (5.10), f(n)/n − â(n) → 0 in probability (the increments of f − a_Nt are bounded by 3). By Lemma 6.3, P(t)/t ∈ [1.4991, 1.5009] and J(t)/t ∈ [0.6662, 0.6672] for all large t, so f(t)/t is within 0.0015 of g_b(3/2) for |b| ≤ 1. On [1.4,1.6] the derivative of g_b is at least 1 − 1/1.4² > 0.48. So with probability tending to 1, â(n) has exactly one inverse β̂(n) ∈ [1.4,1.6] under g_b (otherwise put β̂(n) = 1.5); β̂ varies slowly in the same sense as â. For real t put e_t(s) = P(s) − ts. Since P(J(s)) ≤ s ≤ P(J(s)) + 1, the exact identity

  e_t(s) = f(s) − g_b(t)s + (b/t)e_t(J(s)) + (b/t)(s − P(J(s)))

holds. Apply it with t = β̂(n), frozen at the starting cut, at s = n, J(n), …, J^{k−1}(n). For fixed k each residual f(s) − g_b(t)s, divided by n, tends to 0 in probability, by the changes of law above; the last term is at most 0.6·1.4^{−k}n. Let k grow: P(n)/n − β̂(n) → 0 in probability. As in (5.11), P^j(n)/n − β̂(n)^j → 0 for each j. In the limit β ∈ [1.499, 1.501] (by Lemma 6.3) and α := lim a_N = g_{b_*}(β), a function of β.

*The tower.* Form W_j(r) = k_{P^j(n)+r}, Y_j(x) = P^j(n+x) − P^j(n), π_j = P^j(n) mod 2, the slope β̂(n), and Z = f(n) − f(n+l) + a_Nl, and pass to a joint limit in law as in Section 5.7.3; 𝔼 log(2+|Z|) ≤ C₀ + 1 gives tightness. Condition on β, and let ν be the conditional law of W₀. (T1), (T2), (T3) hold as there. Instead of (T4) we have the identity

  (9.1) 𝔼 Σ_{0≤r<Y_j(1)} F(σ^rW_j) = β^j ∫F dν  for all j ≥ 0 and Borel F ≥ 0.

(**Change of law**: from input cuts to output sites, with the exact weight.) Its proof is that of (5.12), keeping the ratio y/n instead of bounding it by 2β̂(n)^j: the intervals [P^j(n), P^j(n+1)), 1 ≤ n ≤ X, partition [1, P^j(X+1)), as P^j(1) = 1; the part above X has log mass O(j/H_X); on each interval y/n − β̂(n)^j → 0 and β̂(y) − β̂(n) → 0 in probability, with at most 2^j terms. So replacing 1/n by β̂(y)^j/y costs o(1) for bounded cylinder tests, also against continuous functions of β, and both sides of (9.1) converge. Disintegrate over β on a countable generating algebra and extend by monotone convergence. In particular (9.1) implies (T4), and with j = 0, ν is shift-invariant.

*The transfer function.* Since J(t+1) − J(t) = 1 exactly when the site t+1 ends a run, that is when k_{t+1} ≠ k_{t+2}, replacing (n,l) by (n+1,l−1) at fixed N changes Z by k_{n+1} + b[k_{n+1} ≠ k_{n+2}] − a_N, at a cost of 1/N + 1/L in total variation. As in (T5) of Section 5.7.3, the lower conditional median G(W) of Z given W₀ = W (and β) satisfies

  G(σW) − G(W) = W(1) + b[W(1) ≠ W(2)] − α  for ν-a.e. W,  ∫ log(2+|G|) dν < ∞.

The increment has modulus below 3 and needs one letter of lookahead. (`code/runs_check.py`, part 1, checks J ∈ {R−1, R} and the rule for the increments of J on K.)

**Definition 9.1.** Let 1.499 ≤ β ≤ 1.501, |b| ≤ 1 and α = β + b/β. A **(β,b)-tower** consists of ν, random W_j, Y_j, π_j satisfying (T1)–(T3) of Section 5.2 and (9.1), and a Borel G with the transfer identity just displayed and ∫log(2+|G|)dν < ∞.

So failure of (i) gives a (β,b_*)-tower for almost every value β of the limit slope. It remains to prove:

**Proposition 9.2 (given [Ch] and [DP], [HM]).** For 1.499 ≤ β ≤ 1.501 and |b| ≤ 1 there is no (β,b)-tower. For β = 3/2 this needs no import.

In the rest of this section a (β,b)-tower is fixed, ρ = b/β, so |ρ| < 0.6672, and C denotes an absolute constant that may increase from line to line.

### 9.3 Ancestors and a recurrence

A word W ∈ {1,2}^ℤ whose runs have length at most 2 has a *derivative*: its sequence of run lengths, indexed so that the run containing site 1 has index 1. The *parent* of a cut y of W is the cut q of the derivative such that run q+1 contains the site y+1; then y lies at offset 0 or 1 after the first cut of that run. Repeating gives the *ancestor at depth r*, if the derivatives exist. In a tower the parent of a cut y of row j+1 is the cut q of row j with Y(q) ≤ y < Y(q+1), where Y is the image map of the row, because row j is the run-length sequence of row j+1, read from the cut 0, which is a run boundary. By (9.1), applied to the indicator of the set of words that have no derivative of some order, or where the transfer identity fails at some shift, ν-almost every word has ancestors at every depth and valid values of G at all of them. So every finite backward test below is a Borel test of the bottom row alone.

The parent map is nondecreasing and does not increase gaps. Let x < x′ be cuts of a row, followed forward through rows 0, 1, …, each time to a cut of the next row at offset 0 or 1 after the image of the cut before (in particular along exact images, offset 0). Let D_j be their gap in row j, E_j the letter sum of row j over the gap minus βD_j, d_j = D_{j+1} − (that letter sum), so |d_j| ≤ 1 and d_j = 0 along exact images, and g_j the difference of G at the two cuts of row j (right minus left). Then

  D_{j+1} = βD_j + E_j + d_j,  (9.2) E_j = ρE_{j−1} + g_j + ρd_{j−1}  (j ≥ 1).

*Proof of (9.2).* The number of run ends in the gap of row j is the parent gap D_{j−1}, so by the transfer identity g_j = E_j + βD_j + bD_{j−1} − αD_j = E_j + bD_{j−1} − ρD_j. Insert D_j = βD_{j−1} + E_{j−1} + d_{j−1}. ∎ (`code/runs_check.py`, part 3, tests (9.2) on K in exact fractions.)

### 9.4 The backward estimate

Fix δ = 6/5 and M ≥ 24, and put T_r = Mδ^r. A cut is **safe** if for every r ≥ 0 its ancestor at depth r has |G| ≤ T_r.

**Lemma 9.3.** (a) (law ν) ν(cut 0 is not safe) ≤ C Σ_{r≥0} ν(|G| > T_r/2), which tends to 0 as M → ∞. (b) (worst case) For any two safe cuts of one row, |E₀| ≤ CM, where E₀ is the error of their gap at slope β.

*Proof.* (a) The first failure at depth 0 has probability ν(|G| > T₀). Let r ≥ 1. The depth-s ancestor of a cut of row r lies in row r − s; so for 1 ≤ j < r, row j holds the ancestor at depth r − j < r. Apply (9.1) with j = r to the indicator of "first failure at depth r", and sum over the input cuts x = 0, …, T−1 by (T3) (**change of law**: output sites to their depth-r ancestors, the input cuts). Then Tβ^r·ν(first failure at depth r) is the expected number of cuts y ∈ [0, Y_r(T)) of row r that first fail at depth r; the depth-r ancestor of such a y is its input cut x. Split [0,T) into blocks of h = ⌊T_r/12⌋ ≥ 2 input cuts (T a multiple of h).
1. If a block contributes, one of its input cuts has |G| > T_r. As G changes by less than 3 per step, all h cuts of the block have |G| > T_r − 3h ≥ T_r/2. So the expected number of contributing blocks is at most Tν(|G| > T_r/2)/h.
2. Take two first-failing outputs y < y′ over one block, and follow their ancestors forward from row 0. Then D₀ ≤ h and |E₀| ≤ D₀ ≤ h. In row j, 1 ≤ j < r, both ancestors have not failed, so |g_j| ≤ 2T_{r−j} ≤ 2T_r. By (9.2), |E_j| ≤ h + (2T_r + 0.67)/0.33 ≤ CT_r for j < r, and summing D_{j+1} = βD_j + E_j + d_j gives D_r ≤ Cβ^rT_r. No bound on g_r is needed.
3. So a contributing block has at most Cβ^rT_r + 1 ≤ Cβ^rh first-failing outputs, as h ≥ T_r/24. Dividing by Tβ^r gives ν(first failure at depth r) ≤ Cν(|G| > T_r/2).
Sum over r. The number of r ≥ 0 with Mδ^r < 2|G| is 0 unless 2|G| > M, and then at most 1 + log(2|G|/M)/log δ; this is integrable by the logarithmic moment of G and tends to 0 pointwise as M → ∞, so the sum tends to 0 by dominated convergence.

(b) Follow the two cuts back r rows and iterate (9.2) forward from their ancestors. The ancestor gap at depth r is at most D₀, so the initial term is at most |ρ|^rD₀. The other terms are at most Σ_{s≥0}|ρ|^s(2Mδ^s + 1), which is at most CM as |ρ|δ < 0.81. Let r → ∞. ∎

A plain union bound over the ancestors would fail here: by (9.1) the mass of "the depth-r ancestor is bad" is 𝔼[β^{−r}Y_r(1); input cut bad], and only Y_r(1) ≤ 2^r is known pointwise, a loss of (2/β)^r. Testing the *first* failure makes the length above a block comparable to β^rT_r. In words, (b) says: on a set of cuts of ν-mass close to 1, the letter walk is within CM of the line of slope β, without a logarithmic moment for this distance (that would cost a second logarithm).

### 9.5 Forward control and good starts

Fix M so that ν(cut 0 not safe) < 1/64. Follow exact images from an input cut x, put H_j(x) = G(σ^{Y_j(x)}W_j) and A_j(x) = Σ_{i=1}^{j} β^{−i}|H_i(x)|, A₀ = 0. For safe x, x′ (as cuts of row 0) with A_{j−1}(x), A_{j−1}(x′) ≤ B, B ≥ M,

  (9.3) |β^{−j}D_j − D₀| ≤ CB.

Indeed the left side is at most S = Σ_{i<j}β^{−i−1}|E_i|, and by (9.2) with d = 0, S ≤ (|E₀| + A_{j−1}(x) + A_{j−1}(x′))/(β − |ρ|) with β − |ρ| > 0.83; use Lemma 9.3(b).

**Lemma 9.4 (stopping; law: start x uniform in [0,T), then T → ∞).** Pr(cut 0 is safe and A_∞(0) > B) ≤ C/√B + C Σ_{j≥1} ν(|G| > √B β^{j/2}/2), which tends to 0 as B → ∞ for fixed M.

*Proof.* As Lemma 5.1, with these changes. Count only safe x ∈ [0,T), and in U_j only those with A_{j−1}(x) ≤ B; charge c_j(x) = min(B, β^{−j}|H_j(x)|) for j ≥ 1. Each safe start with A_J > B pays at least B before or at its first passage. Charges at most √Bβ^{−j/2} sum to at most CT√B. For a larger charge, with q = β^jc_j(x), use the integer sites within q/6 of Y_j(x): there are at least q/6 of them, and there |G| ≥ q − 3q/6 = q/2 > √Bβ^{j/2}/2. If a site is used by x and x′, then |Y_j(x) − Y_j(x′)| ≤ Bβ^j/3, and (9.3) gives |x − x′| ≤ CB; so each site is used at most CB times. Only O(Bβ^j + 1) sites lie outside [0, Y_j(T)). Use (9.1) (in the form (5.1)) over the T input cuts, divide by BT, let T → ∞ with J fixed, then J → ∞. ∎

Take B ≥ M so that this probability is below 1/64. Call a start x **good** if x and x + 3m are both safe and have A_∞ ≤ B. By stationarity Pr(x good) ≥ 1 − 4/64 = 15/16. Let ℓ_j(x) = Y_j(x+3m) − Y_j(x) and w_j(x) the word of W_j on (Y_j(x), Y_j(x+3m)]. For m large (depending on B), (9.3) gives (3m − CB)β^j ≤ ℓ_j(x) ≤ (3m + CB)β^j, in particular ℓ_j(x) ≥ 2mβ^j, which is (5.5). Also |E_i| ≤ CBβ^{i+1} along the images, so |ℓ_{j+2}/ℓ_{j+1} − β| ≤ CB/m. If β ≠ 3/2, increase m until this is below |β − 3/2|. Then w_{j+1}(x) is the only expansion of w_j(x) whose mean is that close to β (Lemma 3.1), so there is one partially defined map Ψ on words with w_{j+1}(x) = Ψ(w_j(x)) for all good starts and all j ≥ 0, as in "the word fixes the phase" of Section 5.6.

*Order of choices.* Fix M, then B ≥ M, then ε and ξ, then the cylinder function g of width c (Lemma 5.3), then m ≥ m₀(B, c, |β − 3/2|), then I, then T.

### 9.6 Coding, and the end of the proof

Lemmas 5.2 and 5.3 hold for the present towers with H := G, h_j := H_j and "good" as in Section 9.5: their proofs use (5.1), (5.5) and the transfer identity. In the estimate of Lemma 5.2 the accumulated increments are now Σ_{i≤u}(w(i) + b[w(i) ≠ w(i+1)] − α), which need the letter w(u+1); it lies inside w for u in the middle half. The constant 24 of Lemma 5.2 may be replaced by 12, because (9.1) is an equality, but this is not needed. Good starts have probability at least 15/16, so Markov's inequality with 1/8 still leaves at least 3T/4 good starts with codes (z_1, …, z_I) for H_1, …, H_I in a set of at most 2^{ξI} vectors.

In that outcome split these starts further by the word w₀ (at most 2^{3m} values) and by bins of width ε for Y₁(x) − βx. By Lemma 9.3(b), for two good starts these values differ by |E₀| ≤ CM, so at most CM/ε + 2 bins are used, a number independent of I and T. Within a class, |E₀| ≤ ε and |g_j| = |H_j(x′) − H_j(x)| ≤ ε whenever w_j(x) = w_j(x′), by (5.6).

*β = 3/2* (Section 5.5, changed). Take ε < 1/2 and ξ < 1. Here 2E_j = 2D_{j+1} − 3D_j is an integer. Within a class, |E₀| ≤ ε forces E₀ = 0, so D₀ is even and the cuts x, x′ have the same parity; equal words with equal parity have equal images, so w₁(x) = w₁(x′). Inductively, if E_{j−1} = 0 and w_j(x) = w_j(x′), then (9.2) gives |E_j| = |g_j| ≤ ε, so E_j = 0, D_j is even and w_{j+1}(x) = w_{j+1}(x′). The real number b does no harm, because E_j, not g_j, is half-integral. So D_I = (3/2)^I D₀ and 2^I divides x′ − x. Each class has at most T2^{−I} + 1 members, and 3T/4 ≤ 2^{3m}(CM/ε + 2)2^{ξI}(T2^{−I} + 1); choose I large, then T large. Contradiction.

*β ≠ 3/2* (Section 5.6, changed). The phase rule Ψ forces w_j(x) = w_j(x′) for all j within a class. By (9.2) with d = 0, |D_{j+1} − βD_j| = |E_j| ≤ ε/(1 − |ρ|) for j ≤ I. Take ε = 1/160, so that this is at most 1/50 (as |ρ| ≤ 1/1.499), and ξ = 1/10. Then Step A of Section 5.6 applies word for word (there |D_{j+1} − βD_j| ≤ 1/50 is all that is used; the number of classes has the extra factor CM/ε + 2, independent of I and T), and shows that β is an algebraic integer. For Step B take, as there, fixed starts x < x′ and an event Ω* of positive probability on which both are good, w₀(x) = w₀(x′) and W₀ is a fixed word on (x, x′+3m]. On Ω* all D_j, hence all E_j and g_j = E_j − ρE_{j−1}, are fixed numbers. With cylinder approximations g_i of G and Lemma 5.2 as there, Pr(Ω*, |g_j| > 2/i) ≤ 48/i with i → ∞ as j → ∞, so g_j → 0; as |ρ| < 1, E_j → 0, that is D_{j+1} − βD_j → 0. The rest of Step B is unchanged: β is a Pisot number, which Lemma 3.2 excludes. β is not an integer, so the degree-one case does not arise. ∎

*Imports.* [Ch] enters through Lemma 6.3 in Section 9.2, to put the limit slope into [1.499, 1.501] and to invert g_b; the Pisot list only in the case β ≠ 3/2.

**Remark 9.5 (central slopes, no import).** Hold the slope at a = g_b(3/2) = 3/2 + 2b/3 for every N instead of fitting it. For the word counts this is 1/6 for the eight words other than 12 and 21, and 1/3 for these two; for J it is 2/3. Then V_X → ∞, uniformly in |b| ≤ 1, without [Ch] and without the Pisot list. Indeed â is now constant, and we put β̂ = 3/2. The identity for e_t with t = 3/2 has |b/t| ≤ 2/3; apply it at n, J(n), …, J^{k−1}(n), with the trivial bound |e_{3/2}(s)| ≤ s/2 for the last term, which is then at most (2/3)^k·n/2. So f(n)/n → g_b(3/2) in probability gives P(n)/n → 3/2 in probability, without Lemma 6.3 and without inverting g_b. Hence only the case β = 3/2 occurs, where |ρ| ≤ 2/3, |ρ|δ ≤ 0.8 and β − |ρ| ≥ 5/6. For J the residual at a = 2/3 is (2/3)|l − 3t/2|, so the reduction of Section 9.1 lands at the slope 3/2 of Theorem B(ii), which needs no import. (The remark is due to the referee of this section.)

**Remark 9.6 (referee's remark).** The proof works for |b| ≤ b₀ with any fixed b₀ < 1.499 (take 1 < δ < 1.499/b₀, a shorter block in Lemma 9.3, and a smaller interval for the inverse of g_b). It stops at |b| = β, where (9.2) no longer contracts. Words of length at most 3 need only |b| ≤ 1.

*What Theorem C4 does not give.* No rate, no statement at every large N, nothing at a typical cut: the averages may come from rare large increments. It allows a biased or nonexistent density of 2s with growing fluctuations.

## 10. The double pairs 1122 and 2211: proofs of Theorems D1, D2 and Corollary D3 (added in version 3)

A copy of 1122 or 2211 is a run of length 2 followed by a run of length 2. The two counts together behave like the word counts of Section 9; each one alone sees the parity of the index of a run, and this is where the argument stops (Section 10.7).

### 10.1 Exact reduction

**Lemma 10.1.** Put u(j) = P(j) − 3j/2.
- (a) C_1122(n) = F_1(J(n)) and C_2211(n) = F_0(J(n)) for all n. In particular C_1122(P(j)) = F_1(j) and C_2211(P(j)) = F_0(j).
- (b) F_1(j) + F_0(j) = P(j) − j − J(j)/2 + r with |r| ≤ 1/2.
- (c) If j = P(m), then F_1(j) − F_0(j) = Σ_{r≤m, r even, k_r = 2} (−1)^{P(r−1)}: an alternating sum on the derivative.
- (d) For every real a, F_1 − F_0 = 2(F_1 − aP) − (1−2a)P + j + J/2 + O(1) = −2(F_0 − aP) + (1−2a)P − j − J/2 + O(1). At a = 1/18:

  F_1(j) − F_0(j) = 2(F_1(j) − P(j)/18) − (8/9)u(j) − (1/3)u(J(j)) + O(1).

*Proof.* (a) As 111 and 222 do not occur, a copy of 1122 consists of runs i, i+1 of K with i odd and k_i = k_{i+1} = 2. It lies in the prefix of length n iff run i+1 is complete, i+1 ≤ J(n). For 2211, i is even. (b) A 22 in k₁…k_j is a run of 2s seen with length 2. So F_1 + F_0 = (number of 2s) − (number of runs of 2s met) = P(j) − j − ⌊R′/2⌋, with R′ ∈ {J(j), J(j)+1} the number of runs met, and ⌊R′/2⌋ − J(j)/2 ∈ {0, ±1/2}. (c) The 22 at i is run r of K with r even, k_r = 2, i = P(r−1)+1; its sign is (−1)^{i+1} = (−1)^{P(r−1)}. (d) F_1 − F_0 = 2F_1 − (F_1 + F_0), and (b). For a = 1/18 insert P(j) = 3j/2 + u(j) and j = P(J(j)) + O(1) = 3J/2 + u(J) + O(1), so J/2 = (j − u(J))/3 + O(1); the coefficient of j is −4/3 + 1 + 1/3 = 0. ∎

(`code/pairs_check.py`, part 1: (a)–(c) hold exactly on 3·10⁶ letters; the O(1) in (d) lies in [−1/2, 1/6].)

### 10.2 Reduction to run cuts

For real a put Q_a = F_c − aP (one word, c = 1 for 1122, c = 0 for 2211), or Q_a = F_1 + F_0 − aP (Theorem D1). Let u′_M(L) = inf_a (ML)^{−1} Σ_{j≤M, t≤L} log(2 + |Q_a(j+t) − Q_a(j)|) and V′_X(L) = (1/H_X)Σ_{M≤X} u′_M(L)/M. In U_N keep only the pairs i = P(j), l = P(j+t) − P(j) with j ≤ ⌊N/2⌋, t ≤ ⌊L/2⌋. They are distinct and in range, and by Lemma 10.1(a) the residual is exactly Q_a(j+t) − Q_a(j). For N, L ≥ 2 this costs a factor at most 9, and keeping N = 2M gives

  V_X(C_w, L) ≥ (H_{⌊X/2⌋}/(18H_X))·V′_{⌊X/2⌋}(⌊L/2⌋).

(**Change of law**: from letter cuts to run indices.) So it is enough to study V′. The infimum may be taken over a ∈ [0,1]: with ΔF ≥ 0 and ΔF ≤ t ≤ ΔP, replacing a < 0 by 0, or a > 1 by 1, does not increase |ΔF − aΔP|. The log laws on [1,⌊X/2⌋] and on [1,X] are at total variation distance tending to 0, so they have the same limits.

### 10.3 The limit tower

Suppose V′_{X_k}(L_k) ≤ C₀ with X_k, L_k → ∞. For M ≤ X_k let a_M ∈ [0,1] have cost at most u′_M(L_k) + 1. **Law:** M log-distributed on [1,X_k]; given M, i uniform on [1,M]; t uniform on [1,L_k]. The marginal of i is within O(1/H_{X_k}) of the log law.

*Slopes.* As in Section 5.7.1, with increments of Q_a in place of those of P − bn: choose R_k → ∞ with exp(8R_k³) ≤ √L_k and call M good if its cost is at most R_k. If M ≤ M′ ≤ R_k²M are good, then on [1,M]×[1,L_k] each residual exceeds exp(8R_k³) with probability at most 1/8, so some t ≥ L_k/2 gives |a_M − a_{M′}|·L_k/2 ≤ |a_M − a_{M′}|ΔP ≤ 2√L_k. Let â(i) be the slope at the least good M ≥ i. Then, in probability, â(i) − a_M → 0, and â(P^m(i)+d) − â(i) → 0 for fixed m, d ((5.7)–(5.9); **change of law** i → P^m(i)+d, injective, factor 2^m + d).

*Variables.* For m ≥ 0: W_m(r) = k_{P^m(i)+r}; ε_m = P^m(i) mod 2; ω_m = (W_m, ε_m); Y_m(x) = P^m(i+x) − P^m(i); ϱ_m = P^m(i)/i ∈ [1, 2^m]; the slope â(i); and Z = Q(i) − Q(i+t), Q = Q_{a_M}. All are tight, since 𝔼 log(2+|Z|) ≤ C₀ + 1. Take a subsequential limit in law; a denotes the limit slope, and ω₀ has a K-law ν̃. Then:

**(L1)** The law of (a, (ω_m, ϱ_m)_m) is invariant under S: ω_m ↦ σ̃^{Y_m(1)}ω_m, with ϱ_m and a fixed (this is i → i+1).

**(L2)** W_{m+1} is the expansion of W_m: the r-th letter of W_m gives a run of W_{m+1} of length W_m(r), of letter 1 iff ε_m + r is odd. Conversely, from a row W read the run containing site 1. Let r(W) ∈ {0,1} be the number of its letters at sites ≤ 0, and let π(W) = (W′,ε′): W′ is the sequence of run lengths, the run containing site 1 having index 1, and ε′ = 0 iff W(1) = 1. Then π(σ^rW_{m+1}) = ω_m and r(σ^rW_{m+1}) = r for 0 ≤ r < W_m(1). **π and r are functions of the letters alone.**

**(L3) Transport** (**change of law**: input cuts → output sites, with the exact weight 1/ϱ_m; no growth rate is assumed). For Borel Φ ≥ 0 on towers and m ≥ 0,

  𝔼[ϱ_m^{−1} Σ_{0≤r<Y_m(1)} Φ(T^{(m,r)})] = 𝔼 Φ(T),

where T is the tower and T^{(m,r)} is the tower based at row m, offset r (rows ω_m, ω_{m+1}, … shifted to the images of r, ratios ϱ_{m+n}/ϱ_m, the same a).
*Proof.* Let Φ be bounded, continuous, and depend on finitely many coordinates. In the prelimit the left side is Σ_i (1/(iH))(i/P^m(i)) Σ_{P^m(i)≤y<P^m(i+1)} Φ(tower at y) + o(1). Here â(y) − â(i) → 0 and P^n(y)/y − P^{m+n}(i)/P^m(i) → 0 for each of the at most 2^m offsets. Replacing 1/P^m(i) by 1/y costs Σ_y O(2^m/y²)/H = o(1). The intervals partition [1, P^m(X_k+1)), as P(1) = 1, and the part above X_k has log mass O(m)/H. The rest is 𝔼Φ(tower at a log-distributed y). Then a monotone class argument. ∎

So a property of a tower that holds a.s. holds a.s. for all T^{(m,r)} (take Φ the indicator of its failure).

**(L4) Cocycle.** Let g_a(W,ε) = [ε = c][W(0)W(1) = 22] − aW(1) for one word, and g_a(W,ε) = [W(0)W(1) = 22] − aW(1) for Theorem D1. Replacing (i,t) by (i+1,t−1) at fixed M costs 1/M + 1/L_k in total variation and changes Z into Z + g_a(ω₀) in the limit. So (a,ω,z) ↦ (a, σ̃ω, z + g_a(ω)) preserves the law of (a, ω₀, Z). Let G be the lower median of Z given (a, ω₀). As σ̃ is invertible,

  G(a, σ̃ω) − G(a, ω) = g_a(ω),  𝔼 log(2+|G|) ≤ 2𝔼 log(2+|Z|) < ∞.

**(L5) The slope is a function of ω₀.** Write G(σ̃ⁿω) − G(ω) = f_n(ω) − aS_n(ω), with S_n = W(1)+…+W(n) ≥ n and f_n the number of counted pairs. By stationarity G(σ̃ⁿω)/n → 0 in probability. By Birkhoff's theorem (for the stationary limit law, not for K) f_n/n and S_n/n converge a.e. So a = 𝐚(ω₀) a.s., where 𝐚(ω) = lim f_n/S_n is Borel and σ̃-invariant.
*Range.* One word: consecutive counted pairs start at i < i′ of equal parity. As 222 does not occur, i′ ≥ i+4; if i′ = i+4 the letters are 2211, of sum 6, and if i′ ≥ i+6 the sum is at least 2+2+4. So 𝐚 ≤ 1/6. By [DZ, (7.1)] in row 1, pairs of each parity recur in row 0 with bounded gaps, so 𝐚 > 0. (`code/pairs_check.py`, part 3, rechecks a form of (7.1) without tags: the graphs of words avoiding 1122, or 2211, become empty after five pullbacks.) For Theorem D1 consecutive pairs satisfy i′ ≥ i+3 with sum at least 5, so 𝐚 ≤ 1/5. (In K the least gap for one word is 6, with letter sum 9; `code/pairs_check.py`, part 2.)

**(L6) The slope does not see the parity.** The slope of T^{(m,r)} is a. So by (L3) and (L5), 𝐚(σ̃^rω_m) = a a.s. for all m, r. With m = 1: 𝐚(σ̃^rω₁) = a = 𝐚(ω₀) = 𝐚(π(σ^rW₁)). By (L3) with m = 1 this says 𝐚(ω) = 𝐚(π(W)) for ν̃-a.e. ω = (W,ε). The right side depends on W only. So **𝐚(W,ε) = α(W)** ν̃-a.e., with α Borel and σ-invariant. (The parity of the bottom row is absent from the right side, so there is no circle; the step needs one slope for two consecutive rows, which is where K = its own run-length sequence enters.)

Below, G(ω) means G(𝐚(ω), ω).

### 10.4 Proof of Theorem D2 (i) and (iii)

Put γ(ω) = e(G(ω)). The indicator in g_a is an integer, so γ(σ̃ω) = e(−αW(1))γ(ω) ν̃-a.e. By (L3) with m = 1, π(W) avoids any given ν̃-null set for ν-a.e. W, so

  F(W) = γ(π(W))·e(−α(W)r(W))

is defined ν-a.e. (α is the same for W and its parent, by (L6)). If site 2 is in the run of site 1, then π(σW) = π(W), r increases by 1 and F(σW) = e(−α)F(W). Otherwise the run of site 1 has length r(W)+1 = W′(1), where π(W) = (W′,ε′), and π(σW) = σ̃π(W), r(σW) = 0. So F(σW) = γ(σ̃π(W)) = e(−αW′(1))γ(π(W)) = e(−α(r+1))γ(π(W)) = e(−α)F(W). This proves (i); e(−α) ≠ 1 since 0 < α ≤ 1/6. If the slopes are prescribed as a constant, then a is that constant.

(iii) Let S = {α = p/q₀}, q₀ even, p odd. Then s₀ = F^{q₀/2} satisfies s₀∘σ = e(−p/2)s₀ = −s₀. s₀² is invariant; let h be its principal square root, an invariant function. Then s = s₀/h = ±1 and s∘σ = −s. So S is locked. Next, α is constant along towers, so in a tower with ω₀ ∈ S the row W₁ is also in S, and s(W₁) is defined a.s. Put κ(ω₀) := s(W₁), read at cut 0. W₁ is determined by ω₀ up to its indexing, and cut 0 is the boundary before the run of W₀(1), so κ is a function of ω₀, and κ(σ̃ω) = (−1)^{W(1)}κ(ω). On S the function ι(W,ε) = s(W)(−1)^ε is σ̃-invariant. Let q_±(W) be the conditional probabilities of ι = ±1 given W; they are σ-invariant. So choosing the value ι = +1 where q_+ > 0 and −1 elsewhere is an invariant choice of ε = ε(W) with ε(σW) = 1 − ε(W), and s′(W) = κ(W, ε(W)) satisfies s′(σW) = (−1)^{W(1)}s′(W). With −1 and (−1)^{W(1)} coboundaries, so is their product, and almost every ergodic component of ν in S has type T. ∎

Parts (i) and (iii) use neither [Ch], nor Lemma 3.2, nor Proposition 9.2; (i) uses [DZ] only for α > 0.

### 10.5 No tower with a cocycle of the letters alone

**Proposition 10.2 (given [Ch] and [DP], [HM]).** Consider a tower limit as in Section 10.3. There is no pair of a σ-invariant κ : X₀ → [0, 1/5], constant along a.e. tower (κ(W_m) = κ(W₀) = k(a), with k continuous), and a Borel Σ : X₀ → ℝ with ∫ log(2+|Σ|) dν < ∞ and

  (10.1) Σ(σW) − Σ(W) = [W(0)W(1) = 22] − κ(W)W(1)  ν-a.e.

*Proof.* *Step 1, letter means.* Let μ(W) = lim S_n/n (it exists ν-a.e. by Birkhoff's theorem for ν). In row m+1 the density of 2s is μ(W_{m+1}) − 1, the density of runs is 1/μ(W_m), half of them runs of 2s, so the density of 22 is μ(W_{m+1}) − 1 − 1/(2μ(W_m)). By (10.1) it equals κμ(W_{m+1}). So μ(W_{m+1}) = T_κ(μ(W_m)) with T_κ(t) = (1 + 1/(2t))/(1−κ). T_κ maps [1,2] into itself with |T_κ′| ≤ 5/8 for 0 ≤ κ ≤ 1/5. Let β(κ) be its fixed point. Then |μ(W_m) − β(κ)| ≤ (5/8)^m a.s. (L3) with Φ = 1{|μ(W₀) − β(κ)| > η} and m large gives μ = β(κ) ν-a.e. The right half of row W₂₂ from cut 0 has run-length lists W₂₁, …, W₀ from cut 0, since cut 0 is a run boundary in rows 1 to 22; so it is 22-feasible. By (L3) and the shift invariance of μ, μ(W₂₂) = β a.s. So [Ch] gives β ∈ [1.49916, 1.50084].

*Step 2, ϱ_m = β^m.* For fixed h, P(M)/M is within 2h/M of the mean over i ≤ M of (P(i+h) − P(i))/h. In the limit 𝔼|S_h(W₀)/h − β(k(a))| → 0 as h → ∞, by the ergodic theorem for ν and Step 1. As a_M − â(i) → 0, Jensen's inequality given M shows P(M)/M − β(k(a_M)) → 0 in probability for log-distributed M; here h → ∞ after the limit in X, L. For good M, a_M = â(M). So ϱ₁ = β a.s., and by (L3) ϱ_{m+1}/ϱ_m = β for all m. (**Law:** M log-distributed, i uniform given M; then log-distributed cuts. No density of K is assumed.)

*Step 3, the cocycle of Section 9.* Put b = −1/(2(1−κ)) ∈ [−5/8, −1/2] and v(W) = ½[W(0) ≠ W(1)] − ½[W(0) = 2]. From [W(0)W(1) = 12] − [W(0)W(1) = 21] = [W(1) = 2] − [W(0) = 2],

  [W(0)W(1) = 22] = W(1) − 1 − ½[W(1) ≠ W(2)] + v(σW) − v(W).

So G_C = (Σ − v)/(1−κ) satisfies G_C(σW) − G_C(W) = W(1) + b[W(1) ≠ W(2)] − 1/(1−κ) and ∫ log(2+|G_C|) dν < ∞. The fixed-point equation of Step 1 reads β + b/β = 1/(1−κ), which is the relation α = β + b/β of Definition 9.1.

*Step 4.* Condition on a. By (L1), (L2), Step 2 and (L3) (tested also against functions of a) we have for a.e. a: a tower invariant under the input shift; rows without 111 and 222, each the expansion of the previous one with the parity of its cut; identity (9.1) with the factor β^j; the function G_C with |b| ≤ 1; and β ∈ [1.499, 1.501]. This is a (β,b)-tower in the sense of Definition 9.1, which Proposition 9.2 excludes. ∎

(The identity of Step 3 and the map T_κ are tested in `code/pairs_check.py`, part 2. In K, κ is close to 1/9 and |b|/β is about 0.375.)

### 10.6 Proofs of Theorem D1, Theorem D2 (ii) and Corollary D3

**Theorem D1.** If it fails, Sections 10.2 and 10.3 apply with Q_a = F_1 + F_0 − aP. Here g_a does not depend on ε, so take G as the median given (a, W₀). By (L5) and the first part of (L6), κ := 𝐚 is a function of W, constant along towers, in [0, 1/5], and k(a) = min(a, 1/5); this equals a almost surely in the limit, and the cut-off keeps β(k(a_M)) defined and continuous before the limit. Then Σ = G contradicts Proposition 10.2. The statement on the maximum follows from log(2+|x+y|) ≤ log(2+|x|) + log(2+|y|), as the sum of two slopes is an admissible slope for the sum. ∎

**Theorem D2 (ii).** Suppose |2q−1| ≤ 1 − 2δ ν-a.e., δ > 0. Then ν̃(ε = 0 | W) and ν̃(ε = 1 | W) are both at least δ. So for ν-a.e. W both (W,0) and (W,1) avoid the null sets of (L4)–(L6), and both have the same slope α(W), by (L6). Let Σ(W) = G(W,0) + G(W,1). As σ̃ exchanges the two parities and exactly one of them equals c,

  Σ(σW) − Σ(W) = g(W,0) + g(W,1) = [W(0)W(1) = 22] − 2α(W)W(1),

and ∫ log(2+|Σ|) dν ≤ δ^{−1} 𝔼 log(2+|G(ω₀)|) < ∞. The density of 22 per unit of letter sum is 2α, so 2α ≤ 1/5. With κ = 2α and k(a) = 2a (cut off at 1/5) this contradicts Proposition 10.2. So ess sup|2q−1| = 1. The set {|2q−1| > 0} is locked by sign(2q−1). ∎

**Corollary D3.** Part 1 is Theorem D2 (ii). Part 2: with a prescribed slope the slope part of Section 10.3 is empty, a = 1/18, and Theorem D2 (iii) holds ν-a.e.; neither [Ch], nor Lemma 3.2, nor [DZ] is used (α = 1/18 is given). ∎

### 10.7 Why the argument stops

**Proposition 10.3 (at slope 1/18 the phase is recovered, the length is not).** Let α = 1/18 in a tower, x < x′ two input cuts, D_j = Y_j(x′) − Y_j(x), O_j the number of counted pairs of row j in the gap, and h_j(x) = G(σ̃^{Y_j(x)}ω_j). If |h_j(x′) − h_j(x)| < 1/18, then D_{j+1} = 18·O_j. If this holds for j = 0, …, I−1 and D₀ is even, then the parities of the two cuts agree in rows 0, …, I, and for 1 ≤ j < I the letter error E_j = D_{j+1} − (3/2)D_j is a multiple of 9.

*Proof.* h_j(x′) − h_j(x) = O_j − D_{j+1}/18 ∈ (1/18)ℤ. So D_{j+1} = 18·O_j is even. If D_j = 18k and D_{j+1} = 18l, then E_j = 9(2l − 3k). ∎

In Sections 5.5 and 9.6 the same step gives E_j = 0, hence 2^I | D₀, and the count of starts ends the proof. Here equal codes give equal words and, if the parity of the first cut is also put in the class label (a factor 2), equal parities in all rows; but nothing bounds D₀ from below in terms of I. E_j is the missing term of Lemma 10.1(d): one needs E_j = 0, or an exponential lower bound for the gap D₀ of two cuts with equal parities in I rows. The second is a return-time question under a readable parity; the first is what the other word would give.

**Open hypothesis (S).** *For every K-law ν̃ there is δ > 0 with δ ≤ ν̃(ε = 0 | W) ≤ 1 − δ for ν-a.e. W.* By Corollary D3 it implies V_X(C_w, L) → ∞ for both words. For the slope held at 1/18 the weaker (S′) suffices: *no K-law ν is of type T on ν-almost every ergodic component*. We do not know whether (S) holds for K, or whether the conclusion could hold with (S) false. Theorem D4 weakens (S) to (S″) (Section 10A.4, added in version 4).

*Controls.* (1) The run list (2211)^∞: all its double pairs start at odd indices, its expansion is (112212)^∞, so C_1122 = n/6 + O(1), C_2211 = 0, and both fitted errors are bounded, as is their sum. Lemma 10.1(a), (b) hold with this list in place of K. The parity is readable from the list and only one phase occurs, as Theorem D2 (ii) demands, with slope α = 1/6, and e(−1/6) is an eigenvalue of the output, which has period 6. It is not one of the list, which has period 4; in a K-law the two rows have the same law. The line that fails is (L3): the output is not the list, so there is no single law for all rows, and Proposition 10.2 cannot start. (2) If the parity were an independent fair coin given the letters, q = 1/2 and Theorem D2 (ii) would exclude a failure; the obstruction concerns K's own choice of phase. (3) Sampled costs on K grow at similar rates for both words and their sum (`code/pairs_check.py`, part 4); this supports the open statement and proves nothing.

## 10A. Reversal, and a returning column: proofs of Theorems D4 and D5 (added in version 4)

Notation of Section 10.3. For W ∈ X₀ let μ(W) = lim (1/n)Σ_{r≤n}W(r) (it exists ν-a.e. and is σ-invariant), and μ_j = μ(W_j). For π(W) = (W′,ε′) we call W′ the derivative of W. R is the reversal about site 1, (RW)(i) = W(2−i), and R̃(W,ε) = (RW,ε). Since ν is σ-invariant, the choice of the centre does not change Rν. "Equivalent" means: with the same null sets.

### 10A.1 The change of scale

**Lemma 10.4.** If μ₁ = μ₀ a.s., then ϱ_j = μ₀^j a.s. for every j.

*Proof.* (L3) with m = 1 and Φ = μ(W₀) gives 𝔼μ₀ = 𝔼[W₀(1)μ₁/ϱ₁]. By (L1), μ₁ and ϱ₁ do not change under S. So W₀(1) may be replaced by its mean μ₀ along S, and 𝔼[μ₀²/ϱ₁] = 𝔼μ₀. Next, 𝔼ϱ₁ = 𝔼μ₀. (**Law:** i log-distributed on [1,X].) Before normalisation 𝔼ϱ₁ is Σ_{i≤X}P(i)/i² = Σ_{r≤X}k_r Σ_{i=r}^{X}1/i², and the inner sum is 1/r − 1/X + O(1/r²). So it differs from Σ_{r≤X}k_r/r by O(1), and division by H_X gives 𝔼W₀(1) = 𝔼μ₀ in the limit. Together 𝔼[(μ₀−ϱ₁)²/ϱ₁] = 0. By (L3), applied to the events {μ₁ ≠ μ₀} and {ϱ₁ ≠ μ(W₀)}, also μ_j = μ₀ and ϱ_{j+1}/ϱ_j = μ_j a.s. for all j. ∎

### 10A.2 Two equivalent laws give a cocycle of the letters alone

**Lemma 10.5.** Consider a tower limit for one word (Section 10.3), or its restriction to an event {W₀ ∈ A} that holds or fails in all rows and at all shifts at once, with A = RA. Suppose that ν and Rν are equivalent. Then there are a σ-invariant κ : X₀ → [0,1/5], constant along a.e. tower, and a Borel Σ : X₀ → ℝ with (10.1), and all rows have the mean letter β(κ), the fixed point of T_κ in Proposition 10.2. If the density of ν with respect to Rν lies between 1/C and C, then ∫log(2+|Σ|)dν < ∞.

*Proof.* A property that holds ν-a.e. now holds at RW for ν-a.e. W.

*The lifted laws.* By (L2) and (L3) with m = 1, the image π_*ν has the density 𝔼[W₀(1)/ϱ₁ | ω₀] ∈ [1/2, 2] with respect to ν̃. (**Change of law** with the exact weight.) The run of RW at site 1 is the reflected run of W at site 1, with the same letter. So π(W) = (W′,ε′) gives π(RW) = (RW′,ε′), and π_*(Rν) = R̃_*π_*ν. Hence ν̃ and R̃_*ν̃ are equivalent. Put B = σ̃R̃, that is B(W,ε) = ((W(1−i))_i, 1−ε). As ν̃ is σ̃-invariant, ν̃ and B_*ν̃ are equivalent, and a density in [1/C, C] below gives one in [1/(4C), 4C] here. (The parity must be compared one row up, where it is the letter of a run.)

*The reflected slope.* Put δ(W) = α(RW), with α from (L6). It is σ-invariant. By (L6), α(W) = α(W′) for ν-a.e. W. At RW this reads δ(W) = δ(W′), and by (L3) δ is constant along the tower.

*The sum.* By (L4) to (L6), G(σ̃ω) − G(ω) = [ε=c][W(0)W(1)=22] − α(W)W(1). Put G*(ω) = −G(Bσ̃^{−1}ω) − δ(W)W(0). As Bσ̃ = σ̃^{−1}B and Bσ̃^{−1} = σ̃B,

  G*(σ̃ω) − G*(ω) = G(σ̃Bω) − G(Bω) − δ(W)(W(1) − W(0)) = [ε≠c][W(0)W(1)=22] − δ(W)W(1).

So G + G* has the increment [W(0)W(1)=22] − κ(W)W(1) with κ = α + δ. It does not depend on ε. The conditional law of ε given σW is that of 1−ε given W. So the lower median Σ(W) of G + G* given W satisfies (10.1). If the densities are bounded, G* has a finite log moment like G, and so has Σ.

*Range and means.* By stationarity Σ(σⁿW)/n → 0 in probability. So κ is the number of 22 per unit of letter sum, and κ ∈ [0,1/5] as in (L5). Step 1 of Proposition 10.2 uses only (10.1), (L2), (L3) and that κ is constant along the tower; it uses neither the log moment nor the function k(a). It gives μ_j = β(κ) for all j. ∎

### 10A.3 Overlap of ν and Rν when neighbouring means agree

**Lemma 10.6.** Consider a tower as in Lemma 10.5, and suppose μ₁ = μ₀ = ϱ₁ a.s. Put ξ = (ν+Rν)/2 and p = dν/dξ. Then p(W′) = p(W) for ν-a.e. W, and p is constant along a.e. tower.

*Proof.* p is σ-invariant, 0 ≤ p ≤ 2, and p∘R = 2 − p. Let 𝒮 = {W(0) ≠ W(1)}: site 1 starts a run. For ζ = ν and ζ = Rν and bounded Borel F

  ∫ μ(W)1_𝒮(W)F(W′) dζ(W) = ∫ F dζ.  (10.2)

For ν take Φ = μ(W₀)1_𝒮(W₀)F(W₀′) in (L3), m = 1. Only the offset 0 starts a run, and the derivative of W₁ is W₀. So the left side is 𝔼[ϱ₁^{−1}μ₁F(W₀)] = ∫F dν. For Rν reflect about site 1: "starts a run" becomes "ends a run". Keep the last offset in place of the first, and use (RW)′ = R(W′).

By (L3) and reflection μ(W′) = μ(W) for both laws. The density of run starts in W is 1/μ(W′) = 1/μ(W). So dm = μ1_𝒮dξ is a probability, and ∫h dm = ∫h dξ for σ-invariant h. By (10.2) for ν and for ξ, ∫p(W)F(W′)dm = ∫F dν = ∫Fp dξ = ∫p(W′)F(W′)dm. With F = p, and as p is invariant, the integrals of p(W)², p(W)p(W′) and p(W′)² under m are all equal to ∫p²dξ. So p(W) = p(W′) for ξ-a.e. W ∈ 𝒮. All sites of a run give the same W′, and p is σ-invariant, so this holds ξ-a.e. By (L3) p(W_{j+1}) = p(W_j) a.s. ∎

### 10A.4 Proofs of Theorem D4 and of the criterion (S″)

*(ii)* Let μ₁ = μ₀ a.s. By Lemma 10.4, ϱ_j = μ₀^j. Suppose that ν and Rν are not mutually singular. Then for some η > 0 the set A = {η ≤ p ≤ 2−η} has positive ξ-mass, and ν(A) = ∫_A p dξ > 0. A is invariant under σ and R, and by Lemma 10.6 {W₀ ∈ A} = {W_j ∈ A} a.s. for all j. So the tower conditioned on this event still satisfies (L1)–(L3), and it keeps G with its log moment. On A the conditioned law and its reversal have the density ratio p/(2−p), which is bounded above and below. Lemma 10.5 gives Σ with (10.1), a finite log moment, and μ_j = β(κ), so ϱ_j = β(κ)^j. This replaces Step 2 of Proposition 10.2, the only step that needs κ = k(a). Condition on κ, which is fixed by S and constant along the tower. Steps 3 and 4 there then give a (β,b)-tower with b = −1/(2(1−κ)) for almost every value of κ, against Proposition 9.2. If the mean letter is ν-a.e. constant, then μ₁ = μ₀ by (L3).

*(i)* If ν and Rν were equivalent, Lemma 10.5 would give μ₁ = μ₀ a.s., and (ii) would make them mutually singular.

*The criterion.* If V_X(C_w,L) is bounded along a sequence, the K-law of Theorem D2 violates (S) by Theorem D2(ii), and its ν is not equivalent to Rν by (i). ∎

**The condition (S″).** *For every K-law ν̃, (S) holds, or ν is equivalent to Rν.* It is implied by (S). As a condition on a σ̃-invariant law it is strictly weaker: on the orbit of (1122)^∞ let ε be the parity of the phase; the parity is a function of the letters, so (S) fails, but the letter law equals its reversal. (This is not a K-law.) We do not know whether (S″) holds for K. That the set of factors of K is closed under reversal would not be enough: it need not fix a single K-law.

*Where the argument stops.* In a general tower the ratio ϱ₁ = P(i)/i need not be the mean letter of the row around i. So (ii) needs the hypothesis on the means, and a partial overlap of ν and Rν is not excluded without it. Proposition 10.7(b) says what a common part must look like if ϱ₁ is constant.

### 10A.5 The common part of ν and Rν

**Proposition 10.7.** Consider a tower limit of Section 10.3 for one word w with bounded cost, with ν, ξ and p as in Lemma 10.6. Let W^{(j)} be the j-th derivative of W.
- (a) Suppose that for every weak limit of the uniform laws on the cuts of [1,M], M → ∞, the mean letter is a.s. constant; the constant may depend on the limit. Then μ₁ = μ₀ = ϱ₁ a.s., and ν ⟂ Rν. The hypothesis holds if Σe_m² < ∞ for the numbers e_m of [OM, §1.2], by [OM, Theorem 2(a)]; this is not proved.
- (b) Suppose that ϱ₁ is a.s. a constant θ, for example that P(n)/n → θ along a set of n of logarithmic density one. Let A = {0 < p < 2} be the common part of ν and Rν. For ν-a.e. W ∈ A the words 1122 and 2211 have the same frequency α(W) in W, and all the rows W′, W″, … have the mean letter β(2α(W)) > θ. The probability that W₀, …, W_n all lie in A is ∫_A (θ/β(2α))ⁿ dν, so almost every tower leaves A.
- (c) In particular let the slope be held at 1/18 for every N, let the cost with this slope be bounded, and let θ ≥ 3/2 in (b). Then ν ⟂ Rν. This needs no import.

Parts (a) and (b) use Proposition 9.2 and so are computer-assisted.

*Proof.* (a) (**Law:** i uniform on [1,M].) Let the uniform laws on [1,M] tend to λ along a sequence, and let b(λ) be the constant mean. Then P(M)/M → b(λ). If cM ≤ M* ≤ M with a fixed c > 0, a limit λ* of the uniform laws on [1,M*] satisfies λ* ≤ λ/c. (**Change of law**, factor 1/c.) So its mean letter is a.s. b(λ), and P(M*)/M* → b(λ). By compactness P(M*)/M* − P(M)/M → 0 uniformly in such M*. For M inside [1,P(M)], P(M) ≤ 2M, this gives P²(M)/P(M) − P(M)/M → 0. For i uniform on [1,M] it gives P(i)/i − P(M)/M → 0 in probability. In the tower limit pass to a subsequence along which the random uniform law on [1,M] converges in law, jointly with the tower, to a random λ. Given λ, W₀ has the law λ. So μ₀ = b(λ) = ϱ₁. Given M, the law of W₁ is at most 2 times the uniform law on [1,P(M)], since i ↦ P(i) is injective. So μ₁ = lim P²(M)/P(M) = b(λ). Now use Theorem D4(ii).

(b) By (L3) ϱ_j = θ^j. Let δ(W) = α(RW) and κ = α + δ. On A the laws ν and Rν are equivalent.

*Ancestors.* W ↦ W′ takes the restrictions of ν and Rν to A to equivalent laws, each absolutely continuous with respect to ν and Rν. So W ∈ A implies W′ ∈ A. By (L6), applied to W and to RW, α, δ and κ are the same for W and W′. Here α(W) and δ(W) are the numbers of w and of w^R in W per letter of W, and κ ≤ 1/5 as in (L5). Counting pairs in W by the places of 22 in W′ gives μ(W′) = T_κ(μ(W″)). Repeat this for W′, W″, …: since T_κ is a contraction, μ(W^{(j)}) = β(κ) for all j ≥ 1. Put β = β(κ(W)). (Nothing is claimed for μ(W) itself.)

*Loss.* Let I be a Borel set. If W₁ ∈ A, then W₀ ∈ A with the same β, and μ₀ = β. By (L3) and (L1), ν(A, β∈I) = 𝔼[β/θ; W₁ ∈ A, β∈I]. So β ≥ θ a.e. on A. On F = A ∩ {β = θ} nothing is lost: the events W₀ ∈ F and W₁ ∈ F agree a.s. By (L3) the same holds for all rows. So if ν(F) > 0, the tower conditioned on F satisfies (L1)–(L3), and F = RF. As W₀ = W₁′ and W₁ = W₂′ with W₁, W₂ ∈ F, also μ₁ = μ₀ = β = θ = ϱ₁. Lemma 10.6 and the proof of Theorem D4(ii) apply and give a contradiction. So β > θ on A. In the same way, with m = n in (L3) and the test function (θ/β)ⁿ, Pr(W_n ∈ A) = ∫_A (θ/β)ⁿ dν, and W_n ∈ A implies W_j ∈ A for j < n.

*Equal frequencies.* Let B = A ∩ {α ≠ δ} and W₀ = y ∈ B. In the tower of ν the row W₁ is an expansion of y in which w has the frequency α(y). In the reflected tower it is an expansion in which the reversed word w^R has the frequency δ(y). The two expansions of y are exchanged by 1 ↔ 2, and so are w and w^R. If the two towers used different expansions, α(y) = δ(y) would follow. So both use the same one. By (L3) and its reflection, the rows over y ∈ B then have the same null sets under ν and Rν. So W₁ ∈ A, and W₁ ∈ B. So nothing is lost on B, and β = θ there. This contradicts β > θ unless ν(B) = 0.

(c) Here α = δ = 1/18 on A, so β = 3/2 ≤ θ, and (b) gives ν(A) = 0. For θ > 3/2 the formula for the loss is enough. For θ = 3/2 only the case β = 3/2 of Proposition 9.2 is used. ∎

### 10A.6 Proof of Theorem D5

Let M ≥ 3 be a cut with the column of cut 2, and put k⁺ = k₃k₄k₅…. By [TP, Proposition D1(a)] there is an integer A such that for every n ≥ 1 the reversal of the first n letters of k⁺ stands inside k₁…k_{An}. Let w be one of the two words. The other one is its reversal w^R. Put D = 3A+5 and h = ⌊L/2⌋, L ≥ 2.

*Reflection.* Let 1 ≤ t ≤ l ≤ min(N,h) and 1 ≤ i ≤ N. Moving (i,i+t] two sites to the right changes C_{w^R}(i+t) − C_{w^R}(i) by O(1). The new interval consists of the sites i+1, …, i+t of k⁺, inside its first 2N+1 letters. In the reversed copy of these letters it becomes K(j,j+t] with j ≥ 1 and j+t ≤ A(2N+1) ≤ DN. So

  C_{w^R}(i+t) − C_{w^R}(i) = C_w(j+t) − C_w(j) + O(1),

and for fixed t different i give different j.

*The far end.* For a slope a let e(j,t) = C_w(j+t) − C_w(j) − at. Then e(j,t) = e(j,t+u) − e(j+t,u) for 1 ≤ u ≤ h. Fix t, and average over N different starts j with j+t ≤ DN and over u. The pairs (j,t+u), and also the pairs (j+t,u), are different and lie in [1,DN]×[1,L]. As log(2+|x−y|) ≤ log(2+|x|) + log(2+|y|) and L/h ≤ 3, the mean of log(2+|e(j,t)|) is at most 6D times the mean of log(2+|e|) over this box. (**Change of law**: uniform on [1,N] to uniform on [1,DN], factor D.) Use this for the starts i and for the starts j, take the slope 2a for the sum of the two counts, and then the infimum over a:

  U_N(C_1122 + C_2211, l) ≤ O(1) + 12D·U_{DN}(C_w, L).  (10.3)

*Summation over N.* Put Y = ⌊X/D⌋ and l = min(h, ⌊exp((log Y)^{1/3})⌋). For N < l the slope 0 gives U_N ≤ log(2+l), and these N contribute O(log²(2+l)/H_Y) = o(1) to V_Y. For l ≤ N ≤ Y use (10.3) and 1/N = D/(DN). The numbers DN ≤ X are different, so

  V_Y(C_1122 + C_2211, l) ≤ O(1) + 12D²(H_X/H_Y)·V_X(C_w, L).

As min(X,L) → ∞, Y and l tend to infinity and H_X/H_Y → 1. By Theorem D1 the left side tends to infinity. ∎

The constants depend on the cut M. The proof uses nothing else about it: reversed copies of all beginnings of k⁺ at linear distance are enough. That the factors of K are closed under reversal, without a bound for the distance, is not enough for this proof. We made no outside search for Theorems D4 and D5.

(`code/reversal_check.py` tests on K the identities of Lemma 10.5, the estimate for 𝔼ϱ₁ in Lemma 10.4 and the two counting steps before (10.3).)

## 11. Scope

**Where K and {1,2} enter.** For the self-reading word over {1,3} the argument of Section 4.4 ends, correctly, with a Pisot slope 2.2055…, and Lemma 3.2 is the step that fails; the same holds for Section 8.3 and for Section 9 (there P + bJ and J also have bounded error about that slope; `code/runs_check.py`, part 4). If runs 22 are written 21, the two expansions no longer have letter sums adding to 3ℓ, and Lemma 3.1 fails. Without self-reading, unbounded error for P does not give it for C_w: repeat the blocks 221 and 2211, constant on bands 4^k ≤ i < 4^{k+1} of block indices i and alternating with k. Then C_121 ≡ 0, while P has slopes 5/3 and 3/2 on alternate bands. What fails is Lemma 6.2. In Section 10, K being its own run-length sequence gives one law for all rows ((L3)) and one slope for all rows ((L6)); without it the slope could depend on the parity.

**What the results give, and do not give, for the density of 2s.**
- *Nothing about the density.* No result here concerns the existence or the value of the density of 2s, or of any word. A biased K with growing errors is not excluded by any of them: Theorems A, A*, B, C1–C4 and D1 bound fluctuations about fitted lines, and say nothing about the fitted slope. [Ch] is an input, used to localise limiting slopes, and is not improved.
- *Theorem A* in particular* is a statement about local excursions with explicit constants; it is equally true of sequences with a wrong density and growing fluctuations.
- *Theorem D2 and Corollary D3* (added in version 3). A bounded cost for one of the words 1122, 2211 would give nothing for Keane's question or for Dekking's conjecture. But the sufficient hypothesis of Corollary D3.1, that no K-law has locked mass, is itself of Keane type: it implies mean letter 3/2 on almost every ergodic component of every K-law, and P(M)/M → 3/2 along a set of M of logarithmic density one, so logarithmic density 1/2 for both letters. (Proof, due to the referee of Section 10 and checked by a second reader: L(W) = lim (1/n)Σ_{r≤n}(−1)^r W(r) satisfies L∘σ = −L, so sign(L) locks the set {L ≠ 0}. If there is no locked mass, L = 0, so 1s and 2s balance in the expansion W₁, whose mean letter is 3/2; by (L3) the same holds ν-a.e. The argument of Step 2 of Proposition 10.2, with 3/2 in place of β(k(a)), gives the statement on P(M)/M.) The converse is not claimed. The weaker hypotheses (S) and (S′) of Section 10.7 are not known to imply this. Positive mass of type-0 components (those with no eigenvalue −1 and no coboundary (−1)^{W(1)}) in every K-law would give D3.2 at the slope 1/18; for fitted slopes this does not follow.

**What is not proved.**
- *Recurrence.* None is proved or assumed. The images P^j(i) leave short windows, so the count of Theorems A and A* for starts in short windows [N, N+H) is not obtained.
- *Rates.* Theorems A, B, C1, C3, C4, D1 and D2 rest on compactness and give no rate. Theorem A* gives explicit constants, a fourfold exponential in M; for M = 2 the value 59 passes every test in the range N ≥ B (Section 1). The rate in C2 is imported, not effective.
- *Typical behaviour.* The length l in Theorems A and A* depends on i and b. The averages in Theorems B, C4, D1 may come from a small share of large increments. That inf_b U_N(b,L) is large for every large N is not proved.
- *Double pairs.* Divergence for one of the words 1122, 2211 alone (without the hypotheses of Corollary D3, Theorem D4 or Theorem D5), and any statement for words of length 4 or more other than this sum, are open. A failure could occur for one word only, or for different words at different (X, L).

## 12. All smooth sequences at slope 3/2: the exceptional rows (added in version 3.1)

*In plain words.* Take a two-sided sequence of 1s and 2s whose run lengths are again 1s and 2s, and so on for ever, and write its sequences of run lengths below each other as rows. Call a row balanced up to B if in each of its pieces, up to a certain fixed length, the numbers of 1s and of 2s differ by at most B. In a long enough stretch of rows not all rows can be balanced up to B; this was known. The new statement is about the exceptions: they are not rare, or some of them are very far from balanced. If each exceptional row is charged the logarithm of its largest difference, the total charge is more than 1/20 per row.

**Setting.** Δx is the sequence of run lengths of x. A two-sided x over {1,2} is *smooth* if Δⁱx is over {1,2} for all i ≥ 0. For a two-sided y over {1,2} and L ≥ 1 let R(y;L) be the largest value of |#2(u) − #1(u)| over the factors u of y of length at most L, and R(y) = sup_L R(y;L) ≤ ∞ the *range* of y. Logarithms have base 2, and r = 3/2.

**Theorem E** (worst case). Let B ≥ 1 be an integer. There are H₀ = H₀(B) ≤ 2^{3080B} and L = 2^{H₀/4} such that for every smooth x, all a ≥ 0 and all H ≥ H₀,

  Σ log(1 + R(Δⁱx; L)) > H/20,

where the sum is over those i with a ≤ i < a+H for which R(Δⁱx; L) > B.

**Corollary.** (a) For the same x, a, H: Σ log(1 + R(Δⁱx)) > H/20 over the i in [a, a+H) with R(Δⁱx) > B, since R(y;L) ≤ R(y).
(b) Let C ≥ 1 and ε = 1/(20 log(1 + C(1 + H₀/4))). It is impossible that at most εH of these rows have R(Δⁱx;L) > B and that all of those satisfy R(Δⁱx;ℓ) ≤ C log(2+ℓ) for every ℓ, since each would add at most 1/(20ε).

### 12.1 Proof

*Constants.* m₁ = max(8B, 16), and for q ≥ 1: u_q = ⌈log m_q⌉, I_q = 32u_q, T_q = 2^{I_q}, m_{q+1} = T_q². So u_{q+1} = 64u_q. Put Q = 512B, H₀ = 8I_Q = 2^{3072B+2}u₁ and M = m_{Q+1} = 2^{2I_Q} = 2^{H₀/4} = L. As 2 + log u₁ ≤ 8B, H₀ ≤ 2^{3080B}.

*Rows.* Put xʲ = Δ^{a+H−1−j}x for 0 ≤ j < H. With a suitable cut 0 in each row this is a finite stack as in Section 1. We use P_j, σ_{k,i} and the integers g_j(u) = 2P_j(u) − 3u of Section 4, for all cuts u ∈ ℤ; g_j(v) − g_j(u) is #2 − #1 between the cuts u < v. Let ρ_j = R(xʲ; M). Row j is *good* if ρ_j ≤ B and *bad* otherwise. Suppose that the sum of log(1+ρ_j) over the bad rows is at most H/20.

Fix q ≤ Q and write m, u, I, T for m_q, u_q, I_q, T_q. For 0 ≤ k ≤ H − I put σ_j = σ_{k,k+j} and

  β_k = Σ_{j<I, k+j bad} log(1+ρ_{k+j}), W_k = ½Σ_{j<I} r^{−j−1}ρ_{k+j}.

*Step 1: the code.* Let c be a cut of row k and let Λ_j, Ω_j(x), δ_j(x) be as in Section 4.3, for these m, I, T. Lemma 4.3 and its proof hold for these values too, and use no bound for the rows. So the T starts x in [c, c+T) have different codes. *If β_k ≤ I/4, more than T/2 of them satisfy Σ_{j good} δ_j(x) > I/16,* where "j good" means that row k+j is good. To see this, count the codes that do not. (i) The proof of (F3) in Section 8.1 uses only that no row contains 111 and that there are enough rows of run lengths. So it holds for the rows of smooth sequences, and there are at most 64(3m)⁵ ≤ m⁹ ≤ 2^{9I/32} words. (ii) There are at most 2^{I/4}(16/15)^I < 2^{3I/8} vectors for the good rows, as in Lemma 4.4. (iii) Λ_j has length at most 2^{I−1}(T+3m) ≤ T² ≤ M, so 0 ≤ δ_j ≤ ρ_{k+j}. So the bad rows allow at most 2^{β_k} ≤ 2^{I/4} vectors. The product is below 2^{29I/32} < T/2, since I ≥ 128.

*Step 2: lengths.* Let u < v be cuts of row k with v − u = m, and D_j = σ_j(v) − σ_j(u). For j < I the interval in row k+j has length at most 2ʲm ≤ M, so |D_{j+1} − rD_j| ≤ ½ρ_{k+j}. Hence |D_j − rʲm| ≤ rʲW_k. *If W_k ≤ m/2, then ½rʲm ≤ D_j ≤ (3/2)rʲm.* A longer interval of length n ≥ 3m is covered by at most n/m + 1 intervals of length m. So its image under σ_j has length at most (n/m + 1)(3/2)rʲm ≤ 2rʲn.

*Step 3: transfer to all places.* Fix N ≥ 4m_Q + 2T_Q, the same for all q, and put n_i = σ_{0,i}(N) ≥ N. Let avg_i be the mean over the cuts y in [0, n_i) of row i, and G_i(y) = top[y−m_{q+1}, y+m_{q+1}] − top[y−m, y+m] ≥ 0. *If β_k ≤ I/4 and W_k ≤ m/2, then Σ_{j good} avg_{k+j}G_{k+j} > I/256.* Let y be in Y_j(x) = [σ_j(x+m), σ_j(x+2m)). Intervals do not shrink, so [y−m, y+m] ⊂ Ω_j(x); and Λ_j ⊂ [y−T², y+T²]. So G_{k+j}(y) ≥ δ_j(x). By Step 2, Y_j(x) has at least ½rʲm elements, and each y lies in Y_j(x) for at most m values of x. Use the chunks c = 0, T, …, (A−1)T with A = ⌊(n_k−2m)/T⌋. Then AT ≥ n_k/2, and Y_j(x) ⊂ [0, n_{k+j}) for x < AT. So

  ½rʲm Σ_{x<AT} δ_j(x) ≤ m Σ_{y<n_{k+j}} G_{k+j}(y) ≤ 2m rʲ n_k avg_{k+j}G_{k+j}.

Sum over the good j. By Step 1 the sum of all these δ_j(x) is more than (AT/2)(I/16) ≥ n_kI/64.

*Step 4: most k are allowed.* Each row lies in at most I groups k, …, k+I−1. So Σ_kβ_k ≤ I·H/20, and β_k > I/4 for fewer than 4H/20 values of k. In W_k the good rows add at most B ≤ m/8. If ρ_{k+j} ≤ (m/5)r^{j/2} for every bad row k+j, the bad rows add at most (m/10)Σ_j r^{−j/2−1} < 0.364m, and W_k < m/2. So W_k > m/2 needs a bad row k+j with j < 2log_r(5ρ_{k+j}/m). For one bad row with ρ = ρ_{k+j} this holds for at most 1 + 2log_r(5ρ/16) < 3.42 log(1+ρ) values of j (and for none if 5ρ ≤ m), so W_k > m/2 for at most 3.42H/20 values of k. So more than 0.629H − I values of k satisfy both conditions of Step 3. Choose from them, always the least possible one, disjoint groups. Each choice excludes at most I values, so there are at least (0.629H − I)/I ≥ H/(2I) groups, as H ≥ 8I. By Step 3, for each q ≤ Q,

  Σ_{i good} avg_i G_i^{(q)} > (H/(2I_q))·(I_q/256) = H/512.

*Step 5: sum over the scales.* For a good row i and each y the sum over q telescopes: Σ_{q≤Q}G_i^{(q)}(y) = top[y−M, y+M] − top[y−m₁, y+m₁] ≤ g_i(y′) − g_i(y) for some y′ with |y′−y| ≤ M. So it is at most ρ_i ≤ B. The means do not depend on q. So QH/512 < BH, against Q = 512B. ∎

### 12.2 What is old, what is new, and what is not said

- *Old.* That not all rows of a smooth sequence have range at most B is contained in Theorem A′. A bound for the number of rows follows from [MS, Theorem 4], although it is not stated there: if H consecutive rows have range at most B, their variances are at most B²/4, and the theorem gives H < 2^{3612B²}. The method is that of [RT] and of Section 4.3.
- *New.* (1) Exceptional rows are allowed and paid for by their logarithm, also rows of infinite range. (2) Only factors of the bounded length L are used. (3) If no row is exceptional, the number of rows is at most 2^{3080B} in place of 2^{3612B²}. [MS, Theorem 4] in turn concerns averages over the places of a row, about which Theorem E says nothing. Neither theorem contains the other. We made no search of the literature for this statement.
- *Slope.* Theorem A′ covers every slope; Theorem E is for 3/2 only.
- *Small B.* By the computation in [RT, Section 9] every row of a smooth sequence has range at least 41, already on factors of length at most 2⁵⁴, which is far below L. So Theorem E has content only for B ≥ 41.
- *Not said.* One row of bounded range is not excluded, nor are rows of bounded range that are rare. Whether a smooth sequence can have bounded range is open.
- *About K nothing is new.* Each row of K is K, and the range of K is infinite by [RT]. That large differences occur within a bounded length is Corollary A*, which gives them at a positive proportion of starts. Nothing follows for the density of 2s.

`code/rows_check.py` checks the constants, and tests the code of Step 1 and the lengths of Step 2 on random stacks with small parameters; no step of the proof rests on the tests.

## Appendix A. Constants of Section 8 (added in version 3)

The inequalities below are elementary. Those marked [C] are also checked by `code/explicit_check.py`, part A, in integers or fractions, except that the comparisons with logarithms (Steps 3 and 5 and the final height) use floating point; there the text gives the argument by hand, and in Step 3 the two logarithms differ by more than 10⁴.

**(A.1) Lemma 8.2.** For an integer A ≥ 1: s = 1024A, m₀ = 16(A+1), and for 0 ≤ q < s

  u_q = ⌈log₂m_q⌉, I_q = 32u_q, T_q = 2^{I_q}, m_{q+1} = 4T_q².

Then J₀ = I_{s−1}, L₀(A) = 2^{4J₀+6}, and m_s = 4T_{s−1}² = 2^{2J₀+2}. For every q: m_q ≥ 16, m_q ≥ 2A, I_q ≥ 128, 3m_q < T_q, and 2ʲ(T_q + 3m_q) ≤ T_q² for j < I_q.

**(A.2) Sizes for Lemma 8.2 and Corollary A*.** u_{q+1} = 64u_q + 2, so u_{s−1} + 2/63 = 64^{s−1}(u₀ + 2/63), and u₀ ≤ 5 + log₂(A+1). So log₂L₀ = 128u_{s−1} + 6 ≤ 4·64^s(u₀+1), and

  log₂log₂L₀ ≤ 2 + 6144A + log₂(6 + log₂(A+1)) ≤ 6150A. [C for A ≤ 20]

In (ii) of Lemma 8.2: 64(3m)⁵ ≤ m⁹ for m ≥ 16 [C], m⁹ ≤ 2^{9I/32} since I ≥ 32log₂m, and 2^{I/4}(16/15)ᴵ < 2^{0.3432I} [C]; 9/32 + 0.3432 < 0.6245 and 0.6245I ≤ I − 1 for I ≥ 128. For Corollary A*, A = 4M gives log₂log₂L₀(4M) ≤ 24600M.

**(A.3) Proposition 8.3.** For an integer M ≥ 1:

  e = 24600(M+1), Λ = 2^(2^e), m = 2MΛ, w = 64m⁵, J = 2^(3w³), L = 2ᴶ(5M+m).

**(A.4) Inequalities used in Proposition 8.3.**
- Step 0: with A = 4M+4, 6150A = e, so L₀(A) ≤ Λ by (A.2); log₂L₀ = 4J₀ + 6, so 2J₀ ≤ log₂Λ ≤ J; and Λ ≤ L. In Lemma 6.3, (M + 2⁴³)/L < 10⁻⁵.
- w ≥ 64 and M ≤ w; 5M − 2M/(b−1) ≥ 0.9M for b > 1.499.
- Step 3: 8w² ≤ J, and 0.18·1.49915^{8w²} > (1+16w²)^{w−1} for w ≥ 64 (the logarithm of the left side is at least 3.2w² − 2). [C for 64 ≤ w < 400; the difference increases with w]
- Step 5: hq + h + w ≤ 4w⁶·2^(2w³) + w² + w ≤ 2^(3w³) = J, as M ≤ w.
- Step 6: (3ʷ2^{w+w²})^{w} ≤ 2^(w³+2.6w²) and 2·3ʷε/ρ ≤ 2^(1+1.6w+2w²−2w³); the second is below 2^(−w³−2.6w²) because w³ > 4.6w² + 1.6w + 1 for w ≥ 64. [C for 64 ≤ w < 400; monotone]
- Step 7: 4^{1−D(D−1)/2} > 4^{−w²/2} for D ≤ w.

**(A.5) The final height.** With B* = 2^(2J) = 2^(2^(1+3w³)): log₂log₂B* = 1 + 3w³ ≤ 4w³ = 2³⁵M¹⁵Λ¹⁵, so log₂log₂log₂B* ≤ 35 + 15log₂M + 15·2^e ≤ 2^(e+5), and log₂log₂log₂log₂B* ≤ e + 5 ≤ 24600(M+2). So B* ≤ B(M). Also (J+1)2ᴶ ≤ B* and 5M + m ≤ 2ᴶ.

## Appendix B. The two literature inputs, recomputed (added in version 3)

These computations were made by the referee of the explicit bound, to see whether the two imports say what is used. They are confirmations, not steps of any proof here, and a second reader checked the argument, read the programs and reran them. `./check.sh --inputs` reruns them (a C and a C++ compiler are needed; about 15 s).

**[Ch].** `code/inputs/chvatal_machine.c` builds the machine of Lemma 6.3 (2²¹ states, 21 levels) and computes, in integers, the largest value of #₁ − u₂₂·(length) over all paths, with u₂₂ = 616904/1231743 = 0.5008382…, Chvátal's value. The iteration settles (261 sweeps): no closed path has a share of 1s above u₂₂, and exchanging the two output letters gives the same for 2s. So the input of Lemma 6.3 holds for the machine itself. The largest path excess is 29.6 letters and one step writes at most 10210 letters, so Lemma 6.3 holds with 2¹⁴ in place of 2⁴³; this does not change B(M). The reduction of an arbitrary 22-feasible sequence to paths of such a machine ([Ch], p. 5), which Lemma 4.2 and Section 5.7.2 use, is not redone here.

**No Pisot number in [1.499, 1.501], without the list.** Let θ ∈ [1.499, 1.501] be a Pisot number with minimal polynomial P of degree s, and Q(z) = zˢP(1/z).
1. The conjugates have modulus below 1, so 0 < |P(0)| < θ < 2 and |P(0)| = 1. Choose the sign so that f = ±P/Q has f(0) = 1. As Q(0) = 1, f = Σu_nzⁿ has integer coefficients.
2. f has modulus 1 on the unit circle, and its only pole in the closed disc is a simple one at 1/θ. So g(z) = f(z)(1−θz)/(θ−z) is holomorphic there with |g| ≤ 1, and g_n = (u_n − θu_{n−1} + g_{n−1})/θ.
3. By Schur's algorithm all parameters γ_n of g have modulus at most 1. Given u₀, …, u_{n−1}, this puts u_n in an interval of length 2θ∏_{j<n}(1−γ_j²).
4. γ₁ = u₁θ/(θ²−1) − 1, so u₁ ≥ 0. If u₁ = 0 then γ₁ = −1 for every θ, so f = 1 and P = ±Q; then the roots come in pairs with product 1, P has degree 2 and θ + 1/θ is an integer, which is false in the band. So u₁ ≥ 1.
5. `code/inputs/pisot_schur.cpp` runs through the integer prefixes and subintervals of θ with outward rounding. The search ends after 51 nodes; no prefix longer than 5 is reached. So there is no such θ.

*Control.* On the 60 cells of width 0.005 between 1.300 and 1.600, exactly the 10 cells that contain the 12 small Pisot numbers 1.3247, 1.3803, 1.4433, 1.4656, 1.5016, 1.5342, 1.5452, 1.5618, 1.5701, 1.5737, 1.5900, 1.5912 are not excluded. This is the method of Dufresnoy and Pisot [DP] in a computer search; with it, Lemma 3.2 would rest on a finite computation instead of the printed list.

## References

- [Ad1] B. Adamczewski, *Balances for fixed points of primitive substitutions*, Theoret. Comput. Sci. 307 (2003), 47–75.
- [Ad2] B. Adamczewski, *Symbolic discrepancy and self-similar dynamics*, Ann. Inst. Fourier 54 (2004), 2201–2234 (cited without a full reading).
- [BC] V. Berthé, P. Cecchi Bernales, *Balancedness and coboundaries in symbolic systems*, arXiv:1810.07453 (Proposition 2.9 used for comparison).
- [BCE] V. Berthé, P. Cecchi-Bernales, B. Espinoza, *Continuous eigenvalues of minimal subshifts via S-adic representations and coboundaries*, arXiv:2602.04833 (read in part).
- [Ch] V. Chvátal, *Notes on the Kolakoski sequence*, DIMACS Technical Report 93-84 (1993). https://archive.dimacs.rutgers.edu/TechnicalReports/abstracts/1993/93-84.html
- [CH] J. Cassaigne, R. Henry, *The complexity of smooth words over binary alphabets*, preprint, arXiv:2603.10733.
- [DP] J. Dufresnoy, C. Pisot, *Étude de certaines fonctions méromorphes bornées sur le cercle unité. Application à un ensemble fermé d'entiers algébriques*, Ann. Sci. École Norm. Sup. (3) 72 (1955), 69–92.
- [DZ] J. Paglino, *A zero-one law for opposite-parity repeats, and Dekking's conjecture*, `../../structure/dekking-zero-one`, (7.1) (computer-assisted).
- [FE] J. Paglino, *How closely can a prefix of the Kolakoski sequence follow a biased trend?*, `../fit-error-rate`.
- [HM] K. G. Hare, M. J. Mossinghoff, *Negative Pisot and Salem numbers as roots of Newman polynomials*, Rocky Mountain J. Math. 44 (2014), 113–138. https://doi.org/10.1216/RMJ-2014-44-1-113
- [LL] Chunqing Liu, Chuyu Liu, *Local discrepancy and divergent interval moments in the classical Kolakoski sequence*, preprint 2612.05053v1 on hexagonmath.org (not an arXiv number), 20 December 2026. https://hexagonmath.org/pdf/2612.05053
- [MS] J. Paglino, *The mean square of the Kolakoski discrepancy is unbounded*, `../mean-square`.
- [OM] J. Paglino, *One mean letter in every limit law of the Kolakoski sequence, under a condition on cancellation*, version 2, `../../structure/one-mean`.
- [RT] J. Paglino, *The 1s–2s discrepancy of the Kolakoski sequence is unbounded*, version 1.2, `../range-theorem`.
- [Sc] K. Schmidt, *Cocycles on ergodic transformation groups*, 1977. Known to us only from quotations.
- [SH] J. Paglino, *Invariant measures of the smooth Kolakoski hull*, `../../structure/smooth-hull` (types of ergodic laws).
- [TP] J. Paglino, *Reading the Kolakoski sequence from right to left: forced letters, and at most three predecessors*, `../../structure/three-predecessors`. Proposition D1, Theorem D and Corollary C1 are in version 4; Theorem D3 is in version 5.
