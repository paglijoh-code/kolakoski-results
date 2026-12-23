# The mean square of the Kolakoski discrepancy is unbounded

**Author:** Johnny Paglino

**Abstract.** Let K = 1,2,2,1,1,2,1,2,2,1,… be the Kolakoski sequence and h(n) the number of 2s minus the number of 1s among its first n terms. Our note [RT] shows that the range of h on [0, N] exceeds log₂log₂N / 6150. That is a statement about extreme values, which could be reached at very few places. Here we show that the mean square of h is unbounded as well, with a rate of the same order: if V_Y is the variance of h(n) for n uniform in {0, …, Y−1}, then the average of V_Y over Y ≤ N with weights 1/Y is at least log₂log₂N / 30000 for every N ≥ 2. The same argument shows that max_{Y≤N} V_Y is at least log₂log₂N / 15000, that for every fixed 0 < δ ≤ 1 lengths Y with large V_Y occur in every window [X, X·2^{(log₂X)^δ}] with X ≥ 17, and that for every B the lengths with V_Y ≥ B have positive lower logarithmic density. The proof is elementary and self-contained. Version 2 adds a form for towers: rows of smooth words over {1,2}, each made from the one before by reading its letters as run lengths, with the first letter of every row chosen freely. The mean squares of the rows, summed along the tower, satisfy the same lower bound; if the rows repeat with period p, the average above, taken for the largest of the p variances, is again at least log₂log₂N / 30000. The Kolakoski sequence is the case p = 1 with first letter 1.

**Status.** Proved. A first form (a lower bound for the maximum of V_Y) and an averaged form were refereed blind by one independent referee each, who found no wrong step. The version printed here, with better constants and valid for every N ≥ 2, was written by the second of these referees. Its proof and constants have since been checked step by step by a further independent referee, who found no wrong step and asked for a correction to the Context paragraph, made here. `check.sh` re-evaluates the main constants and tests some of the inequalities on K; no step of the proof rests on data about K. Version 1.4 (2026-12-22) adds one sentence to Step 1 of §3 after an outside review. Version 1.5 (2026-12-22) changes only the Context paragraph and a reference. Version 2 (2026-12-22) adds §7; Sections 1 to 6 are unchanged. The proof of Theorem 4 and Corollary 6 was written out by an independent referee who checked a shorter version of it and found no gap. The text of §7 as printed here, with Lemma 5, the proofs of Corollary 6(b) and (c) and the closing remark, was then read blind by a further independent referee, who found no wrong step and asked for changes of wording and one credit, made here. Version 2.1 (2026-12-23) adds one paragraph after Theorem 4 in §7, a direct corollary; it was derived by an AI referee of another note, who was not blind, and checked by a blind AI reader, whose repair of its wording is entered; nothing else is changed.

**Disclosure.** This result was discovered with AI research tools, directed by the author. The proof was checked by independent AI referees.

**Context.** Without a rate, the divergence of the average in Theorem 1 is also proved in another note of this series [NA, Corollary B(e)], under the same law: Y ≤ N with weights 1/Y, and n uniform on {0, …, Y−1}. That sup_Y V_Y = ∞ also follows from a preprint of C. Liu and C. Liu [LL, Theorem 2], dated two days before the first version of this note: there the mean of log(2+|h(i+ℓ)−h(i)|) over i < N and 1 ≤ ℓ ≤ L has an upper limit in N that tends to infinity with L. Since log(2+u) ≤ 2+u², and the mean of (h(i+ℓ)−h(i))² is at most 4·((N+L)/N)·V_{N+L}, this gives sup_Y V_Y = ∞. Their Theorem 1, that large local discrepancies occur at a positive proportion of all places, is not implied by our results. New here are the rate, a proof that is elementary and self-contained, the windows and the density statement. We found no earlier lower bound for the mean square of h with a rate; the literature search was short. The tools (heights as an injective code for positions, and an average over scales) are those of [RT]. Three steps are added to them: the references for the code are local means of h, the change from run ends to uniformly chosen sites is paid for explicitly, and the gains at different block lengths are added by orthogonality. For towers (§7) the proof is the one of §3, with one height function for each level; we see it as an extension, not as a new method. [NA, Theorem A′] concerns similar towers of bi-infinite words: for no slope is there one constant that bounds the errors of all intervals of all rows. That covers every slope, without a rate; Theorem 4 concerns slope 3/2 and gives a rate for averages of squares. In a short search we did not find Theorem 4 or Corollary 6 stated elsewhere. That h cannot stay within a bounded distance of any line n ↦ cn is shown in [NA, Theorem 1] and, with a rate for large N, in [FE]; these two statements concern the largest error.

---

## 1. Notation and results

**Notation.** K = k₁k₂… is the Kolakoski sequence over {1,2} with k₁ = 1; run number i has length k_i, and its letter is 1 for odd i and 2 for even i. Put h(n) = #{i ≤ n : k_i = 2} − #{i ≤ n : k_i = 1}, and let σ(n) = k₁+…+k_n be the end of run n. For Y ≥ 1 let E_Y be the mean over n uniform in {0,…,Y−1}, and

V_Y = Var_Y(h) = min_c E_Y(h−c)².

Write r = 3/2 and H_N = Σ_{Y=1}^N 1/Y. The word K(a,b] is k_{a+1}…k_b. Intervals [α,β) are sets of integers.

**Theorem 1.** For every N ≥ 2, (1/H_N)·Σ_{Y=1}^{N} V_Y/Y ≥ (log₂log₂N)/30000.

Since H_N is the total weight, max_{Y≤N}V_Y ≥ (log₂log₂N)/30000 for every N ≥ 2. Theorem 1 follows from a statement about horizons on one orbit of σ.

**Theorem 2.** Let s ≥ 1, let u₀ be an integer with 4^{u₀} ≥ 700s, and put u_i = 128^i·u₀, J = 64u_{s−1}. Let K* ≥ 1000J and M₀ ≥ 16·4^J be integers and M_l = σ^l(M₀). Then

Σ_{0≤l<K*+J} V_{M_l} ≥ 0.999·s·K*/2048.

In particular the mean of V_{M_l} over 0 ≤ l < K*+J is at least s/2053.

**Corollary 3.**
- (a) *Maximum.* max_{Y≤N}V_Y ≥ (log₂log₂N)/15000 for every N ≥ 2.
- (b) *Windows.* If R ≥ 2 is real and X ≥ 16·R^{1/500} is an integer, some integer Y in [X, XR] has V_Y ≥ (log₂log₂R)/14700. In particular, for all integers X ≥ 17 and all 0 < δ ≤ 1, the window [X, X·2^{(log₂X)^δ}] contains a Y with V_Y ≥ δ·(log₂log₂X)/14700.
- (c) *Density of good horizons.* For every B, the set {Y : V_Y ≥ B} has positive lower logarithmic density.
- (d) *One site law.* Give y in {0,…,N−1} the probability 1/((y+1)H_N). For every N ≥ 2, the variance of h under this law is at least (log₂log₂N)/60000.

*What is not claimed.* These are lower bounds for averages of squares. They do not say that most sites have large |h|, nor that most horizons have large V_Y. No growing lower bound is obtained for V_N at every single N. The minimum in V_Y is over constants, not over lines.

## 2. Elementary facts

**(F1) Expansion.** K(σ(a),σ(b)] consists of runs a+1,…,b, so it is determined by the word K(a,b] and the parity of a. Since h(a) ≡ a (mod 2), it is determined by K(a,b] and h(a).

**(F2) Exact step.** σ(n) = n + #{i ≤ n : k_i = 2} = (3n+h(n))/2. Hence σ(b)−σ(a) = r(b−a) + (h(b)−h(a))/2. If h(a) = h(b), the distance is multiplied by exactly 3/2.

**(F3) Growth.** K has no three equal consecutive letters. So among n consecutive letters at least (n−2)/3 are 2 and at least (n−2)/3 are 1. Therefore (4n−2)/3 ≤ σ(n) ≤ (5n+2)/3, and n consecutive letters expand to at least (4n−2)/3 and at most 2n letters. Also σ is strictly increasing with σ(0) = 0, so every σ^j is injective.

**(F4) Complexity** (also proved in [RT, F4]). The number p(ℓ) of words of length ℓ in K is at most 64ℓ⁵.
*Proof.* If n′ is the length of the expansion of n consecutive letters, n′−2 ≥ (4/3)(n−2). So the s-fold expansion of three letters has length at least 2+(4/3)^s. Take s = ⌈log_{4/3}ℓ⌉. An occurrence of a word of length ℓ starts in the s-fold expansion of some k_a and lies in that of k_ak_{a+1}k_{a+2}k_{a+3}. It is determined by these four letters (16 choices), the parities of the left ends at the s levels (2^s) and its offset in the expansion of k_a (at most 2^s). So p(ℓ) ≤ 16·4^s ≤ 64·ℓ^{log_{4/3}4} ≤ 64ℓ⁵, since log_{4/3}4 < 4.82. ∎

**(F5) Monotonicity.** Y·V_Y = min_c Σ_{n<Y}(h(n)−c)² is nondecreasing in Y.

**(F6) Trivial bound.** V_Y ≥ (Y−1)/(4Y). Indeed h(2i) and h(2i+1) differ by 1, so each pair contributes at least 1/2 to Σ(h−c)², and there are at least (Y−1)/2 pairs.

**(F7) Endpoint bound.** If H = |h(Y)|, then H³−H ≤ 12·Y·V_Y; hence H ≤ 1+(12·Y·V_Y)^{1/3}.
*Proof.* For 0 ≤ m < H/2, |h(m)−h(Y−1−m)| ≥ H−2m−1, because h(0) = 0 and h changes by ±1. The pairs {m, Y−1−m} are disjoint. A pair with difference d contributes at least d²/2 to Σ(h−c)². So Y·V_Y ≥ ½Σ_{m<H/2}(H−2m−1)² = H(H²−1)/12. The last claim holds because (H−1)³ ≤ H³−H for H ≥ 1. ∎

## 3. Proof of Theorem 2

Write V_l for V_{M_l} when the index is a level, and let A be the mean of V_l over 0 ≤ l < K*+J. **If A ≥ s/2048, the theorem holds. So assume A < s/2048.**

**Regular indices** (counting law on k < K*). Put S_k = Σ_{j<J}r^{−j/2}V_{k+j}. Since Σ_{j≥0}r^{−j/2} = 3+√6 < 5.4495,

Σ_{k<K*}S_k ≤ 5.4495·(K*+J)·A ≤ 5454.95·(K*/1000)·A.

Let a = 5455A, and call k *regular* if S_k ≤ a. Fewer than K*/1000 indices are irregular. For regular k, V_{k+j} ≤ a·r^{j/2} for all j < J. Moreover 256a < 256·5455·s/2048 < 682s, so

(1) 4^{u_i} ≥ 4^{u₀} ≥ 256a for every i < s.

**One band.** Fix i < s and a regular k. Put M = M_k and Y_j = σ^j(M) = M_{k+j}. Write

u = u_i, b = 2^u, L = b² = 4^u, I = 64u, T = 2^I, b⁺ = 4^I.

Then u ≥ 5, I ≤ J, L ≤ T, b² ≥ 256a, and M ≥ M₀ ≥ 16·4^J ≥ 16T². For j < I let f and f⁺ be the functions on [0,Y_j) that equal the mean of h on each block [mb,(m+1)b)∩[0,Y_j), respectively [mb⁺,(m+1)b⁺)∩[0,Y_j). Put g = (f−f⁺)². We show

(2) Σ_{j<I}E_{Y_j}(f−f⁺)² ≥ I/2048.

*Step 0 (horizons; deterministic).* Y_j ≤ 2r^jM for all j < I. Let z_j = Y_j/r^j. If z_j ≤ 2M, then (F2) and (F7) give

z_{j+1} − z_j ≤ ½r^{−j−1}(1+(24Ma·r^{3j/2})^{1/3}) = ½r^{−j−1} + ½(24Ma)^{1/3}·r^{−1}·r^{−j/2}.

The sum over all j is at most 1+5.24(Ma)^{1/3}. By (1), a ≤ 4^{u₀} ≤ M^{1/64}, and M ≥ 4^{320}, so this is less than M. By induction z_j ≤ 2M throughout.

*Chunks.* A chunk is [c,c+T) with c a multiple of T and c+2T ≤ M. The chunks contain at least M−2T ≥ 7M/8 starts x. For such x and j < I let

Ω_j(x) = [σ^jx, σ^j(x+L)) and Λ_j = [σ^jc, σ^j(c+T+L)).

Then Ω_j(x) ⊂ Λ_j ⊂ [0,Y_j), since x+L < c+T+L ≤ c+2T ≤ M.

*Step 1 (lengths; site law → counting law on x < M).* Let v_j be the mean of h on [0,Y_j). By injectivity of σ^j,

Σ_{x<M}(h(σ^jx)−v_j)² ≤ Y_jV_{k+j} ≤ 2r^jM·V_{k+j}.

By Chebyshev, at most 512·M·V_{k+j}r^{−j/2}/L² of the x < M have |h(σ^jx)−v_j| > (L/16)r^{3j/4}. For the starts x in the chunks x+L < M, and x ↦ x+L is injective, so the same bound holds for the right ends x+L. Summed over both ends and all j < I, at most 1024·M·S_k/L² starts in the chunks are *bad*. This is at most M/8, because L² ≥ 8192a: if 8a ≥ 1, then L² ≥ (256a)² ≥ 8192a; if 8a < 1, then L² ≥ 4^{10} > 1024 > 8192a.

For a good x, (F2) gives | |Ω_{j+1}|/r^{j+1} − |Ω_j|/r^j | ≤ (L/16)·r^{−j−1}·r^{3j/4} = (L/24)·r^{−j/4}. Since Σr^{−j/4} < 10.38, the total change is less than 0.433L, and so

(3) |Ω_j(x)| ≥ r^jL/2 for every j < I.

*Step 2 (code; worst case on each chunk).* Let ρ_0,…,ρ_{I−1} be real numbers that depend only on M and the chunk. Let α_j(x) be the mean of h on Ω_j(x) minus ρ_j, and

q_j(x) = ⌈α_j(x) − 1/2⌉.

This is a nearest integer to α_j(x), with ties always rounded down. Equal values of q_j mean that the α_j differ by less than 1. **The map x ↦ (K(x,x+L]; q_0(x),…,q_{I−1}(x)) is injective on the chunk.**

Suppose x < x′ have the same code. We claim that for every j < I the words K(σ^jx,σ^j(x+L)] and K(σ^jx′,σ^j(x′+L)] agree and h(σ^jx) = h(σ^jx′). The words agree for j = 0. If they agree at level j, the mean of h on Ω_j(x) is h(σ^jx) plus a quantity determined by the word, so α_j(x)−α_j(x′) = h(σ^jx)−h(σ^jx′). This is an integer of absolute value less than 1, hence 0. By (F1) the words at level j+1 agree. By (F2), applied I times, (3/2)^I(x′−x) = σ^I(x′)−σ^I(x) is an integer. So 2^I divides x′−x, which contradicts 0 < x′−x < 2^I.

*Counting.* By (F4), at most 64L⁵ = 2^{6+10u} ≤ 2^{0.18·I} words occur. For 0 < z < 1, the number of vectors q in ℤ^I with Σ|q_j| ≤ I/16 is at most z^{−I/16}((1+z)/(1−z))^I. At z = 1/16 this is 2^{I/4}(17/15)^I ≤ 2^{0.431·I}. The product is at most 2^{0.62·I} ≤ T/8. So in each chunk all but at most T/8 starts satisfy

Σ_{j<I}q_j(x)² ≥ Σ_{j<I}|q_j(x)| > I/16.

*Step 3 (choice of ρ_j; counting on starts).* We have |Λ_j| ≤ 2^j(T+L) ≤ 2^{I−1}·2T = b⁺. If Λ_j lies in one b⁺-block, let ρ_j be the value of f⁺ there. Discard a chunk if some Λ_j is cut by a block end. For fixed j, Λ_j ⊂ [σ^jc,σ^j(c+2T)), so a point lies in at most two of the Λ_j. At most Y_j/b⁺ block ends lie inside [0,Y_j). The starts lost are at most

Σ_{j<I}2·(2r^jM/4^I)·T ≤ 8·(3/4)^I·M ≤ M/8.

Remove also the bad starts (at most M/8) and the starts with Σ|q_j| ≤ I/16 (at most M/8). A set 𝒳 of at least M/2 starts remains, and

(4) Σ_{x∈𝒳}Σ_{j<I}q_j(x)² ≥ MI/32.

*Step 4 (counting law on starts → site law).* Since |q_j| ≤ 2|α_j|, and f⁺ = ρ_j on Ω_j(x),

q_j(x)² ≤ 4(mean_{Ω_j(x)}(f−f⁺) + β_j(x))² ≤ 8·mean_{Ω_j(x)}g + 8β_j(x)², where β_j(x) = mean_{Ω_j(x)}(h−f).

*Main term.* If σ^jw ≤ y < σ^j(w+1), then y lies in Ω_j(x) only for w−L < x ≤ w, that is for at most L values of x. With (3),

Σ_{x∈𝒳}mean_{Ω_j(x)}g ≤ (2/(r^jL))·L·Y_j·E_{Y_j}g ≤ 4M·E_{Y_j}g.

*End term.* h−f has sum 0 over every b-block, the truncated last one included. So only the sites of Ω_j(x) in the at most two b-blocks cut by its ends contribute to β_j(x). There are at most 2b of them. Each site y is used in this way by at most 2b starts x, since σ^jx or σ^j(x+L)−1 must lie in the b-block of y, and x ↦ σ^jx and x ↦ σ^j(x+L)−1 are injective. By Cauchy–Schwarz, (3) and E_{Y_j}(h−f)² ≤ V_{k+j},

Σ_{x∈𝒳}β_j(x)² ≤ (4/(r^{2j}L²))·2b·2b·Y_jV_{k+j} ≤ 32·M·V_{k+j}·r^{−j}/b².

Eight times this, summed over j < I, is at most 256·M·S_k/b² ≤ 256Ma/b² ≤ M ≤ MI/64.

With (4), MI/32 ≤ 32M·Σ_{j<I}E_{Y_j}g + MI/64. This is (2).

**Sum over bands** (site law on [0,M_l), counting law on l). Put b_i = 2^{u_i}. Then 4^{64u_i} = 2^{128u_i} = b_{i+1}, so the b⁺ of band i is the b of band i+1. For each l let f_i be the function f on [0,M_l) for block length b_i, 0 ≤ i ≤ s. It depends on l and i only. By (2), for every i < s and every regular k,

Σ_{j<I_i}E_{M_{k+j}}(f_i−f_{i+1})² ≥ I_i/2048.

Sum over the regular k, of which there are at least 0.999K*. Each l = k+j < K*+J occurs at most I_i times. Hence Σ_{l<K*+J}E_{M_l}(f_i−f_{i+1})² ≥ 0.999K*/2048 for each i < s.

For fixed l the block partitions of [0,M_l) are nested, so f_0,…,f_s are successive conditional expectations of h. The differences f_i−f_{i+1} are orthogonal, and Σ_{i<s}E_{M_l}(f_i−f_{i+1})² ≤ V_l. Summing over i gives Σ_{l<K*+J}V_l ≥ 0.999·s·K*/2048.

Finally K* + J ≤ 1.001K* and 2048·1.001/0.999 < 2053. ∎

## 4. Choice of parameters

For s ≥ 1 let u₀(s) = ⌈log₄(700s)⌉ and J(s) = 64·128^{s−1}·u₀(s). Here J(1) = 320.

**(5)** *Let D be 1000 or 1001, let Q be a real number, x = log₂log₂Q ≥ 3000, and let s be the largest integer with J(s) ≤ (log₂Q)/D. Then 7s ≥ x − 16 − ½log₂x ≥ 0.9807x.*

*Proof.* Such an s exists, and s+1 ≤ x since 7s−1 ≤ log₂J(s) < x. By maximality 64·128^s·u₀(s+1) > (log₂Q)/D, so 7s > x − 6 − log₂D − log₂u₀(s+1), and 6+log₂D < 16. Also u₀(s+1) ≤ 5.73+½log₂x ≤ √x. The last inequality in (5) says 0.0193x ≥ 16+½log₂x, which holds at x = 3000 (57.9 against 21.8) and therefore beyond. ∎

## 5. Proof of Theorem 1

*Small N.* Let x = log₂log₂N ≤ 3000. By (F6) the left side is at least ¼(1−H_N^{(2)}/H_N), where H_N^{(2)} = Σ_{Y≤N}1/Y². The quotient H_N^{(2)}/H_N decreases in N (it is an average of the numbers 1/Y over Y ≤ N, so it is at least 1/N, and the next term enters with the smaller value 1/(N+1)) and equals 5/6 at N = 2. For N ≤ 16 the left side is therefore at least 1/24 > 2/30000 ≥ x/30000. For N ≥ 17, H_N > 3.4 and H_N^{(2)} < 1.65, so it is at least 0.128 > 3000/30000.

*Large N.* Let x > 3000 and Λ = log₂N. Take s from (5) with Q = N and D = 1000, and write J = J(s), M₀ = 16·4^J, M_l = σ^l(M₀). Let ℒ be the last index with M_ℒ ≤ N, and K* = ℒ−J.

- *Number of horizons.* By (F3), M_{l+1}+1 ≤ (5/3)(M_l+1). So (5/3)^{ℒ+1}·(M₀+1) ≥ M_{ℒ+1}+1 > N. Since M₀+1 ≤ 17·4^J and 1/log₂(5/3) = 1.35691…, we get ℒ ≥ 1.3569Λ − 2.714J − 6.6. With J ≤ Λ/1000, K* ≥ 1.353Λ ≥ 1000J.
- *Horizons → all Y.* Let M_l ≤ Y < M_{l+1}. By (F5), V_Y/Y ≥ M_lV_{M_l}/Y². Since Σ_{Y=p}^{q−1}1/Y² ≥ 1/p−1/q, (F3) gives Σ_{M_l≤Y<M_{l+1}}V_Y/Y ≥ V_{M_l}(1−M_l/M_{l+1}) ≥ 0.2499·V_{M_l}. For l < ℒ these intervals are disjoint and lie in [1,N].
- *Conclusion.* By Theorem 2, Σ_{Y≤N}V_Y/Y ≥ 0.2499·0.999·s·K*/2048 ≥ 0.2499·0.999·1.353·sΛ/2048. Since H_N ≤ 1+ln N ≤ 0.69315Λ, the quotient by H_N is at least s/4203. By (5) this is at least 0.9807x/29421 ≥ x/30000. ∎

## 6. Proof of Corollary 3

**(b)** Let x = log₂log₂R. Here X ≥ 17, since X is an integer greater than 16.
- If x ≤ 3450, take Y = X. By (F6), V_X ≥ 4/17 > 3450/14700.
- If x > 3450, take s from (5) with Q = R and D = 1001, and J = J(s), K* = 1000J, M₀ = X. Since 1001J ≤ log₂R, X ≥ 16·R^{1/500} ≥ 16·4^J. By (F3), M_l ≤ 2^lX ≤ XR for l < K*+J. By Theorem 2 some such l has V_{M_l} ≥ s/2053 ≥ 0.9807x/14371 ≥ x/14700.
- The second sentence of (b) is the case R = 2^{(log₂X)^δ}: then R ≥ 2, log₂log₂R = δ·log₂log₂X, and 16·R^{1/500} ≤ 16·X^{1/500} ≤ X for X ≥ 17.

**(a)** Let x = log₂log₂N. If x ≤ 3750, use V₂ = 1/4. If x > 3750, apply (b) with R = √N and X = ⌈16·R^{1/500}⌉ ≤ √N. The Y found is at most N, and V_Y ≥ (x−1)/14700 ≥ x/15000.

**(c)** We may take B ≥ 1. Choose R with log₂log₂R = 29400B. By (b), for every integer X ≥ 16·R^{1/500} there is Y in [X,XR] with V_Y ≥ 2B. By (F5), V_{Y′} ≥ (Y/Y′)V_Y ≥ B for Y ≤ Y′ ≤ 2Y. So [X,2XR] contains good horizons of total weight Σ1/Y′ ≥ ln 2. Apply this to X_i = X₀·G^i with G = ⌈3R⌉. The intervals [X_i,2X_iR] are disjoint, so the lower logarithmic density is at least (ln 2)/(ln G) > 0.

**(d)** Draw Y ≤ N with probability 1/(Y·H_N), then y uniform in {0,…,Y−1}. For every constant c the mean of (h(y)−c)² is at least the mean of V_Y, which is at least (log₂log₂N)/30000 by Theorem 1. The probability of y is Σ_{Y=y+1}^{N}1/(Y²H_N) ≤ 2/((y+1)H_N), since Σ_{Y≥m}1/Y² ≤ 1/m²+1/m ≤ 2/m. So the mean of (h−c)² under the law in (d) is at least half as large, for every c. ∎

## 7. Arbitrary aligned towers

*Added in version 2. Checked step by step by two independent referees, the second of whom read the text as printed here.*

In §3 one word, K, stands at every level. The steps compare only places of one level, so they still work if each level carries its own word. This section states and proves that form. It contains Theorems 1 and 2.

**Setting.** A bi-infinite word over {1,2} is *smooth* if its sequence of run lengths is again a word over {1,2}, and so on for ever. Let x⁰ = x⁰₀x⁰₁x⁰₂… be the right half of a smooth word, cut anywhere. For each j ≥ 0 let x^{j+1} be the word made of runs of lengths x^j₀, x^j₁, x^j₂, … with alternating letters; its first letter, the *first colour* of row j+1, is 1 or 2, chosen freely for every j. We call x⁰, x¹, x², … an *aligned tower* and x^j its row j. Every row is again the right half of a smooth word: expand the left half of the given word as well, with the letters continued alternately to the left of the cut.

Put σ_j(m) = Σ_{i<m}x^j_i and h_j(m) = 2σ_j(m) − 3m; this is the number of 2s minus the number of 1s among the first m letters of row j. Let V_j(m) be the variance of h_j(n) for n uniform in {0,…,m−1}. For M₀ ≥ 1 put M_{l+1} = σ_l(M_l).

*K is an example.* Take x^j = K and first colour 1 for every j; then σ_j = σ, h_j = h, and M_l = σ^l(M₀). (K is the right half of a smooth word: put K without its first letter, read leftwards, on its left. That word also equals its own sequence of run lengths, and it begins with a 2.)

**Theorem 4** (counting law on the levels l; for each l, sites uniform in {0,…,M_l−1} of row l; worst case over x⁰ and the first colours). Let s ≥ 1, let u₀ be an integer with 4^{u₀} ≥ 700s, and put u_i = 128^i·u₀, J = 64u_{s−1}. For every aligned tower and all integers K* ≥ 1000J and M₀ ≥ 16·4^J,

(6) Σ_{0≤l<K*+J} V_l(M_l) ≥ 0.999·s·K*/2048.

*Rows of bounded range* (added in version 2.1; Δ is the map to the sequence of run lengths). If H consecutive derivative rows Δᵃx, …, Δ^{a+H−1}x of a smooth word x all satisfy |#2(u) − #1(u)| ≤ B for each of their factors u, with an integer B ≥ 1, then H < 2^{3612B²}: otherwise take the right half of Δ^{a+H−1}x, cut anywhere, as x⁰, the letters of the given rows as first colours, s = ⌊513.03B²⌋ + 1 and the least possible u₀; then H ≥ 1001J, V_l ≤ B²/4 for all l < H, and (6) with K* = H − J fails.

For p ≥ 1 a *p-periodic tower* consists of one-sided words x⁰,…,x^{p−1} such that x^{a+1} is made from x^a as above, with indices modulo p. Here nothing has to be assumed about x⁰, by the next lemma.

**Lemma 5.** For every choice of p first colours there is exactly one p-periodic tower, and its rows are right halves of smooth words.

*Proof.* Suppose the first n letters of every row are determined. Then so are the first σ_a(n) ≥ n letters of row a+1, and also the next one, since it begins a run whose letter is known. So the first n+1 letters of every row are determined, starting from n = 0, and the prefixes found in this way extend each other. This gives existence and uniqueness. Let y⁰,…,y^{p−1} be the tower with all first colours exchanged, and put y^a, read leftwards, to the left of x^a. The two letters at the cut differ, so the cut is a run boundary, and the run lengths of the bi-infinite word with index a+1 form the one with index a. So all these words are smooth. ∎ (The two-sided words in this proof are the Δ-periodic points of [DZ, §12.2] with all offsets 0. That such a point is determined by its letters at 0, and the reflection used here, are already stated there.)

**Corollary 6.** Let x⁰,…,x^{p−1} be a p-periodic tower and W(Y) = max_{0≤a<p}V_a(Y).
- (a) (Y ≤ N with weights 1/Y; given Y, sites uniform in {0,…,Y−1}) For every N ≥ 2, (1/H_N)·Σ_{Y=1}^{N} W(Y)/Y ≥ (log₂log₂N)/30000.
- (b) Corollary 3(a), (b) and (c) hold with W(Y) in place of V_Y.
- (c) (the site law of Corollary 3(d): y in {0,…,N−1} has probability 1/((y+1)H_N)) For every N ≥ 2 the variances of h_0,…,h_{p−1} under this law have sum at least (log₂log₂N)/60000.

By (a), the same bound holds with ΣV_a(Y) in place of the maximum; if the row a is drawn uniformly from the p rows, independently of Y, the average of V_a(Y) is at least 1/p times the bound. For p = 1 and first colour 1, (6), (a), (b) and (c) are Theorem 2, Theorem 1 and Corollary 3.

*What is not claimed.* For p > 1 we prove no growing bound for one fixed row a: the variance may sit in the other rows. As before, we prove no growing bound at every single Y, and nothing about the density of the letter 2 in any row.

### 7.1 Facts for one row

Fix a row j and write h = h_j.

- **(R1)** h(0) = 0, h changes by ±1, and h(m) ≡ m (mod 2). The letters of row j+1 at the places σ_j(a),…,σ_j(b)−1 are determined by the letters of row j at a,…,b−1, the first colour of row j+1 and the parity of a. The first colour is one constant for the whole row j+1. *So for two places a, a′ of the same row, equal words and h(a) = h(a′) give equal expanded words, whatever that constant is.*
- **(R2)** σ_j(b) − σ_j(a) = r(b−a) + (h(b)−h(a))/2.
- **(R3)** No row has three equal consecutive letters. So the bounds of (F3) hold: n consecutive letters expand to at least (4n−2)/3 and at most min(2n, (5n+2)/3) letters. Also σ_j is strictly increasing with σ_j(0) = 0.
- **(R4)** Each row has at most 64ℓ⁵ words of length ℓ. The proof of (F4) applies to the smooth word whose right half is the row: it has ancestors of every order (sequences of run lengths, run lengths of these, and so on), and a word of length ℓ in it is determined by four consecutive letters t levels up, the letters of the runs at its left end at the t levels, and an offset, where t = ⌈log_{4/3}ℓ⌉ is the number called s in (F4). This is the only place where smoothness to the left of the cut is used.
- **(R5)** (F5), (F6) and (F7) hold for h_j and V_j(Y). Their proofs use only h(0) = 0 and the steps ±1.

### 7.2 Proof of Theorem 4

Write V_l for V_l(M_l) and let A be the mean of V_l over 0 ≤ l < K*+J. If A ≥ s/2048, then (6) holds. So assume A < s/2048.

**Regular indices** (counting law on k < K*). Put S_k = Σ_{j<J}r^{−j/2}V_{k+j} and a = 5455A. As in §3, Σ_{k<K*}S_k ≤ 5454.95·(K*/1000)·A, so fewer than K*/1000 indices k have S_k > a. Call the other indices *regular*. For regular k, V_{k+j} ≤ a·r^{j/2} for j < J. Also 256a < 682s < 4^{u₀}.

**One band.** Fix i < s and a regular k. Let u = u_i, b = 2^u, L = b², I = 64u, T = 2^I, b⁺ = 4^I = T² and M = M_k. Then u ≥ 5, I ≤ J, b² ≥ 256a and M ≥ 16T², since M_l does not decrease in l. Put

F_0 = id, F_j = σ_{k+j−1}∘…∘σ_k (1 ≤ j < I), Y_j = F_j(M) = M_{k+j}.

F_j maps places of row k to places of row k+j. It is strictly increasing, hence injective, and F_j(0) = 0. For j < I let f_j and f_j⁺ be the functions on {0,…,Y_j−1} that equal the mean of h_{k+j} on each block of length b, respectively b⁺, counted from 0, the last block being cut at Y_j. We show

(7) Σ_{j<I}E_{Y_j}(f_j−f_j⁺)² ≥ I/2048.

*Step 0 (horizons; deterministic).* Y_j ≤ 2r^jM for j < I. Let z_j = Y_j/r^j. By (R2) and (F7) for row k+j, as long as z_j ≤ 2M,

z_{j+1} − z_j = h_{k+j}(Y_j)/(2r^{j+1}) ≤ ½r^{−j−1}(1+(24Ma·r^{3j/2})^{1/3}).

The sum of the right sides is at most 1+5.24(Ma)^{1/3}, which is less than M because a ≤ 4^{u₀} ≤ M^{1/64} and M ≥ 4^{320}. By induction z_j ≤ 2M throughout.

*Chunks.* A chunk is [c,c+T) with T | c and c+2T ≤ M. The chunks contain at least M−2T ≥ 7M/8 starts x. For these put

Ω_j(x) = [F_jx, F_j(x+L)), Λ_j = [F_jc, F_j(c+T+L)), so Ω_j(x) ⊂ Λ_j ⊂ [0,Y_j).

*Step 1 (lengths; change of law from sites of row k+j to starts x < M in row k).* Let v_j be the mean of h_{k+j} on [0,Y_j). Since F_j is injective, Σ_{x<M}(h_{k+j}(F_jx)−v_j)² ≤ Y_jV_{k+j} ≤ 2r^jM·V_{k+j}. By Chebyshev at most 512·M·V_{k+j}r^{−j/2}/L² of the x < M have |h_{k+j}(F_jx)−v_j| > (L/16)r^{3j/4}. The same holds for the right ends x+L < M of the starts x in the chunks. Over both ends and all j < I, at most 1024·M·S_k/L² ≤ 1024·M·a/L² starts in the chunks are *bad*. This is at most M/8, as L² ≥ 8192a: for a ≥ 1/8 use L² ≥ (256a)², and for a < 1/8 use L² ≥ 4^{10}. For a good start, (R2) shows that |Ω_j(x)|/r^j changes from j to j+1 by at most (L/16)r^{3j/4}/r^{j+1} = (L/24)r^{−j/4}, in total by less than 0.433L. So

(8) |Ω_j(x)| ≥ r^jL/2 for every j < I.

*Step 2 (code; worst case on each chunk).* Let ρ_0,…,ρ_{I−1} be real numbers that depend only on k and the chunk. Let α_j(x) be the mean of h_{k+j} on Ω_j(x) minus ρ_j, and q_j(x) = ⌈α_j(x)−1/2⌉. **The map x ↦ (word of row k on [x,x+L); q_0(x),…,q_{I−1}(x)) is injective on the chunk.**

Suppose x < x′ have the same code. We show by induction on j ≤ I that the words of row k+j on [F_jx,F_j(x+L)) and [F_jx′,F_j(x′+L)) agree, where F_I = σ_{k+I−1}∘F_{I−1}, and that F_jx′−F_jx = r^j(x′−x). This holds for j = 0. Let it hold for some j < I. The mean of h_{k+j} on Ω_j(x) is h_{k+j}(F_jx) plus a number determined by the word on Ω_j(x). Both starts are read with the same function h_{k+j}, so α_j(x)−α_j(x′) = h_{k+j}(F_jx)−h_{k+j}(F_jx′). This is an integer, and of absolute value less than 1 because q_j(x) = q_j(x′). So it is 0. By (R1) the words of row k+j+1 agree, since its first colour is the same for both starts. By (R2) the distance is multiplied by exactly 3/2. For j = I, (3/2)^I(x′−x) is an integer, so 2^I divides x′−x, which contradicts 0 < x′−x < 2^I.

*Counting.* By (R4) at most 64L⁵ = 2^{6+10u} ≤ 2^{0.18·I} words occur, and by the count in §3 at most 2^{0.431·I} vectors q in ℤ^I have Σ|q_j| ≤ I/16. The product is at most 2^{0.62·I} ≤ T/8. So in each chunk all but at most T/8 starts have Σ_{j<I}q_j(x)² ≥ Σ_{j<I}|q_j(x)| > I/16.

*Step 3 (choice of ρ_j; counting on starts).* |Λ_j| ≤ 2^j(T+L) ≤ 2^{I−1}·2T = b⁺. Discard a chunk if for some j < I an end of a b⁺-block cuts Λ_j. For the other chunks let ρ_j be the value of f_j⁺ on Λ_j. For fixed j, Λ_j ⊂ [F_jc,F_j(c+2T)) and F_j is increasing, so a point lies in at most two of the Λ_j. At most Y_j/b⁺ block ends lie inside [0,Y_j). So the discarded chunks contain at most Σ_{j<I}2·(2r^jM/4^I)·T ≤ 8·(3/4)^I·M ≤ M/8 starts. Remove also the bad starts and the starts with Σ|q_j| ≤ I/16, at most M/8 each. A set 𝒳 of at least M/2 starts remains, and

(9) Σ_{x∈𝒳}Σ_{j<I}q_j(x)² ≥ MI/32.

*Step 4 (change of law from starts in row k to sites of row k+j).* We have |q_j| ≤ 2|α_j|, and f_j⁺ = ρ_j on Ω_j(x). With g_j = (f_j−f_j⁺)² and β_j(x) = mean_{Ω_j(x)}(h_{k+j}−f_j),

q_j(x)² ≤ 8·mean_{Ω_j(x)}g_j + 8β_j(x)².

*Main term.* If F_jw ≤ y < F_j(w+1), then y ∈ Ω_j(x) only for w−L < x ≤ w, that is for at most L starts. By (8), Σ_{x∈𝒳}mean_{Ω_j(x)}g_j ≤ (2/(r^jL))·L·Y_j·E_{Y_j}g_j ≤ 4M·E_{Y_j}g_j.

*End term.* h_{k+j}−f_j has sum 0 over every b-block. So only the at most 2b sites of Ω_j(x) in the b-blocks cut by its two ends contribute to β_j(x), and each site is used in this way by at most 2b starts, because x ↦ F_jx and x ↦ F_j(x+L)−1 are injective. By Cauchy–Schwarz, (8) and E_{Y_j}(h_{k+j}−f_j)² ≤ V_{k+j},

Σ_{x∈𝒳}β_j(x)² ≤ (4/(r^{2j}L²))·2b·2b·Y_jV_{k+j} ≤ 32·M·V_{k+j}·r^{−j}/b².

Eight times this, summed over j < I, is at most 256·M·S_k/b² ≤ 256Ma/b² ≤ M ≤ MI/64. With (9), MI/32 ≤ 32M·Σ_{j<I}E_{Y_j}g_j + MI/64. This is (7).

**Sum over bands** (sites of row l, uniform in {0,…,M_l−1}; counting law on l). Put b_i = 2^{u_i} for 0 ≤ i ≤ s, where u_s = 128u_{s−1}. Then 4^{64u_i} = b_{i+1}, so the b⁺ of band i is the b of band i+1. For each l let f_{l,i} be the block mean of h_l on {0,…,M_l−1} for block length b_i, with blocks counted from 0.

*One function for each level.* A level l is reached from several pairs (k,j) with k+j = l. For all of them the horizon is F_j(M_k) = M_l, the function is h_l and the blocks start at 0. So the functions f_j, f_j⁺ of band i are f_{l,i}, f_{l,i+1} and do not depend on the pair. This is where the change from one word to many could have done harm.

For band i each l < K*+J occurs for at most I_i = 64u_i pairs with k regular and j < I_i. There are at least 0.999K* regular k. So (7) gives

Σ_{l<K*+J}E_{M_l}(f_{l,i}−f_{l,i+1})² ≥ 0.999·K*/2048 for each i < s.

For fixed l the partitions into blocks are nested, so f_{l,0},…,f_{l,s} are successive conditional expectations of h_l, their differences are orthogonal, and Σ_{i<s}E_{M_l}(f_{l,i}−f_{l,i+1})² ≤ V_l. Summing over i < s gives (6). ∎

### 7.3 Proof of Corollary 6

By Lemma 5 the rows x^j = x^{j mod p}, j ≥ 0, form an aligned tower, so Theorem 4 applies, and V_l(Y) ≤ W(Y) for every l and Y. By (F5) for each row, Y·W(Y) is nondecreasing in Y, and by (F6), W(Y) ≥ (Y−1)/(4Y).

**(a)** For log₂log₂N ≤ 3000 the proof in §5 uses only (F6), so it applies to W. Let x = log₂log₂N > 3000. Choose s, J, M₀ = 16·4^J, ℒ and K* = ℒ−J as in §5, now with M_{l+1} = σ_l(M_l). By (R3), M_{l+1}+1 ≤ (5/3)(M_l+1), and so K* ≥ 1.353·log₂N ≥ 1000J as there. For M_l ≤ Y < M_{l+1}, (F5) for row l gives

W(Y)/Y ≥ V_l(Y)/Y ≥ M_lV_l(M_l)/Y².

The sum over these Y is at least V_l(M_l)(1−M_l/M_{l+1}) ≥ 0.2499·V_l(M_l). For l < ℒ the intervals are disjoint and lie in [1,N]. By (6) the average in (a) is at least s/4203 ≥ x/30000, as in §5.

**(b)** The proofs in §6 use Theorem 2, (F5), (F6) and M_l ≤ 2^lM₀. Replace Theorem 2 by (6): some l < K*+J has W(M_l) ≥ V_l(M_l) ≥ s/2053. The other three hold for W and M_l by the above and (R3). The value V₂ = 1/4 used for (a) there holds in every row, since h_a(0) = 0 and h_a(1) = ±1.

**(c)** Draw Y ≤ N with probability 1/(Y·H_N), then y uniform in {0,…,Y−1}. For each a and every constant c the mean of (h_a(y)−c)² is at least the mean of V_a(Y). As in §6, y has probability at most 2/((y+1)H_N), so the variance of h_a under the law in (c) is at least half the mean of V_a(Y). Sum over a, use ΣV_a(Y) ≥ W(Y) and (a). ∎

**Remark (all rows of a tower that is not periodic).** For every aligned tower and every N ≥ 2, (a) holds with W(Y) replaced by the maximum of V_j(Y) over 0 ≤ j ≤ 2.5·log₂N. The proof is the same: by (R3), M_l−2 ≥ (4/3)^l(M₀−2), so M_l ≤ N gives l ≤ log₂N/log₂(4/3) < 2.41·log₂N.

## 8. Remarks

1. *What is used about K.* The exact step (F2), the expansion rule (F1), polynomial complexity (F4), and the growth bounds (F3). Section 7 makes this precise: the same facts, row by row, give the same bound for every aligned tower, so the method does not see what singles out K among smooth words. (F4) is needed only for the rate: with the trivial bound of 2^L words of length L = 4^{u_i}, take I_i = 3·4^{u_i}, u_{i+1} = 2I_i and J = I_{s−1}. Then 2^L·2^{0.431·I_i} ≤ 2^{0.765·I_i} ≤ T/8, the other steps are unchanged, and V_Y is still unbounded, with a much slower rate.
2. *Limit of the method.* The band conclusion (2) bounds an average over I_i consecutive horizons, and the energy may sit on a few of them. This is why no growing bound for V_N at every N follows.
3. *Constants.* They are not optimised.

## 9. What is not proved

- For p-periodic towers with p > 1 we have no growing bound for a single fixed row (§7).
- Nothing here bears on whether the letter 2 has density 1/2 in K. The bound is compatible with density 1/2 and with a bias; if h(n)/n tends to some c ≠ 0, then V_Y ~ c²Y²/12.
- The rate is far below what is seen: the weighted average of Theorem 1 is about 19 at N = 10⁵ and 110 at N = 10⁶, while the bound is below 0.001.

## References

- [LL] C. Liu, C. Liu, *Local discrepancy and divergent interval moments in the classical Kolakoski sequence*, preprint, 20 December 2026, https://hexagonmath.org/pdf/2612.05053. We read the statements and did not check the proofs, for which the authors report a complete Lean formalisation.
- [RT] J. Paglino, *The 1s–2s discrepancy of the Kolakoski sequence is unbounded*, kolakoski-results, [results/discrepancy/range-theorem](../range-theorem/NOTE.md).
- [NA] J. Paglino, *No affine trend for the Kolakoski sequence: local excursions about every line*, kolakoski-results, [results/discrepancy/no-affine-trend](../no-affine-trend/NOTE.md).
- [FE] J. Paglino, *How closely can a prefix of the Kolakoski sequence follow a biased trend?*, kolakoski-results, [results/discrepancy/fit-error-rate](../fit-error-rate/NOTE.md).
- [DZ] J. Paglino, *A zero-one law for opposite-parity repeats, and Dekking's conjecture*, kolakoski-results, [results/structure/dekking-zero-one](../../structure/dekking-zero-one/NOTE.md).
