# An equivalent form of the limit share question for the Kolakoski sequence: two conditions on prefix means

**Author:** Johnny Paglino

*Version 1 (28 December 2026).*

**Abstract.** Let K = 1221121221… be the Kolakoski sequence, P(N) the sum of its first N letters and M(N) = P(N)/N their mean. The 2s have a limit share if and only if M(N) converges; this is not known. We split the question into two parts. The limit share exists exactly when both of the following hold: (ND) the mean does not fall by a fixed amount from N to P(N) at arbitrarily late N; (CV) along the single sequence 2, P(2), P²(2), … the ratios P^{j+1}(2)/P^j(2) converge. If (ND) holds and (CV) fails, then every value β between the lower and the upper limit of these ratios is, up to an error that tends to 0, the mean of all prefixes of K whose lengths lie in certain ranges [N/H, HN], with N → ∞ and H as large as we like. **Neither condition is proved for K.** The theorem uses nothing special to K: it holds for every infinite word over finitely many positive integers that equals its own sequence of run lengths, and for many other words. So by itself it gives no information on whether K satisfies (ND) or (CV), and it is no progress on whether the limit share exists.

**Status.** Theorem 1 and Corollary 2 are proved by hand. Two AI readers followed the first proof (Sections 3 and 4) line by line and found no gap. One independent blind AI referee then rebuilt every proof in the present text, found no false step and asked for ten repairs, which are applied. They concern an unproved side remark, small gaps in the writing, credits and wording, and have not been read again.

**Disclosure.** These results were discovered with AI research tools, directed by the author.

---

## 1. Setting

K is the word over {1,2} that begins with 1 and equals the sequence of its own run lengths. Put P(0) = 0, P(N) = K₁ + … + K_N, and M(N) = P(N)/N for N ≥ 1. P^h is the h-th iterate of P. As K is its own list of run lengths, the first P(N) letters of K are the first N runs. So M(P(N)) is the mean letter of K after N runs.

Among the first N letters there are P(N) − N letters 2. So the share of the 2s up to N is M(N) − 1, and the 2s have a limit share if and only if M(N) converges.

We use only two facts about P:

- (S) *steps:* 1 ≤ P(N+1) − P(N) ≤ 2.
- (G) *growth:* P(N) ≥ (4/3)N − 1. Indeed no three successive letters of K are 1s, so the first N letters contain at least ⌊N/3⌋ letters 2.

Write n_j = P^j(2): n₀ = 2, n₁ = 3, n₂ = 5, n₃ = 7, n₄ = 10. By (S) and P(2) = 3 > 2 this sequence is strictly increasing. The ratio of successive terms is n_{j+1}/n_j = M(n_j).

## 2. Results

> **(ND), no fixed fall:** limsup_{N→∞} [M(N) − M(P(N))] ≤ 0.
>
> **(CV):** n_{j+1}/n_j = P^{j+1}(2)/P^j(2) converges as j → ∞.

(ND) says: for each ε > 0 there are only finitely many N with M(P(N)) < M(N) − ε. Rises are allowed, and falls that tend to 0 are allowed.

> **Theorem 1.** The 2s of K have a limit share if and only if (ND) and (CV) hold. More precisely, assume (ND) and let c_* and c^* be the lower and the upper limit of n_{j+1}/n_j. Then exactly one of these holds.
> - (a) c_* = c^* = β, and M(N) → β along all N. The 2s have the share β − 1.
> - (b) c_* < c^*. For every β in [c_*, c^*] there are integers N_k → ∞ such that P(⌊tN_k⌋)/(tN_k) → β, uniformly for t in [1/H, H], for each H > 1. In particular the 2s have no limit share.

> **Corollary 2.** If (ND) holds and Σ_j max(0, M(n_j) − M(n_{j+1})) < ∞, then the 2s of K have a limit share.

So it is enough that the falls tend to 0 everywhere and have a finite sum along one orbit. This is a sufficient condition. We do not claim that it is necessary.

**What this does and does not say.**
- Each of (ND), (CV) follows at once from a limit share. So each is a necessary condition, and neither is stronger than the question. Together they are the question.
- We prove neither for K. We do not know whether K is in case (a), in case (b), or fails (ND).
- Theorem 1 says nothing about the value of the share. The value 1/2 would mean β = 3/2.
- *Which words.* The proof uses only (S) with some upper bound b in place of 2, (G) in the form P(N) ≥ aN − C with some a > 1 and some constant C, and one place s with P(s) > s in place of 2. Every infinite word over a finite set of positive integers that equals its own run lengths has these properties: its runs have length at most b, the largest letter, so any b+1 successive letters contain a letter ≥ 2. So the theorem, with "M(N) converges" in place of "limit share", holds for all such words. It cannot separate K from any of them.
- *(CV) cannot be dropped at this level of generality.* Put g(x) = x·(3/2 + (1/20)·sin(log log x)) for x ≥ 3. Its slope is 3/2 + (1/20)(sin(log log x) + cos(log log x)/log x), which lies in [1,2]. So ⌊g(N)⌋ has steps 1 and 2 and is, up to a constant, the function P of a word of 1s and 2s. As P(N) ≤ 2N, log log changes by O(1/log N) from N to P(N), so M(N) − M(P(N)) → 0 and (ND) holds. But M(N) does not converge. So (CV) fails, by Theorem 1 for this P. This word does not read itself. We do not claim that a word over {1,2} that equals its own run lengths can be in case (b).

## 3. Limits of the rescaled prefix sum

This section and the next give the proof of Theorem 1. A shorter proof of the equivalence, without limit maps, is in Section 5.

**The set 𝓕.** Let 𝓕 be the set of all maps F: [0,∞) → [0,∞) for which there are integers N_k → ∞ with

  F(t) = lim_k P(⌊tN_k⌋)/N_k, uniformly for t in each bounded interval.

By (S), for t < t′,

  t′ − t ≤ F(t′) − F(t) ≤ 2(t′ − t),  F(0) = 0,

and by (G) F(t) ≥ (4/3)t. So each F in 𝓕 is an increasing bijection of [0,∞), and F and its inverse are Lipschitz. We need four facts.

1. *Compactness.* Every sequence N_k → ∞ has a subsequence along which the limit exists. (Join the points (n/N_k, P(n)/N_k) by straight lines. By (S) the slopes are in [1,2]. Use the theorem of Arzelà and Ascoli.) The set 𝓕 is closed under uniform limits on bounded intervals: choose N_k along a diagonal.
2. *Scaling.* If F ∈ 𝓕 and c > 0, then t ↦ F(ct)/c is in 𝓕: use ⌊cN_k⌋ in place of N_k.
3. *Iterates.* Let N_k give F, let a_k be integers with a_k/N_k → t, and h ≥ 0. Then P^h(a_k)/N_k → F^h(t). For h = 1 this follows from the uniform convergence and (S); then use induction on h.
4. *Inverses.* If F_k → F in 𝓕, uniformly on bounded intervals, then F_k^h → F^h pointwise for every h ∈ ℤ, since the inverses are Lipschitz with constant 1.

For F ∈ 𝓕, t > 0 and h ∈ ℤ put

  m_h(t) = F^{h+1}(t)/F^h(t) ∈ [4/3, 2].

**Lemma 3 (squeeze).** *Fix F ∈ 𝓕. Suppose that the limits m_+(t) = lim_{h→∞} m_h(t) and m_−(t) = lim_{h→−∞} m_h(t) exist for all t > 0. Then neither depends on t.*

*Proof.* Let 0 < t < t′. Choose k ≥ 1 with t′ ≤ (4/3)^k t. Then t′ ≤ F^k(t). Each F^h, h ∈ ℤ, is increasing, and F^k(y) ≤ 2^k y for all y. So

  F^h(t) ≤ F^h(t′) ≤ F^{h+k}(t) = F^k(F^h(t)) ≤ 2^k F^h(t)  for all h ∈ ℤ.

So |h|^{−1}·log F^h(t) and |h|^{−1}·log F^h(t′) differ by at most (k log 2)/|h|. For h → ∞ the first tends to log m_+(t), because log F^h(t) = log t + Σ_{0≤i<h} log m_i(t). For h → −∞ it tends to −log m_−(t), because log F^h(t) = log t − Σ_{h≤i<0} log m_i(t). ∎

**Lemma 4.** *Assume (ND). For every F ∈ 𝓕 and t > 0 the sequence h ↦ m_h(t), h ∈ ℤ, is nondecreasing. If both its limits at some t₀ > 0 equal β, then F(t) = βt for all t.*

*Proof.* Let N_k give F. For t > 0 put N = ⌊tN_k⌋. Then M(N) → F(t)/t = m₀(t) and M(P(N)) → F²(t)/F(t) = m₁(t). By (ND), m₀(t) ≤ m₁(t). This holds for all t > 0. Apply it at F^h(t): m_h(t) = m₀(F^h(t)) ≤ m₁(F^h(t)) = m_{h+1}(t).
So both limits exist for every t. By Lemma 3 they do not depend on t, so they are β for every t. A nondecreasing sequence with both limits β is constant. So m₀(t) = β, that is F(t) = βt. ∎

## 4. Proof of Theorem 1 and Corollary 2

*The conditions are necessary.* If M(N) converges, then M(N) − M(P(N)) → 0, since P(N) → ∞. This is more than (ND). And (CV) is the convergence of M along the numbers n_j.

*Case (a).* Assume (ND) and n_{j+1}/n_j → β. Let N_k → ∞ be any sequence along which the limit F exists. Choose j = j(k) with n_j ≤ N_k < n_{j+1}. As n_{j+1} ≤ 2n_j, we have n_j/N_k ∈ [1/2, 1]. Pass to a subsequence with n_{j(k)}/N_k → t₀ ∈ [1/2, 1].
For h ≥ 0, n_{j+h}/N_k = P^h(n_j)/N_k → F^h(t₀) by fact 3. For h < 0, take a further subsequence along which n_{j+h}/N_k → x. By fact 3, F^{|h|}(x) = t₀, so x = F^h(t₀). So for all h ∈ ℤ

  m_h(t₀) = lim_k n_{j(k)+h+1}/n_{j(k)+h} = β.

By Lemma 4 F(t) = βt, so M(N_k) → F(1) = β. Every sequence N → ∞ has a subsequence of this kind. So M(N) → β along all N.

*Case (b).* Assume (ND) and c_* < c^*. First let c_* < β < c^*, and put β₁ = (c_* + β)/2. The sequence M(n_j) is ≥ β for infinitely many j and < β₁ for infinitely many j.
Let b be a late index with M(n_b) < β₁, and let i = i(b) < b be the last index before b with M(n_i) ≥ β. As b → ∞ along such indices, i(b) → ∞. Put ε_i = sup_{j≥i} max(0, M(n_j) − M(n_{j+1})). By (ND) ε_i → 0. From i to b the sequence falls by more than β − β₁ in b − i steps, each a fall of at most ε_i. So (b − i)·ε_i ≥ β − β₁, and b − i → ∞.
Let F be a limit along a subsequence of the numbers N = n_{i(b)}. Then m₀(1) = lim M(n_i) ≥ β. For each fixed h ≥ 1 we have i < i + h < b for late b, so M(n_{i+h}) < β, and m_h(1) ≤ β. By Lemma 4 the sequence m_h(1) is nondecreasing. So m_h(1) = β for all h ≥ 0.
Now let c_h = F^h(1) and G_h(t) = F(c_h t)/c_h. By facts 1 and 2 a subsequence of the G_h, h → ∞, has a limit G in 𝓕. For l ∈ ℤ and h + l ≥ 0, G_h^l(1) = F^{h+l}(1)/F^h(1). So the number m_l(1) formed for G_h is m_{h+l}(1) formed for F, which is β once h ≥ |l|. By fact 4 the numbers m_l(1) formed for G are β for all l ∈ ℤ. By Lemma 4 G(t) = βt.
So t ↦ βt is in 𝓕 for every β in the open interval (c_*, c^*). As 𝓕 is closed, this holds for β = c_* and β = c^* too. By the definition of 𝓕, this is the statement in (b); the uniformity on [1/H, H] follows from the uniform convergence on [0, H].
As c_* and c^* are both limit values of M, there is no limit share. So (a) and (b) exclude each other. ∎

*Proof of Corollary 2.* Put x_j = M(n_j) and f_j = max(0, x_j − x_{j+1}). The sequence x_j + Σ_{i<j} f_i is nondecreasing and bounded, so it converges. As Σ f_i converges, x_j converges. This is (CV). Use Theorem 1. ∎

**The other direction.** Let (NR), "no fixed rise", be limsup [M(P(N)) − M(N)] ≤ 0. Theorem 1 holds with (NR) in place of (ND). In Lemma 4 the sequences are then nonincreasing, with the same conclusion, and case (a) is unchanged. In case (b) put β₁ = (β + c^*)/2, take b with M(n_b) > β₁ and i the last index before b with M(n_i) ≤ β. Then m₀(1) ≤ β, m_h(1) ≥ β for h ≥ 1, and the sequence is nonincreasing, so it is β for h ≥ 0. The rest is the same. So if the ratios n_{j+1}/n_j converge and the 2s have no limit share, then K has fixed falls and also fixed rises, both at arbitrarily late N.

## 5. A direct proof of the equivalence

The following proof uses no limit maps. It gives case (a) of Theorem 1, so the equivalence, but not case (b).

Assume (ND) and n_{j+1}/n_j → β. Put ε_N = sup_{N′≥N} max(0, M(N′) − M(P(N′))). By (ND) ε_N → 0. Since P(N′) ≥ N′, we get for h ≥ i ≥ 0

  M(P^h(N)) ≥ M(P^i(N)) − (h − i)·ε_N.                (5.1)

Fix h ≥ 1. We use Π_{0≤i<h} M(P^i(N)) = P^h(N)/N.

*Upper bound.* By (5.1), used with i and 0 in place of h and i, M(P^i(N)) ≥ M(N) − i·ε_N ≥ M(N) − h·ε_N for 0 ≤ i < h. The smallest of these h factors is at most the h-th root of their product. So M(N) ≤ (P^h(N)/N)^{1/h} + h·ε_N. Choose j with n_j ≤ N < n_{j+1}. Then P^h(N) ≤ n_{j+h+1} and P^h(N)/N ≤ n_{j+h+1}/n_j → β^{h+1} as N → ∞. So

  limsup_N M(N) ≤ β^{1+1/h}.

*Lower bound.* Given N, let x be the largest integer with P^h(x) ≤ N, and y = P^h(x). By (S) P^h(x+1) ≤ y + 2^h, so y ≤ N < y + 2^h. As N → ∞ also x → ∞. We have P(N) ≥ P(y), so

  M(N) ≥ P(y)/(y + 2^h) ≥ M(y) − 2^{h+1}/y.

By (5.1) at x, M(y) ≥ M(P^i(x)) − h·ε_x for 0 ≤ i < h. The largest of these factors is at least the h-th root of their product y/x. So M(y) ≥ (y/x)^{1/h} − h·ε_x. Choose i with n_i ≤ x < n_{i+1}. Then y ≥ n_{i+h} and y/x ≥ n_{i+h}/n_{i+1} → β^{h−1}. So

  liminf_N M(N) ≥ β^{1−1/h}.

Let h → ∞: M(N) → β. ∎

## 6. Older results near this one

- **Hammam** [Ha, Proposition 5]: the 2s have the density ρ if and only if the 2s at even places have the density ρ(ρ+1) − 1/2. The paper states the equivalence, and its printed proof gives the direction from the density. The other direction holds too. Let x_n be the share of the 2s up to n. Then x_{P(n)}(1+x_n) = 1/2 + (number of 2s at even places up to n)/n + o(1). If the right side tends to ρ(1+ρ), then x_{P(n)} − ρ = ρ(ρ−x_n)/(1+x_n) + o(1). Every N is within 1 of some P(n), and ρ < 1, so limsup|x_n−ρ| ≤ ρ·limsup|x_n−ρ|, which is 0. This too is an equivalence with the existence of the density. Its condition is about the parity of places. It is not about falls and one orbit.
- **Bordellès and Cloitre** [BC] and **Steinsky** [St] have equivalent forms of density and of its value at one level: P(n) = 3n/2 + o(n), and the equality of the limits of several counting ratios. We know these two papers from detailed notes and did not reopen them.
- **Della Corte** [DC, Theorem 5] assumes that the density exists and gives conditions under which it is 1/2.
- **Our own earlier notes.** In [OM, Theorem 2(b)] and [RM, (4.3)] the density exists if and only if the mean letters of the rows K(P^j(2), P^{j+1}(2)] converge, under a condition on the expansion tree that is open. There the condition makes the tail of the argument easy: a prefix between two rows then has nearly the mean of a row. Theorem 1 replaces that condition by (ND). Earlier unpublished texts of ours contain related statements under other hypotheses. Nothing here depends on them.
- *Search.* We searched our own files and notes, the arXiv listing for "Kolakoski" and the web (27 December 2026, in English) for: density exists if and only if; iterated partial sums; running mean; one-sided condition, falls of the mean; growth ratio of iterated lengths; regular variation; squeeze of orbits; rescaled prefix sums; Golomb and other self-describing sequences. We found the equivalence of Theorem 1 nowhere. This is a statement about our search. It is no claim of priority.

## References

- [BC] O. Bordellès, B. Cloitre, *Bounds for the Kolakoski sequence*, J. Integer Seq. 14 (2011), Article 11.2.1.
- [DC] A. Della Corte, *Kolakoski sequence: links between recurrence, symmetry and limit density*, Open J. Discrete Appl. Math. 4 (2021), 29–44; [arXiv:2002.08306](https://arxiv.org/abs/2002.08306).
- [Ha] A. Hammam, *A necessary condition for the existence of the asymptotic density in Kolakoski sequence*, Turkish J. Anal. Number Theory 6(2) (2018), 57–60.
- [OM] J. Paglino, *One mean letter in every limit law of the Kolakoski sequence, under a condition on cancellation*, [structure/one-mean](../one-mean/NOTE.md).
- [RM] J. Paglino, *Density 1/2 and morphicity of the Kolakoski sequence, under a rate of cancellation*, [structure/rate-and-morphicity](../rate-and-morphicity/NOTE.md).
- [St] B. Steinsky, *A recursive formula for the Kolakoski sequence A000002*, J. Integer Seq. 9 (2006), Article 06.3.7.
