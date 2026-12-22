# Entropies of the finite-depth shifts around the smooth Kolakoski hull

**Author:** Johnny Paglino

**Abstract.** Let X_h be the shift of all two-sided words over {1,2} that can be replaced by their run-length sequence h times without leaving the alphabet {1,2}. These shifts of finite type decrease to the smooth hull X, whose entropy is 0. Let H_h be the topological entropy of X_h. We prove that the normalised entropy (3/2)^h H_h is *strictly* increasing in h. The gap (3/2)H_{h+1} − H_h is exactly the relative entropy rate between two natural laws on X_h: the law of maximal entropy, and the law of the run lengths read from a run start of a point drawn from the law of maximal entropy of X_{h+1}. We then ask how small the gap can be. It is at least 7·10⁻⁷e^{−7.02i} for at least one depth i in every window h ≤ i ≤ 2.585h + 2. At every single depth we have only a doubly exponential lower bound. An exponential bound at every depth would follow from one statement about closed walks in a finite graph, which is open. Strictness needs a periodic orbit whose mean letter is not 3/2. Over {2,4} it fails: there the normalised entropy is constant from depth 2 on. The weak inequality is immediate, and the thermodynamic method is standard. Nothing follows for the Kolakoski sequence K, for its density, or for the invariant laws of X.

**Status.** Proved. Theorem A and its corollary were checked by one independent reader; Proposition 5, Lemma 6, Theorems B and C and Proposition 9 by a second. A third independent reader then read the whole text blind, checked every proof, among them Theorem D with Lemmas 7 and 8 and the remark on tile lengths in §10, and reran the programs. All repairs are built in; the proof of Abramov's formula in §3 was supplied by the third reader and was checked once more when it was inserted. The second bound on A_h in Theorem C, the second bound in Lemma 8, the smaller base in Theorem D and the last remark on (Tile) in §7 use a published computer-assisted frequency bound, (N) in §6; nothing else does. The numbers in §9 are floating point, and no proof rests on them.

**Disclosure.** This result was discovered with AI research tools, directed by the author. The proofs were checked by independent AI referees, with the exception named above.

**Conventions.** Logarithms are natural, 0·log 0 = 0, and q = 3/2. |w| is the length of the word w. The complement exchanges 1 and 2.

---

## 1. Setting and results

**Shifts.** S is the left shift. X₀ = {1,2}^ℤ, and X_{h+1} is the set of x ∈ {1,2}^ℤ whose maximal runs all have length 1 or 2 and whose run-length sequence is in X_h. Each X_h is closed and invariant under S and under the complement, X_{h+1} ⊂ X_h, and ⋂X_h = X is the smooth hull. H_h is the topological entropy of X_h, so H₀ = log 2. Put

A_h = q^h H_h, gap_h = qH_{h+1} − H_h, so that A_{h+1} − A_h = q^h gap_h.

**Run starts.** Let B = {x ∈ X_{h+1} : x_{−1} ≠ x₀}. For x ∈ B let Δx ∈ X_h be the sequence of run lengths, (Δx)₀ being the length of the run that starts at 0. For an S-invariant law ν on X_{h+1} let Dν = Δ_*(ν(· | B)), a law on X_h (the Palm derivative of [SH, §0]).

**The laws in this note.** Every probability refers to one of these. A change of law is marked where it happens.

| name | definition | what is sampled |
|---|---|---|
| π_h, *site law* | the S-invariant law on X_h of maximal entropy (unique, Lemma 4) | a site |
| Dπ_{h+1}, *run-start law* | π_{h+1} conditioned on the origin being a run start, then the run lengths are listed; a law on X_h | a run |
| f_h, *tile law* | π_h conditioned on the origin being the start of a depth-h tile, then read as (phase, letter), §4 | a tile |
| excursion law | the Markov chain of f_h, started at one fixed phase and stopped at its first return; used only to show that a walk exists, §5 | a closed walk |

The uniform average over phases in §6 is counting, not a law of sites. No law here is a law of positions or factors of K.

**Relative entropy.** For laws ρ, μ on X_h let R_n(ρ‖μ) = Σ_{|w|=n} ρ[w] log(ρ[w]/μ[w]), where [w] = {x : x₀…x_{n−1} = w}, and let R(ρ‖μ) = lim R_n(ρ‖μ)/n if the limit exists.

**What is immediate.** By (5) below, H_{h+1} is the maximum of h(ρ)/∫x₀dρ over the invariant laws ρ on X_h. The law ρ = π_h has mean letter 3/2 by symmetry, so H_{h+1} ≥ (2/3)H_h at once. Counting gives the same: in each complementary pair of n-words of X_h one word has letter sum at most 3n/2, and distinct words have distinct expansions, which are words of X_{h+1} of length at most 3n/2. So the content of the first theorem is the strict sign at every depth and the exact value of the gap.

**Theorem A.** For every h ≥ 0:
- (a) X_h is an irreducible shift of finite type, sup_ρ(h(ρ) − H_{h+1}∫x₀dρ) = 0 over the S-invariant laws ρ on X_h, and Dπ_{h+1} is the only law that attains the supremum. It is ergodic with full support on X_h.
- (b) There are N ≥ 1 and a constant α, depending on h, with R_{N+k}(π_h‖Dπ_{h+1}) = α + k·gap_h for all k ≥ 0. So the rate exists, and **R(π_h‖Dπ_{h+1}) = (3/2)H_{h+1} − H_h**.
- (c) This number is positive.

**Corollary.** (a) (3/2)^h H_h = log 2 + Σ_{j<h}(3/2)^j R(π_j‖Dπ_{j+1}), which is strictly increasing in h. In particular H_h ≥ (2/3)^h log 2.
(b) Let m_h = ∫x₀ d(Dπ_{h+1}) be the mean run length under the run-start law. Then m_h < 3/2 = ∫x₀ dπ_h. So the density of run starts under the site law π_{h+1}, which is 1/m_h, is greater than 2/3.
(c) In the other direction, R(Dπ_{h+1}‖π_h) = H_h − m_hH_{h+1} > 0.

**Theorem B (an exponential price, at depths with bounded ratios).** For every h ≥ 1 there is j with h ≤ j ≤ (1 + log₂3)h + 2 and

A_{j+1} − A_h ≥ 5·10⁻⁶e^{−6h}.

Hence some i with h ≤ i ≤ j has gap_i ≥ 7·10⁻⁷e^{−7.02h} ≥ 7·10⁻⁷e^{−7.02i}.

So sup_j A_j − A_h ≥ 5·10⁻⁶e^{−6h} for *every* h, but the bound for a single gap holds for some depth in each window, and the theorem does not say which.

**Theorem C (every depth).** There is C with gap_h ≥ exp(−C·2^h·A_h) for all h ≥ 1. Moreover A_h ≤ (9/8)^{h−1}A₁, and for every κ > 1.5/1.49992 there is C_κ with A_h ≤ C_κκ^h.

**Theorem D (every depth, a smaller base).** Any two phases of depth j are joined, in the direction of the edges of the phase graph, by a (possibly empty) word of at most 7·2^{j/2} letters. Consequently there is C with gap_h ≥ exp(−Cρ^h) for all h ≥ 1, where ρ = 5√2/4 = 1.7677…; and for every ρ > √2·1.50008/1.49992 = 1.41436… this holds with a constant C_ρ.

Theorems C and D are doubly exponential. Whether gap_h ≥ e^{−Ch} for all h is open; Proposition 9 in §7 gives a sufficient condition.

**Remark (a third law).** Draw x from π_{h+1} *without* conditioning on B, and list the lengths from the run that contains 0. The law on X_h is then size-biased: it is (x₀/m_h)·Dπ_{h+1} [SH, §0]. It is not S-invariant, since x₀ is not constant and Dπ_{h+1} is ergodic with full support. Its density lies between 1/m_h and 2/m_h. So R_n(π_h‖·) changes only by the constant −∫log(x₀/m_h)dπ_h, and the rate is the same; the law and its mean letter are not.

## 2. Phases

For a finite word u = a₁…a_k over {1,2} and a colour c let E(u;c) be the word with k runs of lengths a₁, …, a_k in alternating colours, the first in colour c. Let Q_h = {1,2}^h; its elements t = (t₁,…,t_h) are the *phases*. Put W₀(u) = u and W_i(u;t) = E(W_{i−1}(u;t);t_i). The word W_h(u;t) is the h-fold expansion of u with colours t; if u is one letter we call it a *tile* of depth h. Let L_i(u;t) = |W_i(u;t)|. Let θ_u t be the phase whose i-th coordinate is t_i, complemented L_{i−1}(u;t) times. Since E(uv;c) = E(u;c)E(v;c′), with c′ equal to c complemented |u| times, induction on i gives

W_h(uv;t) = W_h(u;t)W_h(v;θ_u t), θ_{uv} = θ_v∘θ_u. (1)

Each θ_a (a = 1,2) is a bijection of Q_h, since t₁, t₂, … are recovered one after the other. As E(a;c) = c^a, for t = (c,s) with s ∈ Q_{h−1} we have

θ_a(c,s) = (3−c, θ_c^a(s)). (2)

So θ₁, θ₂ are the two generators of the run-length decoding group studied in [Mac, GS], here acting on strings of length h. Three facts are used all the time.

- (3a) L_i(u;t) depends only on t₁, …, t_{i−1}, because |W_i| is the letter sum of W_{i−1}. So L_{h+1} is defined on Q_h, and L_h(2;t) ≥ L_h(1;t), because for h ≥ 1 the row W₁ of the letter 2 is t₁t₁, which begins with the row t₁ of the letter 1.
- (3b) θ_u t agrees with t in the coordinate i if and only if L_{i−1}(u;t) is even. The first i coordinates of θ_u t depend only on the first i coordinates of t.
- (3c) For i ≥ 1, complementing t_i complements W_i(u;t). So the two values of L_{i+1}(u;·) for the two choices of t_i add up to 3L_i(u;t).

**Lemma 1 (connectivity; [Sh, Theorem 2.3], with a shorter proof).** For h ≥ 0 and t, t′ ∈ Q_h there is a nonempty word u with θ_u t = t′.

*Proof.* The θ_a are permutations of a finite set, so inverses are positive powers, and it is enough that the group generated by θ₁, θ₂ is transitive on Q_h (for t = t′ take a power of θ₁ that is the identity). h = 0 is trivial. Assume the claim for h. On Q_{h+1}, by (2), the word ab maps (1,s) to (1, θ₂^bθ₁^a s). Taking the words 11 and 21, the group acting on the tails s contains (θ₂θ₁)⁻¹(θ₂θ₁²) = θ₁, hence also θ₂. By induction it is transitive on {1}×Q_h. Finally θ₁ exchanges {1}×Q_h and {2}×Q_h. ∎

The *phase graph* of depth h has the vertices Q_h and the labelled edges (t,a): t → θ_a t, a ∈ {1,2}. By Lemma 1 it is strongly connected. Every vertex has two edges in and two edges out.

**Lemma 2 (an odd period).** For every h ≥ 0 there are x ∈ X_h and an odd p with S^p x = x. Hence (x₀+…+x_{p−1})/p ≠ 3/2.

*Proof.* Fix t ∈ Q_h. Lemma 1 at depth h+1 gives a nonempty u with θ_u(t,1) = (t,2). The first h coordinates say θ_u t = t. The last says that p = L_h(u;t) is odd, by (3b). By (1) the two-sided periodic word with period block W_h(u;t) is the h-fold expansion of the periodic word with block u, the phase being t at each copy of u. So it lies in X_h. The sum of p letters is an integer, and 3p/2 is not. ∎

**Lemma 3.** X_h is a shift of finite type, and for any words v, w occurring in X_h some point of X_h contains v and, later and disjoint from it, w.

*Proof.* Finite type (known, [FF, Lemma 4.4]): X₀ is. If X_h is given by a set F of forbidden words of one length N, then x ∈ X_{h+1} exactly when x avoids 111 and 222 and, for each run start i, the lengths of the N runs from i on, which are determined by x_{i−1}…x_{i+2N}, do not form a word of F. This is a finite local rule.

Connection: listing run lengths h times, starting at run starts, writes any x ∈ X_h as a translate of a concatenation …W_h(a_k;t^k)W_h(a_{k+1};t^{k+1})… with a_k ∈ {1,2} and t^{k+1} = θ_{a_k}t^k. Conversely each such concatenation, with arbitrary a_k, is in X_h. So v lies in some W_h(u;t) and w in some W_h(u′;t′). By Lemma 1 there is a nonempty u″ with θ_{u″}(θ_u t) = t′. Then W_h(uu″u′;t) contains v and later w. It extends to a point of X_h by adding letters on both sides of uu″u′ (to the left use that θ₁ is a bijection). ∎

So for N large enough X_h is the set of two-sided paths in a strongly connected finite graph Γ: the vertices are the N-words of X_h, the edges its (N+1)-words, from first N letters to last N letters. Fix such an N = N(h).

## 3. Proof of Theorem A

**Lemma 4 (standard; proof included).** For s ≥ 0 let Γ_s(u,v) = e^{−su₁} if u → v is an edge of Γ (u₁ is the first letter of u) and 0 otherwise. Let λ_s be the Perron root of Γ_s and l, r > 0 its left and right Perron vectors, Σl_ur_u = 1. For every S-invariant ρ on X_h, h(ρ) − s∫x₀dρ ≤ log λ_s, with equality for exactly one ρ, called μ_s. It is ergodic with full support. For a word w of length N+k occurring in X_h, with first and last N-words u and v,

μ_s[w] = l_ur_vλ_s^{−k}e^{−s(w₁+…+w_k)}. (4)

*Proof.* Γ_s is irreducible. p(u,v) = Γ_s(u,v)r_v/(λ_sr_u) is an irreducible stochastic matrix with stationary vector l_ur_u, and its Markov law μ_s satisfies (4). Given ρ, let U be the N-word at 0, V the N-word at 1, and g(v) = ρ(V = v | x_i, i < N). Then h(ρ) = −∫Σ_vg(v)log g(v)dρ. By invariance ∫(log r_V − log r_U)dρ = 0, so ∫Σ_vg(v)log p(U,v)dρ = −s∫x₀dρ − log λ_s. Adding, h(ρ) − s∫x₀dρ − log λ_s = ∫Σ_vg(v)log(p(U,v)/g(v))dρ ≤ 0 by Jensen's inequality, as g is carried by the edges out of U. Equality holds if and only if g = p(U,·) almost surely, that is, if ρ is a stationary Markov law with transition matrix p. There is only one. ∎

At s = 0 this gives λ₀ = e^{H_h} (variational principle) and the uniqueness of the law of maximal entropy π_h = μ₀. The complement preserves X_h, commutes with S and preserves entropy, so it fixes π_h. Hence ∫x₀dπ_h = 3/2.

**The tower.** Let ν be S-invariant on X_{h+1}. *(Change of law: from sites of X_{h+1} to runs.)* The map x ↦ (Δx, x₀) is a homeomorphism of B onto X_h × {1,2}. It carries the first return map S_B to (y,c) ↦ (Sy, 3−c), and the return time is y₀ ∈ {1,2}. So:

1. Dν is S-invariant, and 1 = ν(B)∫y₀d(Dν).
2. Every invariant law ρ on X_h is Dν for some ν: take ρ ⊗ (fair colour) and build the tower over it.
3. h(ν) = ν(B)·h(ν(·|B), S_B). This is Abramov's formula [Ab]; the case needed is proved at the end of this list. Also h(ν(·|B), S_B) = h(Dν): the colours alternate, so given the lengths the whole colour sequence is fixed by one bit, and this adds at most log 2 to the entropy of n letters. Hence

h(ν) = h(Dν)/∫y₀d(Dν). (5)

*Proof of the formula.* Let ν be an S-invariant law on a subshift, let B be closed and open with bounded return time r, and suppose B meets every orbit. Put m = ν(·|B). Let P be a finite partition of B into closed and open sets, such that r is constant on each of them and the P-names of x, S_Bx, …, S_B^{k−1}x determine x₀…x_{n−1}, where n = r(x)+…+r(S_B^{k−1}x). Then P generates for S_B. Let P_k(x) be the set of points of B with the same k names as x. Names are read in windows of bounded radius, so for some R and all k

ν[x_{−R}…x_{n+R}] ≤ ν(B)m(P_k(x)) ≤ ν[x₀…x_{n−1}],

where the first cylinder is placed at −R. If ν is ergodic, so is m. Take −(1/n)log and let k → ∞. By the Shannon–McMillan–Breiman theorem for S the two outer terms tend to h(ν) for almost every x ∈ B, and by the same theorem for S_B, with n/k → ∫r dm = 1/ν(B), the middle one tends to ν(B)h(m, S_B). For general ν integrate over the ergodic components ν_ω: entropy is affine, and m is the average of the laws ν_ω(·|B) with weights ν_ω(B)/ν(B). Here P is given by (y₀, x₀); in §4, for B_h, it is given by (a₀, t). ∎

*Proof of (a).* By 2, (5) and the variational principle, H_{h+1} = max_ρ h(ρ)/∫x₀dρ over the invariant laws ρ on X_h. (Irreducibility is not used here.) Equivalently max_ρ(h(ρ) − H_{h+1}∫x₀dρ) = 0, and ρ = Dπ_{h+1} attains it. By Lemma 4 with s = H_{h+1}: λ_s = 1 and Dπ_{h+1} = μ_s. The rest of (a) is Lemma 3. ∎

Taking any ρ with h(ρ) = H_h gives H_{h+1} ≥ H_h/2, so all H_h are positive.

*Proof of (b).* Let l, r be the vectors in (4) for μ_s = Dπ_{h+1}, where s = H_{h+1} and λ_s = 1, and l⁰, r⁰ those for π_h = μ₀, where λ₀ = e^{H_h}. Both laws charge exactly the words that occur in X_h. For such a word w of length N+k with end vertices u, v,

log(π_h[w]/Dπ_{h+1}[w]) = log(l⁰_u/l_u) + log(r⁰_v/r_v) − kH_h + H_{h+1}(w₁+…+w_k).

Average over the *site law* π_h. By invariance the first two terms have the mean α = Σ_uπ_h[u](log(l⁰_u/l_u) + log(r⁰_u/r_u)), which does not depend on k, and the last has the mean (3/2)kH_{h+1}. So R_{N+k} = α + k·gap_h. ∎

*Proof of (c).* R_n ≥ 0, so the rate is ≥ 0. Suppose (3/2)H_{h+1} = H_h. Then h(π_h) − H_{h+1}∫x₀dπ_h = 0, so π_h = Dπ_{h+1} by uniqueness in (a). Let x and p be as in Lemma 2, u the N-word of x at 0 and σ = x₀+…+x_{p−1}. For the word x₀…x_{N+jp−1}, which begins and ends with u, (4) for the two equal laws gives

l⁰_ur⁰_ue^{−jpH_h} = l_ur_ue^{−jσH_{h+1}} for all j ≥ 0.

Hence pH_h = σH_{h+1}. With H_h = (3/2)H_{h+1} and H_{h+1} > 0 this gives σ = 3p/2, which is not an integer. ∎

*Proof of the Corollary.* (a) Multiply (b) at depth j by (3/2)^j and add. (b) By (c), π_h ≠ Dπ_{h+1}, so h(Dπ_{h+1}) < H_h by uniqueness of π_h, and h(Dπ_{h+1}) = m_hH_{h+1} by (5). So m_hH_{h+1} < H_h < (3/2)H_{h+1}. The density is item 1 above. (c) The computation for (b), averaged over the run-start law instead, gives the rate H_h − m_hH_{h+1}, which is positive by (b). ∎

**The first case.** For h = 0 everything is explicit. With φ the golden ratio, H₁ = log φ, π₀ is the fair coin, Dπ₁ is Bernoulli with masses φ⁻¹, φ⁻² on 1, 2, and the gap is (3/2)log φ − log 2 = 0.02867….

## 4. One unbalanced walk pays

**Balance.** For i ≥ 0 let M_i(u;t) = 2L_{i+1}(u;t) − 3L_i(u;t), an integer. For i ≥ 1 it changes sign when t_i is complemented, by (3c). A *closed walk* at t ∈ Q_h is a nonempty word u with θ_u t = t. It is *balanced at depth h* if M_h(u;t) = 0. If L_h(u;t) is odd then so is M_h(u;t), and the walk is unbalanced.

**The tower over depth-h tiles.** *(Change of law: from sites of X_h to tiles of depth h.)* Let Z_h = {1,2}^ℤ × Q_h and F(a,t) = (Sa, θ_{a₀}t). Send (a,t) to the point of X_h that is the concatenation of the tiles W_h(a_k;t^k), t^{k+1} = θ_{a_k}t^k, t⁰ = t, with the origin at the start of the tile k = 0. This is a homeomorphism of Z_h onto the closed and open set B_h of points whose origin is a run start at each of the h levels of decoding: t_h is the letter at the origin, t_{h−1} the letter at the origin of the run-length row, and so on. The first return map of S to B_h is F, with return time L_h(a₀;t). Every orbit meets B_h, since tile lengths are bounded for fixed h. As in §3, conditioning on B_h is a bijection from the S-invariant laws ν on X_h to the F-invariant laws m on Z_h, and h(ν) = h(m)/∫L_h(a₀;t)dm by the formula proved in §3. So

H_h = max_m h(m)/∫L_h(a₀;t)dm. (6)

**The tile law.** Let Π_s(t,t′) = Σ_{a: θ_at=t′}e^{−sL_h(a;t)}, a matrix on Q_h, irreducible by Lemma 1. As in Lemma 4, now with labelled edges, max_m(h(m) − s∫L_hdm) is the logarithm of the Perron root of Π_s and is attained by one law only. By (6) the root is 1 at s = H_h, and the law is that of π_h conditioned on B_h. Let l, r > 0 be the left and right eigenvectors for s = H_h with Σ_tl(t)r(t) = 1. The probability of the edge (t,a) at the origin is then

f_h(t,a) = l(t)e^{−H_hL_h(a;t)}r(θ_at). (7)

Put μ_h(t) = f_h(t,1)+f_h(t,2) = l(t)r(t) and p_h(a|t) = f_h(t,a)/μ_h(t). For a closed walk u at t the factors r cancel, so

−Σ log p_h over the edges of u, with multiplicity, = H_hL_h(u;t). (8)

For h ≥ 1, L_h(a;t) does not depend on t_h, and θ_a commutes with complementing t_h. By uniqueness of the law,

f_h is invariant under complementing t_h (h ≥ 1). (9)

Finally let E_h = Σf_h(t,a)L_h(a;t) be the mean tile length under the tile law. By (6) E_h = h(m)/H_h ≤ log 2/H_h, as each phase has two outgoing edges. Since A_h ≥ A₀ = log 2,

E_h ≤ q^h. (10)

**Proposition 5 (one walk pays).** Let 0 ≤ h ≤ j, s ∈ Q_j, and let u be a word of N ≥ 1 letters with θ_us = s in Q_j. Suppose M_i(u;s) = 0 for h ≤ i < j and M_j(u;s) < 0. Suppose every edge (t,a) of the phase graph of depth h that u uses, started at the first h coordinates of s, has f_h(t,a) ≥ δ > 0. Then

A_{j+1} − A_h ≥ δ·2^{h−j}·A_h²(2/3)^{2j+2}/(16N²).

For j ≥ 1 the sign of M_j is no restriction. Complementing s_j changes the sign of M_j, and it changes neither the earlier balances nor the closing of the walk ((3a), (3b)). If j > h it does not touch the edges of depth h, and if j = h it replaces them by edges with the same f_h, by (9).

*Proof.* *Flows.* A stationary flow on the edges of Q_j is a function g ≥ 0 of the edges (s′,a) for which inflow equals outflow at every phase. Put g(s′) = Σ_ag(s′,a), and

Ent(g) = −Σg(s′,a)log(g(s′,a)/g(s′)), Λ(g) = Σg(s′,a)L_{j+1}(a;s′).

Both are homogeneous of degree 1. If g has total mass 1 it is the edge law of a stationary Markov chain, that is, of an F-invariant law on Z_j of entropy Ent(g). Its product with a fair letter t_{j+1} is an F-invariant law on Z_{j+1} of the same entropy with mean tile length Λ(g). By (6), H_{j+1} ≥ Ent(g)/Λ(g) for every nonzero stationary flow g. *(These are competitors; they are laws of tiles.)*

*Lift.* For s′ = (t,τ) ∈ Q_j with t ∈ Q_h put g₀(s′,a) = f_h(t,a)2^{−(j−h)}. This flow is stationary, because θ_a on Q_j is a bijection over the bijection θ_a on Q_h. Its transition probabilities are p_h(a|t), so Ent(g₀) = H_hE_h. Under g₀ the letters s′_{h+1}, …, s′_j are fair and independent of (t,a). If h ≥ 1, t_h is fair given a and the other coordinates of t, by (9). Averaging L_{j+1}(a;s′) over s′_j, then s′_{j−1}, …, then s′_h gives a factor 3/2 each time, by (3a) and (3c). So Λ(g₀) = q^{j+1−h}E_h. For h = 0 the average over s′₀ is replaced by the mean of a under the fair law f₀, which is 3/2 = qE₀. With

V := H_hq^{−(j+1−h)} = A_h(2/3)^{j+1} we have Ent(g₀) = VΛ(g₀).

*Adding the walk.* Let n(s′,a) be the number of times that u, started at s, uses the edge (s′,a). This is a stationary flow of mass N. Let λ = L_h(u;s). Since M_i(u;s) = 0 for h ≤ i < j, L_j(u;s) = q^{j−h}λ, so

Λ(n) = L_{j+1}(u;s) = q^{j+1−h}λ − ½|M_j(u;s)| ≤ q^{j+1−h}λ − ½.

For η ≥ 0 let ψ(η) = Ent(g₀+ηn). By (8), ψ′(0) = −Σn log p_h = H_hλ (the derivatives of the masses cancel). Next

ψ″(η) = −Σ_{s′,a}n(s′,a)²/(g₀+ηn)(s′,a) + Σ_{s′}n(s′)²/(g₀+ηn)(s′) ≥ −Σn²/g₀ ≥ −β, β := N²2^{j−h}/δ,

where the sums run over the edges and phases used by u; there g₀ ≥ δ2^{−(j−h)}, and Σn² ≤ N². As Vq^{j+1−h} = H_h, the terms with λ cancel, and

ψ(η) − VΛ(g₀+ηn) ≥ η(H_hλ − Vq^{j+1−h}λ) + ηV/2 − η²β/2 = ηV/2 − η²β/2.

*Choice of η.* Take η = V/(2β). The right side is V²/(8β). By (10) an edge with f_h ≥ δ has tile length at most q^h/δ, so λ ≤ Nq^h/δ. As V ≤ H_h ≤ log 2 < 1, ηλ ≤ (δ/(2N²))(Nq^h/δ) ≤ q^h. So Λ(g₀+ηn) ≤ q^{j+1−h}(E_h+ηλ) ≤ 2q^{j+1}. Thus

H_{j+1} ≥ ψ(η)/Λ(g₀+ηn) ≥ V + V²/(16βq^{j+1}).

Multiply by q^{j+1}: A_{j+1} ≥ A_h + V²/(16β), which is the claim. ∎

## 5. Halving, and proof of Theorem B

**Lemma 6 (halving).** Let h ≥ 1 and let u be a closed walk at t ∈ Q_h. Extend t by any letters t_{h+1}, t_{h+2}, …. There is a least j ≥ h with M_j(u;t) ≠ 0. The walk closes in Q_j, 2^{j−h} divides L_h(u;t), and so j − h ≤ log₂L_h(u;t).

*Proof.* Suppose M_i(u;t) = 0 for h ≤ i < k. Then L_{i+1} = (3/2)L_i, so L_i is even for these i, and L_k = (3/2)^{k−h}L_h is a positive integer. Hence 2^{k−h} divides L_h. This bounds k and gives the existence of j. By (3b) the coordinate i+1 closes when L_i is even, so u closes in Q_j. ∎

*Proof of Theorem B.* Let h ≥ 1. Choose t⁰ ∈ Q_h with μ_h(t⁰) ≥ 2^{−h}. *(Change of law: from the tile law to excursions.)* Run the chain p_h from t⁰ until its first return to t⁰. Let u be the word read, N its length and λ = L_h(u;t⁰). For a function G ≥ 0 of the edges, the expected sum of G over one excursion is Σf_hG/μ_h(t⁰) ≤ 2^hΣf_hG. So:

- 𝔼N ≤ 2^h, and P(N > 4·2^h) ≤ 1/4;
- 𝔼λ ≤ 2^hE_h ≤ 3^h by (10), and P(λ > 4·3^h) ≤ 1/4;
- with δ = 2^{−2h−3}, the expected number of uses of edges with f_h < δ is at most 2^h·2^{h+1}·δ = 1/4.

With probability at least 1/4 none of the three bad events occurs. Fix such a u. By Lemma 6 there is j with j − h ≤ log₂(4·3^h) = 2 + h log₂3 to which Proposition 5 applies, after complementing t_j if necessary. With A_h ≥ log 2,

A_{j+1} − A_h ≥ 2^{−2h−3}·2^{h−j}·(log 2)²(4/9)^{j+1}/(16·16·4^h) = (4/9)(log 2)²·2^{−11}·2^{−3h}(2/9)^j.

Since j ≤ (1 + log₂3)h + 2, this is at least 5.14·10⁻⁶·e^{−5.968h} ≥ 5·10⁻⁶e^{−6h}.

*The single gap.* The left side is Σ_{i=h}^{j}q^igap_i ≤ 3q^j·max gap_i, and q^j ≤ (9/4)e^{1.0482h}. Hence max gap_i ≥ (5.14·10⁻⁶/6.75)e^{−(5.968+1.0482)h} ≥ 7·10⁻⁷e^{−7.02h}. ∎

## 6. Every depth: Theorems C and D

**A lower bound along a walk.** Let u be a closed walk at t⁰ ∈ Q_h, where μ_h(t⁰) ≥ 2^{−h}, and let λ = L_h(u;t⁰). For any word w and phase x, r(x) ≥ e^{−H_hL_h(w;x)}r(θ_wx) and l(θ_wx) ≥ e^{−H_hL_h(w;x)}l(x), because l, r are eigenvectors of Π_s at s = H_h for the eigenvalue 1. Split u at one of its edges e. With (7),

f_h(e) ≥ l(t⁰)r(t⁰)e^{−H_hλ} ≥ 2^{−h}e^{−H_hλ}. (11)

*Proof of Theorem C.* By Lemma 1 at depth h+1 there is a path in the phase graph of Q_{h+1} from (t⁰,1) to (t⁰,2). Take it without repeated vertices, with word u. In Q_h it is a closed walk at t⁰ with N ≤ 2^{h+1} letters, and L_h(u;t⁰) is odd by (3b), so M_h ≠ 0. Every phase of Q_{h+1} is left at most once. The average of L_h(2;t) over all phases is 2q^{h−1} by (3c). *(This is counting over phases, and it is used only as an upper bound for one path.)* So

λ ≤ 2Σ_{t∈Q_h}L_h(2;t) = 2·2^h·2q^{h−1} = (8/3)3^h, and H_hλ ≤ (8/3)2^hA_h.

By (11) all edges of the walk have f_h ≥ δ := 2^{−h}exp(−(8/3)2^hA_h). Proposition 5 with j = h, after complementing t_h if necessary, gives q^hgap_h ≥ δA_h²(2/3)^{2h+2}/(16·4^{h+1}). As A_h ≥ log 2, all other factors are absorbed in exp(−C·2^hA_h).

*Growth of A_h.* By (5), H_{i+1} = h(ρ)/∫x₀dρ for some invariant ρ on X_i, and h(ρ) ≤ H_i. For i ≥ 1 there is no 111 in X_i, so every invariant law on X_i gives the letter 2 mass at least 1/3, and ∫x₀dρ ≥ 4/3. So A_{i+1} ≤ (9/8)A_i for i ≥ 1. For the second bound let ĝ_i be the largest value of |ρ(x₀=2) − ½| over the invariant laws on X_i. The X_i decrease to X, so by compactness ĝ_i decreases to the corresponding value ĝ for X, and

(N) ĝ ≤ 0.00008.

This is a computer-assisted bound of Chvátal and Nilsson; how it applies to every invariant law on X is explained in [TT, §3]. The same bound for all smooth words is stated in [CH, Proposition 5.1]. We have not rerun the computation. As A_{i+1} ≤ A_i·1.5/(1.5−ĝ_i), the claim follows. ∎

**Lemma 7 (directed diameter).** Any two phases of Q_j are joined, in the direction of the edges, by a (possibly empty) word of at most 7·2^{j/2} letters.

*Proof.* *Step 1, switches.* Let w be a word that closes every phase of Q_k. Then w² closes every phase of Q_{k+2}, and

L_{k+2}(w²;t) ≡ L_k(w;t)L_{k+1}(w;t) mod 2. (12)

Indeed L_k and L_{k+1} depend on t₁, …, t_k only, so they double when w is read twice, and the coordinates k+1 and k+2 close by (3b). After the first w the coordinate t_{k+1} has been complemented L_k(w;t) times. If L_k(w;t) is even, L_{k+2} doubles. If it is odd, the two halves add up to 3L_{k+1}(w;t) by (3c).

Put s_{2i} = 1^{2^i} and s_{2i+1} = (12)^{2^i}, so s_{k+2} = s_k². By induction s_k closes every phase of Q_k (for k = 1, L₀(12) = 2). It has at most √2·2^{k/2} letters. We construct a sequence ξ = ξ₁ξ₂… with

L_k(s_k;ξ) odd for all k ≥ 0. (13)

L₀(s₀) = 1, L₁(s₁) = 3 and L₁(s₀) = 1 are odd, so L₂(s₂) is odd by (12), whatever ξ is. Let k ≥ 1 and suppose that ξ₁, …, ξ_{k−1} are chosen and L_k(s_k;ξ) is odd. By (3c) complementing t_k changes the parity of L_{k+1}(s_k;·), so there is exactly one letter ξ_k with L_{k+1}(s_k;ξ) odd. Then L_{k+2}(s_{k+2};ξ) is odd by (12). Its parity depends on ξ₁, …, ξ_k only. This proves (13) by induction. By (3b), s_k fixes ξ₁…ξ_k and complements the coordinate k+1.

*Step 2, from ξ to anywhere.* Let z ∈ Q_j, and let u take ξ to a phase that agrees with z in the coordinates 1, …, k. If it does not agree in the coordinate k+1, then s_ku does: s_k complements the coordinate k+1 of ξ and fixes the earlier ones, and L_k(u;·) does not depend on the coordinate k+1. So z is reached from ξ by a word of at most Σ_{k<j}√2·2^{k/2} < 3.42·2^{j/2} letters.

*Step 3, reversal.* Let t̄ be t with all coordinates complemented, and ũ the word u reversed. If θ_ut = t′, then W_i(ũ;t̄′) is the reversal of W_i(u;t) for every i. This is by induction on i, because the last letter of W_i(u;t) is the complement of t′_i. Hence θ_ũt̄′ = t̄. So: (i) every phase y reaches ξ̄, by reversing a path from ξ to ȳ; (ii) s̃_k fixes the first k coordinates of ξ̄ and complements the next one, so Step 2 holds from ξ̄ as well. Going from y to ξ̄ and from there to z takes at most 6.84·2^{j/2} letters. ∎

**Lemma 8 (long tiles).** Let T_h = max_tL_h(2;t). Then T_h ≤ C(5/3)^h, and for every κ′ > 1.50008/1.5 there is C with T_h ≤ C(1.5κ′)^h.

*Proof.* L_{h+1}(2;t) is the letter sum of W_h(2;t), a word of X_h. For h ≥ 1 it has no 111 or 222, so a word of n letters has at most (2n+2)/3 letters 2, and T_{h+1} ≤ (5/3)T_h + 2/3. This gives the first bound. For the second, by (N) and compactness there are i and n₀ such that every word of at least n₀ letters occurring in X_i has mean letter at most 1.5κ′. Otherwise, for every i, a weak limit of the empirical laws on longer and longer words would be an invariant law on X_i with mean letter at least 1.5κ′, and a limit of these laws as i → ∞ would be one on X, against (N). The least length of W_h(2;t) over t tends to infinity: L₃ ≥ 3, and a word of X_h (h ≥ 1) with at least three letters contains a 2, so its letter sum exceeds its length. Hence T_{h+1} ≤ 1.5κ′T_h for all large h. ∎

*Proof of Theorem D.* Repeat the proof of Theorem C with a path from (t⁰,1) to (t⁰,2) of N ≤ 7·2^{(h+1)/2} < 10·2^{h/2} letters, which exists by Lemma 7. Now λ ≤ N·T_h, so H_hλ ≤ 10·2^{h/2}·T_h·(2/3)^hA_h. With T_h ≤ C(5/3)^h and A_h ≤ C(9/8)^h this is at most C′(√2·5/4)^h. With the two bounds that use (N) it is at most C′(√2κκ′)^h for any κ > 1.5/1.49992 and κ′ > 1.50008/1.5. The rest of the proof is unchanged. ∎

## 7. What would give an exponential bound at every depth

**Proposition 9.** Suppose

**(L)** there is C such that for every h ≥ 1 some closed walk u in the phase graph of depth h has M_h(u) ≠ 0 and uses only edges (t,a) with f_h(t,a) ≥ e^{−Ch}.

Then gap_h ≥ e^{−C′h} for all h ≥ 1. Condition (L) follows from the two conditions together:
- (Dir) there is D such that any two phases of Q_h are joined, in the direction of the edges, by a word of at most Dh letters, for all h ≥ 1;
- (Tile) sup_hH_hT_h < ∞, where T_h = max_tL_h(2;t).

*Proof.* Inside the graph of the edges with f_h ≥ δ = e^{−Ch} the given walk splits into simple closed walks. M_h is additive, so one of them is unbalanced, and it has N ≤ 2^h letters. Proposition 5 with j = h gives the bound. For the second claim take t⁰ with μ_h(t⁰) ≥ 2^{−h}. By (Dir) at depth h+1 there is a path from (t⁰,1) to (t⁰,2) of at most D(h+1) letters. In Q_h it is a closed walk with L_h odd, and H_hλ ≤ D(h+1)·sup_hH_hT_h = O(h). Use (11). ∎

(L), (Dir) and (Tile) are open. What is known towards (Dir):
- Lemma 7 gives 7·2^{j/2} in place of Dj.
- For words in θ₁^{±1}, θ₂^{±1} the level-j diameter is 2^{O(√j)} [GS, §6.2, (30)]. This does not give (Dir): for a general Eulerian directed graph the directed diameter is not controlled by the undirected one (beyond the trivial bound by the number of vertices), and the known comparison theorems need a transitive symmetry group [Ba, Sk], which we do not have.
- (Dir) would follow from a uniform spectral gap for the level graphs, which [GS, §7] leaves open. Every phase has two edges in and two out, so half of the undirected boundary of a set leaves it. A uniform gap therefore makes forward and backward balls grow by a fixed factor until they pass half of Q_h, and then they meet.

(Tile) is a worst-case bound for all tiles at once. Lemma 8 and Theorem C give only H_hT_h ≤ C_ρρ^h for every ρ > 1.50008/1.49992.

**A bad depth.** By Proposition 5 with j = h, if gap_h is below a suitable e^{−C₁h}, then every closed walk of at most 2^{h+2} letters over edges of mass at least 2^{−2h−3} has L_h even and L_{h+1} = (3/2)L_h exactly. We could not exclude this.

## 8. Where {1,2} is used, and the control {2,4}

- **m + n odd is what matters for Theorem A.** For the alphabet {m,n} with m < n and m + n odd, Theorem A holds with (m+n)/2 in place of 3/2, where X₀ = {m,n}^ℤ and all runs have length m or n. The following lines change. *Finite type:* instead of 111 and 222, forbid every maximal run whose length is not m or n, and read windows x_{i−1}…x_{i+nN}. *Lemma 1:* the group on tails contains (θ_n^mθ_m^m)⁻¹(θ_n^mθ_m^n) = θ_m^{n−m} and, in the same way, θ_n^{n−m}. The orders of θ_m, θ_n are powers of 2, because these maps respect the binary tree of prefixes, and n − m is odd, so θ_m and θ_n are in the group. *Lemma 2:* (m+n)p/2 is not an integer for p odd. *Tower:* the return time takes the values m and n; H_{h+1} ≥ H_h/n. *Third law:* its density lies between m/m̄ and n/m̄, where m̄ is the mean letter of Dπ_{h+1}. We expect Theorems B and C with other constants, but did not write this out.
- **Control {2,4}: the strict inequality fails for h ≥ 2.** For h ≥ 2 let y ∈ X_{h−1} be the run-length sequence of x ∈ X_h. The runs of y have length 2 or 4, so y splits into pairs aa whose first members have the same parity of index. Thus x is a concatenation of blocks c^ac̄^a with one fixed first colour c, and c̄ the other letter; each block has mean letter 3. So every invariant law on X_h has mean letter exactly 3, and H_{h+1} = max h(ρ)/∫x₀dρ, which needs no irreducibility, gives H_{h+1} = H_h/3. The gap 3H_{h+1} − H_h is 0 and 3^hH_h is constant from h = 2 on. For h = 0, 1 the gap is still positive, since X₀ and X₁ are irreducible and have periodic orbits of different mean (in X₁, the blocks 2244 and 224444, with means 3 and 10/3).
- **What fails for {2,4}.** *Lemma 1:* the word ab acts on tails by even powers only, and n − m is even. For h ≥ 2 the phase graph is not connected: L_i(a;t) is even for i ≥ 1, so no coordinate after the first ever changes, and there are 2^{h−1} components. *Lemma 2:* for h ≥ 1 all expanded lengths are even, so no walk has L_h odd and there is no odd period. Theorem C loses its walk. *Lemma 6:* halving uses that 3/2 is not an integer, so that each balanced depth uses up one factor 2 of a fixed number L_h(u). Over {2,4} balance means L_{i+1} = 3L_i, which costs no divisibility, and for h ≥ 2 every closed walk is balanced for ever. So Theorems A(c), B, C and D are all false there.
- **K plays no role.** π_h and Dπ_{h+1} are ergodic with positive entropy, and the two-sided hull of K has entropy zero [CH, Corollary 1.22], so both laws give this hull mass 0. So does the size-biased law. All statements are at finite depth and say nothing about X, on which every invariant law has entropy 0.

## 9. Numerical values

`check.sh` runs three programs. The Perron data are floating point; phases and lengths are integers.

- `entropies.py`, part 1, tests Theorem A(b) for h = 0, 1, 2 without using the proof: the shifts are built from the forbidden words of [FF, Table 1], π_{h+1} is conditioned on a run start, and the relative entropies are summed over all words.

| h | H_h | (3/2)H_{h+1} − H_h | increments of R_n are constant from | mean letter, site law | mean letter, run-start law |
|---|---|---|---|---|---|
| 0 | 0.69314718 | 0.02867056 | n = 1 | 1.5 | 1.38196601 |
| 1 | 0.48121183 | 0.00221510 | n = 2 | 1.5 | 1.48627071 |
| 2 | 0.32228462 | 0.00113225 | n = 5 | 1.5 | 1.48949566 |

- Part 2 gives A_h for h = 0, …, 10: 0.693147, 0.721818, 0.725140, 0.727688, 0.728150, 0.728320, 0.728406, 0.728485, 0.728525, 0.728552, 0.728563. The gap falls to 1.3·10⁻⁷ at h = 10, and −log(gap_h)/h decreases from 6.1 at h = 1 to 1.58 at h = 10. This suggests an exponential gap at every depth and a finite limit of A_h near 0.7286; neither is proved.
- `walks.py` tests (8), (9), (10), Lemma 6, Proposition 5 with its competitor, and (11), on sampled closed walks for h ≤ 6. For h ≤ 6 the condition (L) holds with much room: an unbalanced closed walk remains when all edges of mass below 0.76/2^{h+1} are removed.
- `diameter.py` tests Lemma 7 (with ξ = 1111… as far as computed, 13 coordinates). The directed diameters for h = 1, …, 10 are 1, 2, 3, 5, 7, 8, 10, 11, 13, 14, which supports (Dir) at small depth. In this range max_tL_h(2;t) ≤ 2.02·(3/2)^h.

## 10. What is not proved

- An exponential lower bound for the gap at every depth; (L), (Dir), (Tile); a window shorter than [h, 2.585h + 2] in Theorem B.
- Boundedness of A_h = (3/2)^hH_h. A sufficient condition is the following. Let m_h = min_tL_h(2;t). The colours alternate, so of two consecutive letters one has first colour 2, and its tile of depth h ≥ 1 contains a tile of a 2 of depth h − 1. By (6), H_h ≤ 2 log 2/m_{h−1}. So a bound m_h ≥ c(3/2)^h with c > 0 would give A_h ≤ 3 log 2/c. Whether there is such a c is open [CS].
- Convergence of π_h or Dπ_{h+1} as h → ∞, and mixing (as opposed to irreducibility) of X_h for all h.
- Anything about K, Keane's question or Dekking's conjecture.

## 11. Credits

- **The shifts.** Fédou and Fici [FF] construct the minimal forbidden words and an automaton for the words that can be differentiated k times, so the finite type is known. Kupin and Rowland [KR] use the same forbidden sets for frequency bounds. Strong connectivity of the phase graph for m + n odd is Shen's [Sh, Theorem 2.3]. We found no entropy statement in these papers. That smooth words have zero entropy is known [CH, Theorem 1.21, Corollary 1.22].
- **Method.** The entropy of a suspension with roof r is the c at which the pressure of −cr vanishes, and its laws of maximal entropy are the lifts of the equilibrium states of −cr; this is standard (Bowen and Ruelle; see [KT, §2.2]). The formula "relative entropy rate = pressure − entropy − mean potential" for a Markov equilibrium state is standard too. Theorem A(a), (b) is this theory applied to the roof x₀.
- **Quantitative gaps.** Kadyrov [Ka, Theorem 1.1] bounds the difference of the integrals of a function under a law and under the law of maximal entropy by a constant times the square root of the entropy deficit; Rühr [Ru] has a version for Gibbs measures. The constants depend on the shift, and the question here is their dependence on the depth. Coles, Cyr, Kra and Pavlov [CCKP, Theorem 3.5] give an explicit lower bound for the entropy lost when one word is forbidden, and study the decrease of entropy along the approximation of a shift by shifts of finite type. This concerns H_h − H_{h+1}, not the normalised gap.
- **Diameters.** The maps θ₁, θ₂ and their group are MacAulay's [Mac]. The switches of Lemma 7, with diameter O(2^{j/2}) for words in both directions, are Step 1 of [GS, §6.2], and the better undirected bound 2^{O(√j)} is (30) there. What Lemma 7 adds is that positive words suffice, by the reversal in Step 3. Malyshev and Pak [MP] prove quadratic diameter bounds for level graphs of some finite automata; [KV] announces linear ones, directed too, for the Aleshin automaton. The pigeonhole argument of [MP] does not carry over: for a finite automaton the section of a word has the same length as the word, while sections of θ₁, θ₂ get longer.
- **What we did not find.** The strict increase of (3/2)^hH_h, the exact gap, the contrast with {2,4}, the halving argument, or any quantitative bound for these gaps. The search was short.

## References

- [Ab] L. M. Abramov, *The entropy of a derived automorphism*, Dokl. Akad. Nauk SSSR 128 (1959), 647–650 (not opened; the case used here is proved in §3, and the formula for suspension flows is quoted in [KT, §2.2]).
- [Ba] L. Babai, *On the diameter of Eulerian orientations of graphs*, Proc. 17th ACM–SIAM Symposium on Discrete Algorithms (2006) (not opened; known to us through [Sk]).
- [CCKP] S. Coles, V. Cyr, B. Kra, R. Pavlov, *Stable covers of subshifts*, arXiv:2602.04097 (read in part).
- [CH] J. Cassaigne, R. Henry, *The complexity of smooth words over binary alphabets*, arXiv:2603.10733 (preprint).
- [CS] J. Paglino, *The contact set of the minimal tile-length problem*, kolakoski-results, `results/returns/contact-set`.
- [FF] J.-M. Fédou, G. Fici, *Automata and differentiable words*, Theoret. Comput. Sci. 443 (2012), 46–62; arXiv:1102.0913.
- [GS] J. Paglino, *The Kolakoski run-length decoding group: a free abelian subgroup of rank two, …*, kolakoski-results, `results/structure/group-structure`. §§6.2, 7.
- [Ka] S. Kadyrov, *Effective uniqueness of Parry measure and exceptional sets in ergodic theory*, arXiv:1409.0946 (statement read).
- [KR] E. J. Kupin, E. S. Rowland, *Bounds on the frequency of 1 in the Kolakoski word*, arXiv:0809.2776.
- [KT] T. Kucherenko, D. J. Thompson, *Measures of maximal entropy for suspension flows over the full shift*, arXiv:1708.00550 (read in part).
- [KV] O. Kharlampovich, A. Vdovina, *Aleshin graphs are expanders*, arXiv:2610.30662 (preprint; abstract read).
- [Mac] N. MacAulay, *Group theory of the Kolakoski sequence*, arXiv:2605.14234.
- [MP] A. Malyshev, I. Pak, *Lifts, derandomization, and diameters of Schreier graphs of Mealy automata*, Combinatorica 37 (2017), 733–765; arXiv:1407.4600.
- [Ru] R. Rühr, *Pressure inequalities for Gibbs measures of countable Markov shifts*, arXiv:2012.13226 (statement read).
- [SH] J. Paglino, *The smooth Kolakoski hull: a discrepancy–irreversibility involution, an exact discrepancy transfer, and the invariant measures*, kolakoski-results, `results/structure/smooth-hull`. §§0, 3.2.
- [Sh] B. Shen, *A uniformness conjecture of the Kolakoski sequence, graph connectivity, and correlations*, arXiv:1703.00180.
- [Sk] S. V. Skresanov, *On directed and undirected diameters of vertex-transitive graphs*, arXiv:2312.12943 (introduction read).
- [TT] J. Paglino, *A tile-discrepancy criterion for Keane's conjecture*, kolakoski-results, `results/density/tile-theorem`. §3, bound (N).
