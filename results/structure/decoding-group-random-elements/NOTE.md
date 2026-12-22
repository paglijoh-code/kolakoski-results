# Random elements of the run-length decoding group: flips, fixed leaves and the split of two fixed leaves

**Author:** Johnny Paglino

**Version:** 3. New in this version: §10 (all macroscopic splits of a survivor), §11 (the free energy of old permutations), and the lines about them in the abstract and in §§1, 3, 8.5, 9 and 12–14. The former §§10–12 are now §§12–14. The theorems and proofs of versions 1 and 2 (§§1–9) are unchanged.

**Abstract.** For a random automorphism of a rooted tree whose subtrees act independently, the fixed vertices form a critical Galton–Watson process, and its survival probability, size and genealogy are classical. We prove the same limit laws, with rates, for a natural group in which the two subtrees below a fixed vertex are dependent: the finite group G_n by which iterated run-length decoding over {1,2} permutes the 2ⁿ binary strings of length n (the leaves). We study uniform random elements of G_n. (1) For even n ≥ 2, take the elements that act trivially on strings of length n. Such an element swaps or keeps the two extensions of each string of length n, in the same way for the four strings with a common prefix of length n − 2. The patterns on these blocks of four are exactly the cuts of a diamond graph. So for a uniform such element the number of swapped blocks is the number of cut edges for independent fair spins, and its exponential moments are the partition functions of an exactly solvable Ising model. (2) For g uniform in G_n let F be the number of fixed leaves. Then Pr(F > 0) = 1/(2n + 2 log n + O(1)), and given F > 0, F/n converges to the exponential law of mean 2 with error of exact order (log n)/n in the Laplace transform. (3) If g is weighted by F(F−1) and two different fixed leaves are chosen uniformly, the depth at which they split has an explicit law for every n, nearly uniform on {0, …, n−1}, and size and split have a joint limit with error O(1/n). (4) For two fixed leaves of a uniform element with F > 0 the split has another limit law, given in closed form. (5) For a uniform element conditioned on F > 0, the numbers of fixed vertices at depths 0, …, n, divided by n, converge as a path to the Feller diffusion with generator 2x∂²ₓ, started from 0 and conditioned to be positive at time 1. (6) For a uniform g and any fixed k, take the k-tuples x₁ < … < x_k of fixed leaves in lexicographic order. The mean number of those with prescribed split depths of neighbours is exactly 2^{k−1}, for all depths ≤ n − 4 that a binary tree allows, unless at some split both sides split again at the very next depth. So if g is weighted by the number of k-sets of fixed leaves and one such k-set is chosen uniformly, the k − 1 split depths divided by n tend to independent uniform variables, with total variation error O(1/n). Without the weight they have another limit law, given by an explicit integral. (7) New in version 3: list all fixed leaves of a uniform element conditioned on F > 0. The splits of neighbours, each recorded by its place in the list and its height above the leaves, both divided by n, converge jointly with F/n to a Poisson measure with intensity dx dy/(2y²) on (0, X) × (0, 1), where X, the limit of F/n, is exponential of mean 2; only splits at height o(n) are not seen. (8) New in version 3: fix the action of a random element, uniform on every G_n, on strings of even length 2m + 2, and let the next level be uniform given it. Let Y be the number of swaps at that level, divided by 4. Then the mean of e^{τY} is, up to an explicit factor, the partition function of an Ising model on the diamond graph with couplings 0 and ±τ/2, and its logarithm per block of four (the free energy) converges, for almost every element, to a deterministic convex function that is analytic for |τ| < 1.2187…, the critical point of the model in (1). Whether it is analytic at that point or beyond is open. The limit laws in (2)–(7) are those of critical branching processes with offspring variance 4. Here the two subtrees below a fixed vertex are dependent, and the point is that the laws persist. Nothing here bears on the density of the Kolakoski sequence K or on Dekking's conjecture that every smooth word occurs in K: no law below is a law of positions, factors or cuts of K.

**Status.** Proved. *Version 1 (§§1–7).* Three independent blind referees checked the parts (flips; fixed leaves; split) and found no gap in the proofs; the repairs they asked for are applied. A further reader checked the proofs that two of the referees had added (the constant 2 log n, and the limit in (4)). A last independent referee read the complete note, including the details and remarks added after the first reports. *Version 2 (§§8, 9).* The proofs of each of the two new sections were checked by an independent reader, who found no gap. A further independent blind referee then read the complete text of version 2, including Theorems N and O for general k and the remark at the end of §9.2, and found no gap. The repairs asked for are applied. *Version 3 (§§10, 11).* The proofs of each of the two new sections were checked by an independent reader, who found no gap in them; the repairs asked for are applied. For this note both sections were rewritten in its notation, and formula (17) was added by one of these readers. A further independent blind referee then read the text of version 3, §§10–14 line by line, including formula (17), and compared §§1–9 with version 2; no gap was found, and the repairs asked for are applied. `check.sh` tests the statements for small n; no proof depends on it.

**Disclosure.** This result was discovered with AI research tools, directed by the author. The proofs of versions 1 and 2 were checked by independent AI referees, who also read the complete text. The proofs of the sections new in version 3 were checked by independent AI readers, and a further independent AI referee read the text of version 3.

---

## 1. The group and the laws

**The group** (as in [GS, §0]; the group and its level quotients are MacAulay's [Mac]). Let s flip the first bit of a binary string, and let x fix the first bit and act on the rest of the string by A = sx after the bit 0 and by B = sx² after the bit 1. We write x = (A, B); the two entries are the *sections*. Products act right to left. So y := sxs = (B, A), and A, B are the two letter maps: A flips the first bit and has sections A, B; B flips it and has sections A², B². Let P be the pro-2 completion of ⟨s, x | s² = 1⟩. It acts on binary strings, since the finite level images are 2-groups. Let S_j ≤ P be the subgroup that acts trivially on strings of length j, and G_n = P/S_n. This is the group generated by A and B on strings of length n, MacAulay's K_n^{1,2}. A string of length j is a *vertex* of depth j. Haar measure on P maps to the uniform law on G_n.

**Laws.** They are different, and results for one do not transfer to another.

| name | definition | used in |
|---|---|---|
| *uniform law* | g uniform in G_n (Haar measure on P); Pr and E without comment refer to it | §§2, 4–11 |
| *kernel law* | g uniform in the finite group S_{2m+2}/S_{2m+3} (Haar measure conditioned on S_{2m+2}) | §3 |
| *flip-tilted law* | the kernel law with density proportional to e^{τY_m} | §3 |
| *pair-tilted law* | the uniform law with density F(F−1)/(4n−5), then a uniform ordered pair of different fixed leaves | §§4, 5 |
| *survivor law* | the uniform law conditioned on F_n > 0 (in §8 for the whole path F₀, …, F_n; Pr*_n, E*_n) | §§6, 8, 10 |
| *survivor pair law* | the survivor law, then a uniform ordered pair of different fixed leaves | §6 |
| *k-tilted law* | the uniform law with density C(F_n, k)/E C(F_n, k) (binomial coefficients), then a uniform k-set of fixed leaves | §§9, 10 |
| *survivor k-set law* | the uniform law conditioned on F_n ≥ k, then a uniform k-set of fixed leaves | §§9, 10 |
| *marked survivor law* | the survivor law, then a uniform k-set of fixed leaves if F_n ≥ k, and no marks otherwise | §10 |
| *coset law* | the uniform law conditioned on the action g_j on strings of length j | §§7, 8, 11 |
| *type-conditioned law* | Haar measure on P conditioned on the type of the element, that is on its values under χ and π | §11 |

The flip-tilted, pair-tilted and k-tilted laws are weighted (the last two by size); the others are not.

Three further laws belong to limits and not to G_n: the law 𝐏_x of a Feller diffusion started at x, its conditioned limit 𝐐 (§8), and the law 𝐂 of a coalescent point process (§10).

## 2. One dihedral coordinate

Let α: P → ℤ/2 be the flip of the first bit, and χ: P → ℤ₂ the homomorphism with χ(s) = 0, χ(x) = 1. Let Δ = ⟨ρ⟩ ⋊ ⟨σ⟩ be the pro-2 dihedral group, ⟨ρ⟩ ≅ ℤ₂, σρσ = ρ⁻¹, and π: P → Δ the homomorphism with π(s) = σ, π(x) = ρ. If α(g) = 0, write π(g) = ρ^{d(g)}. The maps ρ ↦ 1, σ ↦ 0 on Δ and χ mod 2 on P agree on generators, so d(g) ≡ χ(g) mod 2 when α(g) = 0.

The group S₁ = ker α is topologically generated by x = (A, B) and y = (B, A). Let Γ ≤ P × P be the closed group of section pairs (u, v) of elements w ∈ S₁. Both projections Γ → P are onto. Checking on x and y (d = 1, −1 and χ = 1, 1) gives for w ∈ S₁

d(w) = χ(v) − χ(u), χ(u) + χ(v) = 3χ(w), α(u) = α(v) = χ(w) mod 2.  (1)

**Lemma 1.** Let θ be the automorphism of Δ with θ(ρ) = ρ⁻¹, θ(σ) = σρ³. Then θ² = 1 and Γ = {(u, v) : π(v) = θ(π(u))}.

*Proof.* θ is well defined, as σρ³ is an involution that inverts ρ, and it exchanges π(A) = σρ and π(B) = σρ². So ⊆ holds. Let N = {u : (u, 1) ∈ Γ}, a closed normal subgroup of P. By ⊆, N ≤ ker π. Γ is symmetric, so N = {v : (1, v) ∈ Γ} too, and Γ/(N × N) is the graph of an automorphism of P/N that exchanges the images Ā, B̄ of A, B. It sends x̄ = Ā⁻¹B̄ to x̄⁻¹ and s̄ = Āx̄⁻¹ to B̄x̄ = s̄x̄³. So (s̄x̄³)² = 1, that is, (s̄x̄s̄)³ = (x̄⁻¹)³. Cubing is a bijection of a pro-2 group, so s̄x̄s̄ = x̄⁻¹. Hence P → P/N factors through Δ, and N = ker π. If now π(v) = θ(π(u)), take (u, v′) ∈ Γ; then v′⁻¹v ∈ ker π = N and (u, v) ∈ Γ. ∎

(This is the pro-2 form of the fibre products in [MC, Lemma 3] and [GS, Theorem 2.1].) Let 𝓔 = {g : α(g) = 0, d(g) ∈ 2ℤ₂} and E = π(𝓔) = ⟨ρ²⟩, a set of Haar measure 1/4 in Δ. Let F_j(g) be the number of vertices of depth j fixed by g. We use three facts.

- **(I)** *If w is Haar on S₁, then u and v are each Haar on P, and they are independent given π(u).* This is Lemma 1.
- **(II)** *If n ≥ 2 and F_n(g) > 0, then g ∈ 𝓔; and F₂ = 4·1_𝓔.* A fixed vertex of depth 2 forces α(g) = 0 and α = 0 for one section, so χ(g) is even by (1), and so is d(g). Conversely, if g ∈ 𝓔 then χ(g) is even and both sections fix their first bit. Applied to the sections at depth n − 2 this shows that for n ≥ 2 the set of fixed leaves is a union of *quartets*, sets of four leaves with a common prefix of length n − 2.
- **(III)** *Let w be Haar on S₁. Given all of u, on the event u ∈ 𝓔, χ(v) is uniform on 2ℤ₂ and π(w) is uniform on E. The same holds with u and v exchanged.* Given u, v is uniform on a coset v₀ker π with π(v₀) = ρ^{−d(u)}, so χ(v₀) is even. The closed group χ(ker π) lies in 2ℤ₂, since d ≡ χ mod 2, and contains χ(xy) = 2. So χ(v) is uniform on 2ℤ₂. As χ(u) is even, so is d(w) = χ(v) − χ(u), and it is uniform on 2ℤ₂.

## 3. Flips below a level kernel

The *swap bit* of g at a vertex v is the bit g_v with g(vc) = g(v)(c + g_v). Let V_j ⊆ 𝔽₂^{2^j} be the space of swap patterns (g_v), |v| = j, of elements g ∈ S_j. It is isomorphic to S_j/S_{j+1}. For a pattern v let v₀, v₁ be its restrictions to the two half-trees, v₀₀ = (v₀)₀, and so on.

**Lemma 2.** V₀ = 𝔽₂ and V₁ = {00, 11}. There are nonzero linear maps B_j: V_j → 𝔽₂ for odd j, with B₁ the common bit, such that
- V_j = V_{j−1}² and B_j(v) = B_{j−2}(v₀₀) + B_{j−2}(v₁₀) for odd j ≥ 3;
- V_j = {(l, r) ∈ V_{j−1}² : B_{j−1}(l) = B_{j−1}(r)} for even j ≥ 2.

*Proof.* *Divisibility.* For w ∈ S₂ with sections u, v, (1) gives 9χ(w) = 2(χ(u₀) + χ(v₀)), where u₀, v₀ are the sections of u, v at 0, because d(u) + d(v) = 0 by Lemma 1. By induction 2^{⌊j/2⌋} divides χ on S_j. It also divides d on S_j: for w ∈ S_j, 2^{⌊(j−1)/2⌋} divides χ(u) and χ(v), which is enough for odd j; for even j, d(w) = 3χ(w) − 2χ(u) by (1).

*Values.* d(S_{2m+1}) = 2^mℤ₂, and χ takes a value of valuation m on S_{2m+1}. Both hold for m = 0 (take x). Given u ∈ S_{2m+1} with d(u), χ(u) of valuation m, the pair (u, sus) lies in Γ, as d(sus) = −d(u). It lifts to w ∈ S_{2m+2} with d(w) = 0 and 3χ(w) = 2χ(u). Then (w, 1) ∈ Γ lifts to w′ ∈ S_{2m+3} with d(w′) = −χ(w), χ(w′) = χ(w)/3, both of valuation m + 1. Since d is additive on S₁, d(S_{2m+3}) = 2^{m+1}ℤ₂.

*The maps.* For j = 2m + 1 let B_j be χ/2^m mod 2. It is well defined on V_j, since 2^{m+1} divides χ on S_{j+1}, and it is not zero. By (1), d(w) − 3χ(w) = −2χ(u) ∈ 2^{m+1}ℤ₂ for w ∈ S_j, so B_j is also d/2^m mod 2. The formula for B_j is the identity 9χ(w) = 2(χ(u₀) + χ(v₀)) divided by 2^m.

*The spaces.* V_j ⊆ V_{j−1}² is clear. Let (l, r) ∈ V_{j−1}², j ≥ 2, be given by u, v ∈ S_{j−1}. Multiplying v by an element of S_j does not change r. So (l, r) ∈ V_j iff d(u) + d(v) ∈ d(S_j), by Lemma 1. For j = 2m + 1, d(S_j) = 2^mℤ₂ contains d(u) and d(v), so there is no condition. For j = 2m, 2^mℤ₂ = d(S_{2m+1}) ⊆ d(S_j) ⊆ 2^mℤ₂, and d(u), d(v) ∈ 2^{m−1}ℤ₂, so the condition is B_{j−1}(l) = B_{j−1}(r). ∎

**Diamond graphs.** D₀ is one edge with ends p, q. D_m has two branches i = 0, 1 from p to q; branch i consists of a copy (i, 0) of D_{m−1} from p to a new vertex z_i and a copy (i, 1) from z_i to q. So an edge of D_m has an address in {0,1}^{2m}: the letters (i, j) of the copy, then the address inside it. D_m has 4^m edges and 2 + 2(4^m − 1)/3 vertices. A *cut* is a function δσ(xy) = σ(x) + σ(y) on edges, for some σ: vertices → 𝔽₂.

**Theorem A.** Let m ≥ 0. A pattern lies in V_{2m+2} iff it is constant on quartets and, as a function of the prefix in {0,1}^{2m} of the quartet, it is a cut δσ of D_m. Both halves of the pattern then have B_{2m+1} = σ(p) + σ(q). In particular |S_{2m+2}/S_{2m+3}| = 2^{(2·4^m+1)/3}. Independent fair bits σ on the vertices give the kernel law, so under the kernel law the number Y_m of flipped quartets is distributed as the number of cut edges.

*Proof.* For v ∈ V_{2m+2} let β(v) be the common value of B_{2m+1} on its halves. For m = 0, V₂ = {0000, 1111}, and β is the common bit. Let m ≥ 1 and write v = (v_{ij}) with v_{ij} ∈ V_{2m}. By Lemma 2 the value of B_{2m+1} on the half i is B_{2m−1}(v_{i00}) + B_{2m−1}(v_{i10}) = β(v_{i0}) + β(v_{i1}). So V_{2m+2} consists of the (v_{ij}) ∈ V_{2m}⁴ with

β(v₀₀) + β(v₀₁) = β(v₁₀) + β(v₁₁),  (2)

and β(v) is the common value. By induction each v_{ij} is a cut δσ_{ij} of the copy (i, j), and β(v_{ij}) is the difference of σ_{ij} at its ends. The σ_{ij} are determined up to constants, since D_{m−1} is connected. Choose them with σ_{i0}(p) = 0 and σ_{i1}(z_i) = σ_{i0}(z_i). The two branches meet only in p and q. They agree at p, and they agree at q iff (2) holds. So (2) is the condition for a σ on D_m with δσ = v, and then β(v) = σ(p) + σ(q). Conversely, a cut of D_m restricts to cuts of the copies and satisfies (2). Finally σ ↦ δσ is linear with kernel the constants, and a surjective homomorphism of finite groups maps the uniform law to the uniform law. ∎

For a tilt τ ∈ ℝ put τ₀ = τ and τ_{k+1} = 2 log cosh τ_k.

**Theorem B.** Under the kernel law, for all m ≥ 0 and real τ,

log E e^{τY_m} = 4^mτ/2 + ½Σ_{k=1}^m 4^{m−k}τ_k + log cosh(τ_m/2).  (3)

So 4^{−m} log E e^{τY_m} → τ/2 + f(τ), f(τ) = ½Σ_{k≥1} 4^{−k}τ_k, with error at most 2^{−m−1}|τ|. Under the flip-tilted law with m ≥ 1, Pr(σ(p) ≠ σ(q)) = 1/(1 + e^{τ_m}). Let a = 1.2187… be the positive solution of a = 2 log cosh a. As m → ∞ this probability tends to 1/2 if |τ| < a, and to 0 if |τ| > a.

*Proof.* Write signs s_x = (−1)^{σ(x)}. By Theorem A, E e^{τY_m} = e^{4^mτ/2}Z_m(τ) with Z_m(τ) = E Π_{xy} exp(−(τ/2)s_xs_y) over the edges xy of D_m and independent fair signs. For m ≥ 1, D_m is also D_{m−1} with every edge xy replaced by two paths x–z–y, x–z′–y with new vertices z, z′. The mean over s_z of exp(−(τ/2)s_z(s_x+s_y)) is cosh τ if s_x = s_y, and 1 otherwise. For both paths together this gives cosh τ·exp(½τ₁s_xs_y), because e^{τ₁} = cosh²τ. So Z_m(τ) = (cosh τ)^{4^{m−1}}Z_{m−1}(−τ₁). Since Z₀(τ) = cosh(τ/2) and all Z_m are even, and cosh τ_{k−1} = e^{τ_k/2}, iteration gives (3). As 0 ≤ τ_k ≤ 2^k|τ|, both the last term of (3) divided by 4^m and the omitted tail of f lie in [0, 2^{−m−1}|τ|]. The same averaging keeps s_p and s_q, whose joint law is therefore proportional to exp(½τ_ms_ps_q). The function 2 log cosh τ − τ is strictly convex, vanishes at 0 with slope −1 and tends to ∞. So a exists and is unique, and τ_k → 0 or ∞ as |τ| < a or |τ| > a. ∎

**What is known, and what is not said.** Formula (3), the series for f and the map τ ↦ 2 log cosh τ are classical for the Ising model on these graphs (Migdal, Kadanoff, Berker–Ostlund, Kaufman–Griffiths, not opened by us; see Derrida, Itzykson and Luck [DIL, (2)–(8)], where y = e^{|τ|}, and Bleher and Lyubich [BL, (1.1)–(1.4)]). What we add is Theorem A, which makes them statements about the kernels of G. For the spin model ±a are critical points: the third derivative of f is discontinuous at a from the side τ > a [BL, Lemma 7.1 with b = 2], and near a the singular part of f has the exponent log 4/log(2 tanh a) = 2.6765… with an amplitude periodic in log|τ − a| [DIL, §3, by linearisation and numerics]. This concerns the flip-tilted laws. Under the kernel law itself, τ = 0, nothing is singular. The kernel law is Haar measure conditioned on S_{2m+2}, not Haar measure. For a Haar element the pattern at level 2m + 2, given the action on the levels above, is uniform on a coset of V_{2m+2}. In general it is then not constant on quartets, the spin model has mixed signs, and Theorem B says nothing about it; see §11.

## 4. Fixed leaves: one step, and exact moments

From now on F_n is the number of leaves fixed by g ∈ G_n. For two different leaves the *split depth* D ∈ {0, …, n − 1} is the length of the common prefix. Let C_{n,k}(g) be the number of ordered pairs of different fixed leaves with D = k. So F_n(F_n − 1) = Σ_k C_{n,k}.

**Theorem C.** Let n ≥ 2 and let g be uniform in G_n.
- (a) E C_{n,k} = 4 for 0 ≤ k ≤ n − 3, E C_{n,n−2} = 2, E C_{n,n−1} = 1. So E F_n(F_n − 1) = 4n − 5. Also E F_n = 1.
- (b) Under the pair-tilted law, Pr(D = k) = 4/(4n−5) for k ≤ n − 3, 2/(4n−5) for k = n − 2 and 1/(4n−5) for k = n − 1.
- (c) E[F_nC_{n,k}] = 16(2n − k − 4) for 0 ≤ k ≤ n − 3, E[F_nC_{n,n−2}] = 8(n − 1), E[F_nC_{n,n−1}] = 4(n − 1).

**One step.** Call a function R on P *symmetric* if R(sgs) = R(g). For symmetric R let R̂(z) = E[R | π = z]. Since π(sgs) = ρ^{−d(g)} = θ(π(g)) if α(g) = 0, R̂∘θ = R̂ on E. The functions F_n and C_{n,k} are symmetric. Integrals ∫ are over Δ with Haar probability measure. Fix ε ≥ 0. For j ≥ 0 put

Φ_j(z) = E[1 − e^{−εF_j} | π = z], h_j = h_j(ε) = E[1 − e^{−εF_j}] = ∫Φ_j.

We allow ε = ∞ here: 1 − e^{−εF_j} is then the indicator of F_j > 0, and h_j(∞) = Pr(F_j > 0). For a symmetric R ≥ 0 that depends on level j and vanishes when F_j = 0, define its *lift* to level j + 1 by

R⁺(w) = 1{α(w) = 0}·(R(u)e^{−εF_j(v)} + R(v)e^{−εF_j(u)}), (u, v) the sections of w.

R⁺ is symmetric and vanishes when F_{j+1} = 0.

**Lemma 3.** Let j ≥ 2.
- (a) E R⁺ = E R − ∫R̂Φ_j.
- (b) The conditional mean of R⁺ given π is at most 4(E R)·1_E, with equality if ε = 0.
- (c) h_{j+1} = h_j − ½∫Φ_j², and Φ_{j+1} ≤ 4h_j·1_E.
- (d) M_{j+1} = F_{j+1}e^{−εF_{j+1}} is the lift of M_j = F_je^{−εF_j}. For k ≥ 0, C_{j+1,k+1}e^{−εF_{j+1}} is the lift of C_{j,k}e^{−εF_j}, and E[C_{j+1,0}e^{−εF_{j+1}}] = ∫M̂_j².

*Proof.* By (II), R̂ and Φ_j vanish off E.
(a) By (I) and symmetry, E[R(u)e^{−εF_j(v)} | α(w) = 0] = ∫R̂(z)(1 − Φ_j(θz))dz = ∫R̂(1 − Φ_j). The other term has the same mean, and Pr(α(w) = 0) = ½.
(b) R⁺ ≤ 1{α(w) = 0}(R(u) + R(v)). The term R(u) vanishes unless u ∈ 𝓔, and then π(w) is uniform on E given u, by (III). So it contributes the constant (½E R)/(1/4) = 2E R on E, and 0 off E. The same holds for R(v). If ε = 0 nothing was dropped.
(c) If α(w) = 0, then F_{j+1}(w) = F_j(u) + F_j(v), and 1 − ab = (1−a) + (1−b) − (1−a)(1−b) with a = e^{−εF_j(u)}, b = e^{−εF_j(v)}. Take means as in (a); for the bound drop the last term and argue as in (b).
(d) A fixed pair with split depth k + 1 lies in one half and has split depth k there. A fixed pair with split depth 0 has one leaf in each half, so C_{j+1,0}e^{−εF_{j+1}} = 1{α(w) = 0}·2M_j(u)M_j(v), with mean ∫M̂_j(z)M̂_j(θz)dz = ∫M̂_j². ∎

*Proof of Theorem C.* Take ε = 0. Then Φ_j = 0 and M_j = F_j, and Lemma 3(a) gives E F_j = E F₂ = 1 for j ≥ 2 and E C_{j+1,k+1} = E C_{j,k}. By (II) and Lemma 3(b), F̂_j = 4·1_E for all j ≥ 2.
(a) E C_{j+1,0} = ∫F̂_j² = 16·¼ = 4 for j ≥ 2. The fixed set is a union of quartets, and a quartet contains 4 ordered pairs with D = n − 1 and 8 with D = n − 2. So C_{n,n−1} = F_n and C_{n,n−2} = 2F_n. For k ≤ n − 3, E C_{n,k} = E C_{n−k,0} = 4. The sum is 4(n − 2) + 3.
(b) The pair-tilted law gives every triple (g, ordered fixed pair) the same mass 1/(|G_n|(4n − 5)).
(c) By (a), E F_n² = 4n − 4, which gives the last two formulas. Let k = 0, n ≥ 3 and j = n − 1. Then E[F_nC_{n,0}] = ½E[2F_j(u)F_j(v)(F_j(u) + F_j(v)) | α(w) = 0] = 2∫E[F_j² | π = z]F̂_j(z)dz = 8E F_j² = 32(n − 2). For k ≤ n − 3, expanding (F_n(u) + F_n(v))(C_{n,k}(u) + C_{n,k}(v)) gives E[F_{n+1}C_{n+1,k+1}] = E[F_nC_{n,k}] + ∫Ĉ_{n,k}F̂_n = E[F_nC_{n,k}] + 16. Both sides of the claim satisfy this recursion. ∎

Parts (a) and (b) also follow from the decomposition of the level modules in our earlier note: by [GS, Theorem 4.1] the permutation module of G_n is a sum of 4 different lines and of 2 copies of each of n − 2 further irreducible modules, so its rank E F_n² is 4 + 4(n − 2), and the split over k follows by applying this to G_{n−k}, which acts on the subtree below a vertex of depth k. The new content is (c) and what follows.

## 5. The local limit, and the pair-tilted law

**Theorem D (uniform law).** For every Λ there is C_Λ such that for all n ≥ 3, 0 ≤ k ≤ n − 3 and 0 ≤ λ ≤ Λ,

| E[C_{n,k}e^{−λF_n/n}] − 4(1 + 2λ)^{−2}(1 + 2(1 − k/n)λ)^{−2} | ≤ C_Λ/n.

**Theorem E (pair-tilted law).** For Lipschitz ψ on [0, 1], uniformly for 0 ≤ λ ≤ Λ,

E_tilt[e^{−λF_n/n}ψ(D/n)] = ∫₀¹ ψ(t)dt/[(1 + 2λ)²(1 + 2(1 − t)λ)²] + O(1/n),

where the constant depends only on Λ, sup|ψ| and the Lipschitz constant. In particular (F_n/n, D/n) converges in law to (X + (1 − T)Y, T), where T is uniform on [0, 1], X and Y are Gamma variables of shape 2 and scale 2, and X, Y, T are independent. The limit of F_n/n is the Gamma law of shape 3 and scale 2.

**Lemma 4.** Let 0 < ε ≤ ∞ and put h_{(j)} = h_{max(j,2)}.
- (a) For j ≥ 2, 2h_j² ≤ h_j − h_{j+1} ≤ 2h_{(j−1)}h_j.
- (b) Let ε < ∞ and j ≥ 3, let R_{j−1}, R_j, R_{j+1} be successive lifts, and r_i = E R_i. Then 4h_{j−1}r_j − 4r_{j−1}(h_{j−1} − h_j) ≤ r_j − r_{j+1} ≤ 4h_{j−1}r_j.
- (c) Let ε < ∞ and μ_j = E M_j. Then 4μ_j² ≤ E[C_{j+1,0}e^{−εF_{j+1}}] ≤ 4μ_{(j−1)}μ_j for j ≥ 2, where μ_{(1)} = μ₂.

*Proof.* Let j ≥ 3. By Lemma 3(b), (c) at level j − 1, Φ_j ≤ 4h_{j−1}1_E, R̂_j ≤ 4r_{j−1}1_E and M̂_j ≤ 4μ_{j−1}1_E. (a) By the Cauchy–Schwarz inequality on E, 4h_j² ≤ ∫Φ_j² ≤ 4h_{j−1}h_j. Use Lemma 3(c). (b) r_j − r_{j+1} = ∫R̂_jΦ_j. The upper bound is clear, and for the lower one expand 0 ≤ ∫(4r_{j−1}1_E − R̂_j)(4h_{j−1}1_E − Φ_j). (c) As (a), with Lemma 3(d). For j = 2, Φ₂ and M̂₂ are constant on E and zero elsewhere, so equality holds on the left of (a) and (c). ∎

*Proof of Theorem D.* For λ = 0 this is Theorem C. Let 0 < λ ≤ Λ and use ε = λ/n in all the notation above. Both terms are at most 4, so finitely many n can be discarded and we assume ε ≤ 1/16. Constants in O(·) depend only on Λ.

*Step 1.* Since 1 − e^{−x} ≤ x, h_j ≤ ε for j ≥ 2. By Lemma 4(a), 0 ≤ h_j − h_{j+1} ≤ 2ε², h_{j+1}/h_j ≥ 1 − 2ε, and 2 ≤ 1/h_{j+1} − 1/h_j ≤ 2h_{(j−1)}/h_{j+1} = 2 + O(ε). Also h₂ = ¼(1 − e^{−4ε}), so 1/h₂ = 1/ε + O(1). Summing at most n increments,

1/h_j = 1/ε + 2j + O(1), h_j = ε/(1 + 2jε) + O(ε²), 2 ≤ j ≤ n.  (4)

*Step 2: chains of lifts.* Let 2 ≤ m ≤ l ≤ n, let R_m ≥ 0 be symmetric and zero when F_m = 0, let R_{j+1} be the lift of R_j and r_j = E R_j. Then

r_l = r_m·((1 + 2mε)/(1 + 2lε))²·(1 + O(1/n)), uniformly in m, l and R_m.  (5)

First step: Φ_m ≤ 4ε, so r_{m+1} = r_m(1 + O(ε)). Later steps, j ≥ m + 1: Lemma 4(b) applies, r_{j−1} ≤ 2r_j, and h_{j−1} − h_j ≤ 2ε², so r_{j+1} = r_j(1 − 4h_j + O(ε²)). As nε² = O(1/n), r_l = r_m·exp(−4Σ_{j=m}^{l−1}h_j + O(1/n)). By (4), 4Σ_{j=m}^{l−1}h_j = ∫_m^l 4ε dz/(1 + 2εz) + O(1/n) = 2 log((1 + 2lε)/(1 + 2mε)) + O(1/n).

*Step 3.* μ₂ = e^{−4ε} = 1 + O(1/n), so (5) gives μ_m = (1 + 2mε)^{−2} + O(1/n) for 2 ≤ m ≤ n.

*Step 4.* Let 0 ≤ k ≤ n − 3 and m = n − k − 1 ≥ 2. By Lemma 4(c) and 0 ≤ μ_{m−1} − μ_m ≤ 4ε (m ≥ 3), E[C_{m+1,0}e^{−εF_{m+1}}] = 4(1 + 2mε)^{−4} + O(1/n). By Lemma 3(d), C_{n,k}e^{−εF_n} is the k-fold lift of C_{m+1,0}e^{−εF_{m+1}}. So (5) from level m + 1 to level n gives the value 4(1 + 2mε)^{−2}(1 + 2nε)^{−2} + O(1/n). Here nε = λ and mε = λ(1 − k/n) + O(1/n). ∎

*Proof of Theorem E.* E_tilt[e^{−λF_n/n}ψ(D/n)] = (4n − 5)⁻¹Σ_kψ(k/n)E[C_{n,k}e^{−λF_n/n}]. The terms k = n − 2, n − 1 contribute O(1/n) by Theorem C(a). In the others insert Theorem D; this gives a Riemann sum of a Lipschitz function. Now (1 + 2λ)^{−2} is the Laplace transform of the Gamma law of shape 2 and scale 2, the transforms for all λ ≥ 0 and ψ determine a law on [0, ∞) × [0, 1], and the limit has total mass 1. So convergence in law follows. For ψ = 1 use ∫₀¹(1 + 2λt)^{−2}dt = (1 + 2λ)^{−1}. ∎

## 6. Survival, size, and the split seen by a survivor

Now h_j = Pr(F_j > 0), that is ε = ∞, unless an argument is shown. By Lemma 4(a), h₂ = 1/4 and 1/h_{j+1} − 1/h_j ≥ 2, so h_j ≤ 1/(2j), and h_{j+1} ≥ (1 − 2h_{(j−1)})h_j ≥ h_j/2.

**Lemma 5** (joint smoothing). Let j ≥ 4.
- (a) For w Haar on S₁, Pr(F_j(w) > 0 | χ(w), d(w)) ≤ 8h_{j−2}.
- (b) Φ_{j+1} = 4h_j·1_E − g_j with 0 ≤ g_j ≤ 16h_{j−2}h_j·1_E.
- (c) h_{j+1} − h_{j+2} = 2h_{j+1}² + O(h_{j+1}⁴).

*Proof.* (a) Let w₀, w₁ be the sections of w and w₀₀, w₀₁ those of w₀ if α(w₀) = 0. If F_j(w) > 0, then one of the four sections at depth 2 has a fixed vertex at depth j − 2 and its parent section fixes the first bit. Take w₀₀. This event has probability ½h_{j−2} by (I), and it forces w₀₀ ∈ 𝓔 by (II). Given such a w₀₀, χ(w₀₁) is uniform on 2ℤ₂ by (III), so by (1) χ(w₀) = (χ(w₀₀) + χ(w₀₁))/3 is uniform on 2ℤ₂ and w₀ ∈ 𝓔. Given w₀, χ(w₁) is uniform on 2ℤ₂, again by (III). So (χ(w₀), χ(w₁)) is uniform on (2ℤ₂)² given w₀₀. By (1), χ(w) = (χ(w₀) + χ(w₁))/3 and d(w) = χ(w₁) − χ(w₀), so (χ(w), d(w)) is uniform on {(2e, 2f) : e ≡ f mod 2}. This has index 4 in {(e, f) ∈ ℤ₂² : e ≡ f mod 2}, on which (χ, d) is Haar when w is Haar on S₁. So w₀₀ contributes at most 4·½h_{j−2}. The other three sections contribute the same, by symmetry.

(b) By inclusion–exclusion and (III), as in Lemma 3(b), Φ_{j+1} = 4h_j·1_E − g_j, where g_j(z) = Pr(α(w) = 0, F_j(u) > 0, F_j(v) > 0 | π(w) = z). Fix u ∈ 𝓔. Then d(v) = −d(u), χ(v) is uniform on 2ℤ₂, d(w) = χ(v) − χ(u), and given χ(v) the law of v is Haar measure conditioned on (χ(v), d(v)). So by (a), for every set S ⊆ 2ℤ₂ of relative Haar measure m(S), Pr(F_j(v) > 0, d(w) ∈ S | u) ≤ 8h_{j−2}m(S). Multiply by the indicator of F_j(u) > 0 and by ½, and take means: ¼∫_S g_j dm ≤ 4h_{j−2}h_j m(S).

(c) The mean of Φ_{j+1} over E is 4h_{j+1}, and by (b) its oscillation on E is O(h_{j−2}h_j) = O(h_{j+1}²). So ∫Φ_{j+1}² = 4h_{j+1}² + O(h_{j+1}⁴). Use Lemma 3(c). ∎

**Theorem F (survival; uniform law).** There is a constant c with 1/Pr(F_n > 0) = 2n + 2 log n + c + O((log n)/n), n ≥ 2.

*Proof.* By Lemma 5(c), for j ≥ 5, h_j/h_{j+1} = 1 + 2h_j + O(h_j²), so

1/h_{j+1} − 1/h_j = (h_j − h_{j+1})/(h_jh_{j+1}) = 2 + 4h_j + O(h_j²).

As h_j ≤ 1/(2j), summing gives 1/h_j = 2j + O(log j), so h_j = 1/(2j) + O((log j)/j²). So the increment is 2 + 2/j + O((log j)/j²). Sum over j < n; the error terms are summable with tail O((log n)/n). ∎

Numerically c ≈ 0.39 (extrapolated from floating-point values for n ≤ 22; not proved, and not part of `check.sh`).

**Theorem G (size; survivor law).** For every Λ, uniformly for n ≥ 2 and 0 ≤ λ ≤ Λ,

E[e^{−λF_n/n} | F_n > 0] = 1/(1 + 2λ) − (2λ/(1 + 2λ))·(log n)/n + O_Λ(1/n).

So F_n/n converges in law, given F_n > 0, to the exponential law of mean 2. The error of the transform is of exact order (log n)/n for every fixed λ > 0. For every ε > 0, Pr(F_n ≤ εn | F_n > 0) ≤ e·ε/(2 + ε) + O_ε((log n)/n).

*Proof.* Let λ > 0. The transform is 1 − h_n(λ/n)/h_n(∞). By (4), 1/h_n(λ/n) = n(1 + 2λ)/λ + O_Λ(1) = (n(1 + 2λ)/λ)(1 + O_Λ(1/n)). With Theorem F the quotient is (2λ/(1 + 2λ))(1 + (log n)/n + O_Λ(1/n)). For the last claim use 1{F_n ≤ εn} ≤ e·e^{−F_n/(εn)} and λ = 1/ε. ∎

At n = 1 one has F₁ ∈ {0, 2}, and the transform is e^{−2λ}.

**Theorem H (split; survivor pair law).** Let n ≥ 2. Choose g uniformly in {g ∈ G_n : F_n(g) > 0}, then a uniform ordered pair of different leaves fixed by g; by (II), F_n(g) ≥ 4, so there is one. Then for 0 < t < 1

Pr(D/n > t) → 2(1 − t)(−log(1 − t) − t)/t².

*Proof.* Let Q_n be the pair-tilted law and R_n the survivor pair law, both on triples (g, ordered fixed pair), and X = F_n/n. *Change of law:*

dR_n/dQ_n = (4n − 5)/(Pr(F_n > 0)·F_n(F_n − 1)) → 8/X², uniformly on {X ≥ ε} for every ε > 0,

by Theorem F; here Pr is the uniform law. By Theorem E, (X, D/n) converges in law under Q_n to a law Q whose first marginal is the Gamma law of shape 3 and scale 2, with density x²e^{−x/2}/16. It has no atoms, so for continuous ψ on [0, 1]

E_{R_n}[ψ(D/n); X ≥ ε] → E_Q[8X^{−2}ψ(T); X ≥ ε].

By Theorem G the part X < ε has R_n-mass at most eε/(2 + ε) + o(1). Let n → ∞ and then ε → 0. Since E_Q[8X^{−2}] = ∫₀^∞½e^{−x/2}dx = 1, no mass is lost, and D/n converges in law under R_n. For the tail use x^{−2} = ∫₀^∞ue^{−ux}du and Theorem E. With a = 1 − t, ∫_t^1(1 + 2(1−z)u)^{−2}dz = a/(1 + 2au), and with v = 2u

Pr(T > t) = 8a∫₀^∞ u du/((1 + 2u)²(1 + 2au)) = 2a∫₀^∞ v dv/((1 + v)²(1 + av)) = 2a·[−log a/(1 − a)² − 1/(1 − a)].

This is the stated function, and it is continuous. ∎

The two pair laws really differ. The limit of D/n is uniform on [0, 1] under the pair-tilted law; under the survivor pair law Pr(D/n > ½) tends to 4 log 2 − 2 = 0.7726.

## 7. The law of the next level given the present one

The last result describes one step exactly and links §3 to fixed leaves. Let 2 ≤ j < n, let g be uniform in G_n, and let g_j be its image in G_j. By (II) the fixed vertices of g_j form Z_j = F_j/4 quartets. The swap bit of g is constant on each such quartet Q: if w is the section of g at the prefix of Q, then w ∈ S₂, χ(w) is even, and the four bits are χ(w|₀), χ(w|₁) mod 2 by (1), with χ(w|₀) + χ(w|₁) = 3χ(w) even. Let s_Q = ±1 be the sign of the bit. Then Z_{j+1} = Σ_Q(1 + s_Q).

Consider the binary tree whose leaves are the quartets of depth j; the *height* of a node is the number of levels above the leaves. Call a leaf *determined* if it is one of the Z_j fixed quartets; a node of odd height if both children are; a node of even height ≥ 2 if at least one child is. Let Con be the set of nodes of even height ≥ 2 with two determined children.

**Theorem I (uniform law, conditioned on g_j).** For ϑ ≥ 0,

E[exp(−ϑΣ_Qs_Q) | g_j] = cosh(ϑ)^{Z_j}·Π_{y∈Con}(1 + ρ_{y0}ρ_{y1}).  (6)

Here y0, y1 are the children of y, and ρ is defined on determined nodes by: ρ = ∓tanh ϑ at a fixed quartet, with a sign that depends on g_j; ρ_y = ρ_{y0}ρ_{y1} at odd height; ρ_y = (ρ_{y0} + ρ_{y1})/(1 + ρ_{y0}ρ_{y1}) at y ∈ Con; and ρ_y = the ρ of the determined child at the other determined nodes of even height. In particular, given g_j, Z_{j+1} − Z_j has mean 0, variance Z_j and third cumulant 0.

*Proof.* *Coset law.* Given g_j, g acts on level j + 1 as a uniform element of a coset bK, where K is the image of S_j. For k ∈ K, (bk)(vc) = b(v)(c + k_v + b_v). So the pattern of g on the fixed set is uniform on a coset of the restriction U of V_j to the fixed set.

*The restricted space.* For a node y of height i let V^{(y)} be the space V_{i+2} on the subtree of y, U_y its restriction to the fixed quartets below y, and B_y the functional B_{i+2} if i is odd, and the common value of B_{i+1} on the two halves if i is even (the bit of the quartet if i = 0). By Lemma 2 every B_y is onto 𝔽₂, V^{(y)} restricts onto V^{(y0)} and V^{(y1)}, and B_y = B_{y0} + B_{y1} for odd i. We claim, by induction on i: *B_y factors through U_y iff y is determined, and then it is nonzero on U_y; if y ∉ Con then U_y = U_{y0} × U_{y1}; if y ∈ Con then U_y is the subset of U_{y0} × U_{y1} where B_{y0} = B_{y1}.*

- *Height 0.* V₂ = {0000, 1111}. If the quartet is fixed, U_y = 𝔽₂ and B_y is the bit. If not, U_y = 0 and B_y does not factor.
- *Odd i.* V^{(y)} is the full product, so U_y = U_{y0} × U_{y1}. If B_{y0} and B_{y1} both factor, so does their sum B_y, and it is nonzero on the product because each of them is nonzero. If B_{y0} does not factor, there is k ∈ V^{(y0)} with restriction 0 and B_{y0}(k) = 1, and (k, 0) shows that B_y does not factor. The same holds for y1.
- *Even i ≥ 2.* V^{(y)} is the set of pairs (l, r) with B_{y0}(l) = B_{y1}(r), and B_y is the common value.
  - Both factor (y ∈ Con): the condition can be read on the restrictions, which gives U_y. As both take the value 1, so does B_y on U_y.
  - Only B_{y0} factors: given restrictions a, b with lifts l, r, change r if necessary by some k with restriction 0 and B_{y1}(k) = 1. So every pair (a, b) occurs, and B_y = B_{y0} factors and is nonzero. The other case is symmetric.
  - Neither factors: again every pair occurs, and a pair (k₀, k₁) of such elements shows that B_y does not factor.

*The product.* Let X be uniform on U_y, c a fixed vector, Ψ_y = Π exp(−ϑ(−1)^{c_Q+X_Q}) over the fixed quartets Q below y, and ρ_y = E[Ψ_y(−1)^{B_y(X)}]/E Ψ_y for determined y. At a fixed quartet E Ψ = cosh ϑ and ρ = −(−1)^{c_Q}tanh ϑ. If y ∉ Con, the halves are independent, E Ψ_y is the product of the two means, and the rules for ρ_y follow. If y ∈ Con, (X₀, X₁) is an independent pair conditioned on B_{y0}(X₀) = B_{y1}(X₁), an event of probability ½ since B_{y0} is nonzero. So E Ψ_y = E[Ψ_{y0}Ψ_{y1}(1 + (−1)^{B_{y0}+B_{y1}})] = E Ψ_{y0}·E Ψ_{y1}·(1 + ρ_{y0}ρ_{y1}), and in the same way E[Ψ_y(−1)^{B_y}] = E Ψ_{y0}·E Ψ_{y1}·(ρ_{y0} + ρ_{y1}). At the root this is (6).

*Cumulants.* At fixed g_j every ρ is O(ϑ), and at odd height it is a product of two such terms, O(ϑ²). The children of y ∈ Con have odd height, so the factors in (6) are 1 + O(ϑ⁴), and log E[·] = Z_j log cosh ϑ + O(ϑ⁴). ∎

The signs of the ρ depend on the choice of c, the products ρ_{y0}ρ_{y1} do not. When all quartets are fixed, the two rules for ρ are the parallel and series rules for the graph D_m of §3; (6) is the same computation on the part of the graph that the fixed set selects. With independent fair signs the product over Con would be absent, and Z_j would be a Galton–Watson process with 0 or 2 children. It is not: F₅ takes only the values 0, 8, 16, 32, while that process, started from the law of Z₂, would give F₅ = 24 with probability 1/128.

## 8. The path of a survivor (added in version 2)

Theorem G describes the number of fixed leaves at the last level, for an element that has some. We now follow the whole path F₀, F₁, …, F_n of the same element. For j ≤ n let g_j be the image of g ∈ G_n in G_j; then F_j is a function of g_j. A fixed vertex has fixed ancestors. So F_n > 0 forces F_j > 0 for all j ≤ n, and by (II), F₀ = 1, F₁ = 2, F₂ = 4 for n ≥ 2. As in §7 put Z_j = F_j/4 for j ≥ 2, an integer.

**Laws and changes of law.** Pr and E refer to the uniform law on G_n. Pr*_n = Pr(· | F_n > 0) is the survivor law, and E*_n its mean. The condition is on the last level n, for the whole path. Passing from the uniform law to the survivor law costs a factor 1/Pr(F_n > 0), which is of order n; each proof says where this factor is paid. The limit process has a law of its own, 𝐐.

**The limit.** For x ≥ 0 let 𝐏_x be the law on C[0, 1] of the Feller diffusion dX = 2√X dB, X₀ = x, which has generator 2x∂²ₓ and is absorbed at 0. For τ > 0 put

v_τ(a) = a/(1 + 2τa) for 0 ≤ a < ∞, v_τ(∞) = 1/(2τ).  (7)

Since ∂_τv = −2v² and v₀(a) = a, we have 𝐄_x e^{−aX_τ} = e^{−xv_τ(a)} and 𝐏_x(X_τ > 0) = 1 − e^{−x/(2τ)}; this is standard. Also v_σ∘v_τ = v_{σ+τ}.

**Proposition 1 (the limit law).** As x ↓ 0 the laws 𝐏_x(· | X₁ > 0) converge weakly on C[0, 1] to a law 𝐐 with X₀ = 0. Under 𝐐, X_t has for 0 < t < 1 the density

q_t(x) = (e^{−x/(2t)} − e^{−x/(2t(1−t))})/(2t²), x > 0,

and X₁ is exponential of mean 2. On (0, 1), 𝐐 is Markov with transition kernels p_{t−s}(x, dy)H_t(y)/H_s(x), where p is the transition kernel of the unconditioned diffusion and H_t(y) = 1 − e^{−y/(2(1−t))}.

**Theorem J (the path; survivor law).** Let X^n_t = F_{⌊nt⌋}/n for 0 ≤ t ≤ 1.
- (a) Fix 0 < t₁ < … < t_m < 1 and a₁, …, a_m, r ∈ [0, ∞). For b ∈ [0, ∞] let b_m = a_m + v_{1−t_m}(b), b_{i−1} = a_{i−1} + v_{t_i−t_{i−1}}(b_i) for i = m, …, 2, and V(b) = v_{t₁}(b₁). Then

  E*_n[exp(−Σ_ia_iX^n_{t_i} − rX^n_1)] = 2(V(∞) − V(r)) + O((log n)/n).

  This holds for n ≥ 2. The constant in O is uniform for a_i, r in bounded sets; it depends on the times t_i.
- (b) Under the survivor laws Pr*_n, X^n converges in law to 𝐐 in D[0, 1], the time t = 0 included. The linear interpolation Y^n of the points (j/n, F_j/n), 0 ≤ j ≤ n, converges in law to 𝐐 in C[0, 1], and sup_t|X^n_t − Y^n_t| → 0 in Pr*_n-probability.

**Proposition 2 (moments).** Let 2 ≤ j < j + k ≤ n and Δ = Z_{j+k} − Z_j.
- (a) Under the uniform law, E[Δ | g_j] = 0, E[Δ² | g_j] = kZ_j, E[Δ³ | g_j] = (3/2)k(k−1)Z_j and E[Δ⁴ | g_j] ≤ 3k²Z_j² + 4k³Z_j.
- (b) Pr(F_n > 0) ≥ 1/(4(n − 1)) for n ≥ 2.
- (c) Under the survivor law, for n ≥ 2 and 0 ≤ i ≤ i′ ≤ n, E*_n|F_{i′}/n − F_i/n|⁴ ≤ 2¹⁴((i′ − i)/n)².

The plan is short. Theorem I holds conditionally on g_j, so it gives a one-step estimate that can be iterated from any level; this yields (a). For tightness, the fourth moment under the uniform law is small enough to pay for the change of law.

### 8.1 One step and its iteration (uniform law, conditioned on g_j)

Put ϑ₀ = artanh(1/3) = ½ log 2.

**Lemma 6.** Let 0 < μ ≤ ϑ₀ and 2 ≤ j ≤ j + k ≤ n. There is a number ν, depending on g_j, with E[e^{−μZ_{j+k}} | g_j] = e^{−νZ_j} and

1/μ + k/2 ≤ 1/ν ≤ 1/μ + k/2 + μ + 2 log(1 + kμ/2).  (8)

*Proof.* *Size of the factors in (6).* Let ϑ ≤ ϑ₀ and t = tanh ϑ ≤ 1/3. A determined node of height 1 has |ρ| = t². By induction every determined node of odd height has |ρ| ≤ t²: if this holds up to some odd height, a determined node of the next even height has |ρ| ≤ 2t²/(1 − t⁴) ≤ 2.03t², and a determined node of the odd height after that has |ρ| ≤ (2.03t²)² ≤ 4.13t⁴ ≤ 0.46t². So each factor in (6) is 1 + ε_y with |ε_y| ≤ t⁴ ≤ 1/81.

*Number of factors.* A determined node of odd height 2i − 1 has at least 2^i fixed quartets below it: both children are determined, and for i ≥ 2 each of them has a determined child of height 2i − 3. So a node of Con of height 2i has at least 2^{i+1}. Nodes of one height have disjoint subtrees, hence |Con| ≤ Σ_{i≥1}Z_j/2^{i+1} = Z_j/2. Since |log(1 + ε)| ≤ |ε|/(1 − 1/81) for |ε| ≤ 1/81, the logarithm of the product in (6) is at most 0.51t⁴Z_j in absolute value.

*One step.* Σ_Qs_Q = Z_{j+1} − Z_j. So (6) with ϑ = μ gives, with φ_±(μ) = μ − log cosh μ ± 0.51 tanh⁴μ,

e^{−φ₊(μ)Z_j} ≤ E[e^{−μZ_{j+1}} | g_j] ≤ e^{−φ₋(μ)Z_j}.  (9)

From μ²/2 − μ⁴/12 ≤ log cosh μ ≤ μ²/2 and tanh μ ≤ μ we get φ_±(μ) = μ − μ²/2 + κμ⁴ with −0.51 ≤ κ ≤ 0.6. Then

1/φ_± − 1/μ − 1/2 = μ³(1/4 − κμ(1 + μ/2))/(μφ_±).

For μ ≤ ϑ₀ we have μ(1 + μ/2) ≤ 0.4067. So the bracket lies in [0.005, 0.46], and φ_± ≥ μ(1 − μ/2 − 0.51μ³) ≥ 0.8μ. Hence 1/μ + 1/2 ≤ 1/φ_±(μ) ≤ 1/μ + 1/2 + μ. In particular φ₊ and φ₋ map (0, ϑ₀] into itself.

*Iteration.* g_i determines g_{i−1}. Apply (9) at the levels j + k − 1, …, j, each time with the new argument in (0, ϑ₀], and use the tower property: E[e^{−μZ_{j+k}} | g_j] lies between exp(−φ₊^{∘k}(μ)Z_j) and exp(−φ₋^{∘k}(μ)Z_j). Let μ_i be the i-th iterate of either map. Then 1/μ_i ≥ 1/μ + i/2, and 1/μ_k ≤ 1/μ + k/2 + Σ_{i<k}μ_i ≤ 1/μ + k/2 + μ + ∫₀^k dx/(1/μ + x/2). So both iterates satisfy (8). If Z_j > 0, the ν defined by the equality lies between them, and (8) is an interval condition. If Z_j = 0, all later Z vanish, and we take ν = φ₊^{∘k}(μ). ∎

**Lemma 7.** Let ω_k(μ) = μ/(1 + kμ/2).
- (a) For every A there is C_A such that for n ≥ A/ϑ₀, 0 ≤ μ ≤ A/n and 2 ≤ j ≤ j + k ≤ n, |E[e^{−μZ_{j+k}} | g_j] − e^{−ω_k(μ)Z_j}| ≤ C_AZ_j/n².
- (b) There is an absolute constant C with |Pr(Z_{j+k} = 0 | g_j) − e^{−2Z_j/k}| ≤ C(1 + log k)k^{−2}Z_j for 2 ≤ j < j + k ≤ n.

*Proof.* We use |e^{−aZ} − e^{−bZ}| ≤ |a − b|Z for a, b, Z ≥ 0.
(a) For μ = 0 both sides are 1. For μ > 0, (8) gives 0 ≤ ω_k(μ) − ν = ω_k(μ)ν(1/ν − 1/ω_k(μ)) ≤ ω_k(μ)²(μ + 2 log(1 + kμ/2)) ≤ (A/n)²(A + 2 log(1 + A/2)).
(b) Let M = ϑ₀/2 and let ν(M), ν(2M) be the numbers of Lemma 6. By (8), 1/ν ≥ k/2 and 1/ν = k/2 + O(1 + log k) for both, so |ν − 2/k| = O((1 + log k)/k²). Now Pr(Z_{j+k} = 0 | g_j) = E[e^{−MZ_{j+k}} | g_j] − E[e^{−MZ_{j+k}}; Z_{j+k} ≥ 1 | g_j]. For Z ≥ 1, e^{−MZ} ≤ (e^{−MZ} − e^{−2MZ})/(1 − e^{−M}). So the last term is at most (e^{−ν(M)Z_j} − e^{−ν(2M)Z_j})/(1 − e^{−M}) = O((1 + log k)k^{−2})Z_j. The first term is e^{−ν(M)Z_j}. ∎

### 8.2 Proof of Theorem J(a)

Finitely many n can be absorbed in the constant. So let j_i = ⌊nt_i⌋ and take n so large that 2 ≤ j₁ < … < j_m < n and that Lemma 7(a) applies below. Constants depend on the t_i and on a bound for the a_i and r. Put W(b) = Π_ie^{−a_iX^n_{t_i}}·e^{−bX^n_1} for b < ∞ and W(∞) = Π_ie^{−a_iX^n_{t_i}}·1{F_n = 0}. We claim, for b = r and for b = ∞,

E W(b) = 1 − V(b)/n + O((log n)/n²) (uniform law).  (10)

*Proof of (10).* Condition on g_{j_m}. For b < ∞ the last factor is e^{−(4b/n)Z_n}. By Lemma 7(a) its conditional mean is e^{−ηZ_{j_m}} + O(Z_{j_m}/n²) with η = ω_{n−j_m}(4b/n). For b = ∞ use Lemma 7(b): η = 2/(n − j_m), with error O((log n)/n²)Z_{j_m}, because n − j_m ≥ (1 − t_m)n. All other factors lie in [0, 1] and are functions of g_{j_m}, and E Z_j = 1/4 by Theorem C. So the replacement costs O((log n)/n²) in E W(b). The factor at level j_m is now e^{−μ_mZ_{j_m}} with μ_m = 4a_m/n + η = O(1/n). Condition on g_{j_{m−1}}, use Lemma 7(a), and so on down to level 2. With μ_{i−1} = 4a_{i−1}/n + ω_{j_i−j_{i−1}}(μ_i) for i = m, …, 2 and μ₀ = ω_{j₁−2}(μ₁), and since Z₂ is 1 with probability 1/4 and 0 otherwise,

E W(b) = E e^{−μ₀Z₂} + O((log n)/n²) = 1 − (1 − e^{−μ₀})/4 + O((log n)/n²) = 1 − μ₀/4 + O((log n)/n²).

There are m + 1 replacements, and μ_i = O(1/n) throughout. In the variable β = nμ/4 the map ω_k is β ↦ v_{k/n}(β), and 2/(n − j_m) corresponds to v_{(n−j_m)/n}(∞). The times (j_i − j_{i−1})/n, (j₁ − 2)/n and (n − j_m)/n differ from t_i − t_{i−1}, t₁ and 1 − t_m by O(1/n). The map v_τ(β) has Lipschitz constant 1 in β and at most 2β² in τ (for β = ∞ use τ ≥ (1 − t_m)/2). So nμ₀/4 = V(b) + O(1/n), which is (10).

*Change of law.* On {F_n = 0} we have X^n_1 = 0. So Π_ie^{−a_iX^n_{t_i}}·e^{−rX^n_1}·1{F_n > 0} = W(r) − W(∞), with mean (V(∞) − V(r))/n + O((log n)/n²) under the uniform law. For a_i = r = 0 we have V(0) = 0 and V(∞) = v₁(∞) = 1/2, so Pr(F_n > 0) = 1/(2n) + O((log n)/n²), in agreement with Theorem F. Divide. The factor 2n turns the error into O((log n)/n). ∎

### 8.3 Proof of Proposition 2

(a) *One step.* Let ξ = Σ_Qs_Q = Z_{j+1} − Z_j. Both sides of (6) are analytic in ϑ, so Taylor coefficients at 0 can be compared. Every ρ at height ≥ 1 is O(ϑ²): this holds at height 1 and is preserved by the rules. At odd height ≥ 3, ρ is a product of two values at even height ≥ 2, so it is O(ϑ⁴). For y ∈ Con of height 2 both children have height 1, so ρ_{y0}ρ_{y1} = ±tanh⁴ϑ. For y ∈ Con of height ≥ 4 this product is O(ϑ⁸). Let c_± be the number of nodes of Con of height 2 with sign ±. Each has four fixed quartets below it, so c₊ + c₋ ≤ Z_j/4. With cosh(ϑ)^Z = 1 + Zϑ²/2 + (3Z² − 2Z)ϑ⁴/24 + O(ϑ⁶) we read off, given g_j,

E ξ = 0, E ξ² = Z_j, E ξ³ = 0, E ξ⁴ = 3Z_j² − 2Z_j + 24(c₊ − c₋) ≤ 3Z_j² + 4Z_j.  (11)

*k steps.* Fix j, write Z = Z_j and Δ_i = Z_{j+i} − Z_j, and let all means be conditional on g_j. Write Δ_{i+1} = Δ_i + ξ with ξ the increment from level j + i, condition on g_{j+i} and use (11).
- E Δ_i = 0, so E Z_{j+i} = Z, and E Δ_{i+1}² = E Δ_i² + E Z_{j+i}. So E Δ_i² = iZ.
- E Δ_{i+1}³ = E Δ_i³ + 3E[Δ_iZ_{j+i}] = E Δ_i³ + 3E Δ_i² = E Δ_i³ + 3iZ. So E Δ_i³ = (3/2)i(i − 1)Z.
- E Δ_{i+1}⁴ ≤ E Δ_i⁴ + 6E[Δ_i²Z_{j+i}] + 3E Z_{j+i}² + 4E Z_{j+i}, where E[Δ_i²Z_{j+i}] = iZ² + (3/2)i(i − 1)Z and E Z_{j+i}² = Z² + iZ.

Summing over i < k, E Δ_k⁴ ≤ 3k²Z² + (3k³ − 7.5k² + 8.5k)Z, and the last bracket is at most 4k³ because k² + 7.5k − 8.5 ≥ 0 for k ≥ 1.

(b) By Theorem C, E F_n = 1 and E F_n² = 4n − 4. By the Cauchy–Schwarz inequality Pr(F_n > 0) ≥ (E F_n)²/E F_n².

(c) Let 2 ≤ i < i′ = i + k ≤ n. Under the uniform law E Z_i = 1/4 and E Z_i² = (i − 1)/4, so by (a) E|Z_{i′} − Z_i|⁴ ≤ (3/4)k²(i − 1) + k³ ≤ k²(i + k) ≤ nk². *Change of law:* for any W ≥ 0, E*_nW ≤ E W/Pr(F_n > 0) ≤ 4n·E W by (b). So E*_n|F_{i′}/n − F_i/n|⁴ ≤ 4n·256·nk²/n⁴ = 1024(k/n)². If i < i′ ≤ 2, then F_{i′} − F_i ≤ 3 on survival, and 81/n⁴ ≤ 81(k/n)². If i < 2 < i′, use |a + b|⁴ ≤ 8a⁴ + 8b⁴ at level 2; the bound is 8·81/n⁴ + 8·1024((i′ − 2)/n)² ≤ (162 + 8192)(k/n)² for n ≥ 2. All these are at most 2¹⁴(k/n)². ∎

### 8.4 Proof of Proposition 1

For x > 0 the Markov property and (7) give, in the notation of Theorem J(a), 𝐄_x[exp(−Σa_iX_{t_i} − rX₁)] = e^{−xV(r)}, and the same with 1{X₁ = 0} in place of e^{−rX₁} is e^{−xV(∞)}. Hence

𝐄_x[exp(−Σa_iX_{t_i} − rX₁) | X₁ > 0] = (e^{−xV(r)} − e^{−xV(∞)})/(1 − e^{−x/2}) → 2(V(∞) − V(r)) as x ↓ 0.  (12)

*Tightness.* From −log 𝐄_ye^{−aX_τ} = y(a − 2τa² + 4τ²a³ − 8τ³a⁴ + …) the cumulants of orders 2 and 4 are 4τy and 192τ³y, so 𝐄_y(X_τ − y)⁴ = 48τ²y² + 192τ³y. Also 𝐄_xX_s = x and 𝐄_xX_s² = x² + 4sx. For 0 < x ≤ 1 and 0 ≤ s ≤ s + τ ≤ 1 this gives 𝐄_x|X_{s+τ} − X_s|⁴ ≤ 48τ²·5x + 192τ²x = 432τ²x. As 𝐏_x(X₁ > 0) = 1 − e^{−x/2} ≥ 3x/8, the conditioned fourth moment is at most 1152τ². So by Kolmogorov's criterion the laws 𝐏_x(· | X₁ > 0), 0 < x ≤ 1, are tight on C[0, 1]. Every limit point as x ↓ 0 has X₀ = 0 and, by (12), the same transforms at every finite set of times in (0, 1]. These determine the law, so the limit 𝐐 exists.

*Description.* Take m = 1, t₁ = t and r = 0 in (12): 𝐄_𝐐e^{−aX_t} = 2(v_t(a + 1/(2(1−t))) − v_t(a)). Now v_t(a) = 1/(2t) − (1/(4t²))/(a + 1/(2t)), 1/(a + c) = ∫₀^∞e^{−(a+c)x}dx and 1/(2t) + 1/(2(1−t)) = 1/(2t(1−t)). So this is ∫e^{−ax}q_t(x)dx. With a₁ = 0 and general r, (12) is 1 − 2v₁(r) = 1/(1 + 2r), the transform of the exponential law of mean 2. For x > 0, 𝐏_x(· | X₁ > 0) is Markov on (0, 1) with the stated kernels, since H_t(y) = 𝐏_y(X_{1−t} > 0). For continuous f₀, f₁ with compact support in (0, ∞), x ↦ ∫p_{t−s}(x, dy)H_t(y)f₁(y)/H_s(x) is continuous on (0, ∞). So the two-time identity passes to the limit x ↓ 0, and in the same way the identity for finitely many times. As q_s gives no mass to 0, such test functions are enough. ∎

*Remark.* 𝐏_x is the law of the squared Bessel process of dimension 0, and its transform by h(x) = x is that of dimension 4. So 𝐐 is the law of the squared Bessel process R of dimension 4 started at 0, reweighted by 2/R₁. This is standard and is not used.

### 8.5 Proof of Theorem J(b)

*Interpolation.* Let 0 ≤ s < t ≤ 1. If s and t lie in one cell [j/n, (j+1)/n], then E*_n|Y^n_t − Y^n_s|⁴ ≤ (n(t − s))⁴·2¹⁴/n² ≤ 2¹⁴(t − s)², as n(t − s) ≤ 1. Otherwise split at the first and the last lattice point in [s, t] and use |a + b + c|⁴ ≤ 27(a⁴ + b⁴ + c⁴) and Proposition 2(c): E*_n|Y^n_t − Y^n_s|⁴ ≤ 81·2¹⁴(t − s)². Moreover Y^n_0 = 1/n. So by Kolmogorov's criterion the laws of Y^n under Pr*_n are tight on C[0, 1].

*Distance.* X^n_t = Y^n_{⌊nt⌋/n}, so sup_t|X^n_t − Y^n_t| ≤ max_{j<n}|F_{j+1} − F_j|/n. By Proposition 2(c), E*_n[max_j|F_{j+1} − F_j|⁴/n⁴] ≤ Σ_{j<n}2¹⁴/n² = 2¹⁴/n → 0.

*Identification.* Let 𝐐′ be a limit point of the laws of Y^n under Pr*_n. It is a law on C[0, 1] with X₀ = 0. By the distance estimate and (a), its transforms at any finite set of times in (0, 1] are 2(V(∞) − V(r)), and by (12) these are those of 𝐐. So 𝐐′ = 𝐐, and Y^n → 𝐐 in law on C[0, 1]. The Skorokhod distance is at most the uniform distance, so X^n → 𝐐 in law on D[0, 1]. ∎

**What was used.** The path theorem needs from (6) that the signs have conditional mean 0 and total variance Z_j, and that the dependence between quartets enters only at fourth order, through at most Z_j/2 nodes. It says nothing about which fixed leaves share ancestors; that is the subject of §§9 and 10. A rate on path space is not proved.

## 9. The split depths of k marked fixed leaves (added in version 2)

Theorems C, E and H concern two fixed leaves. We now take any fixed number k of them. (There is no Theorem K, since K is the Kolakoski sequence.)

**Depth vectors.** Order the leaves lexicographically. For k ≥ 1 and 𝐞 = (e₁, …, e_{k−1}) let N_{n,𝐞}(g) be the number of k-tuples x₁ < … < x_k of leaves fixed by g such that the common prefix of x_i and x_{i+1} has length exactly e_i, for every i. For k = 1, 𝐞 is empty and N_{n,𝐞} = F_n. For k = 2, N_{n,(e)} = C_{n,e}/2, since C_{n,e} counts ordered pairs.

At its first split a k-tuple is cut into its part with next bit 0 and its part with next bit 1. So the minimum of 𝐞 occurs exactly once. Call 𝐞 *admissible* if it is empty, or if its minimum is attained at exactly one index i and both (e₁, …, e_{i−1}) and (e_{i+1}, …, e_{k−1}) are admissible. If 𝐞 is not admissible, no k-tuple of leaves has this vector. For k = 4 admissible means e₁ ≠ e₂, e₂ ≠ e₃, and e₂ < e₁ if e₁ = e₃. In an admissible vector each index names one split of the tree spanned by the k leaves. Call an admissible 𝐞 *doubled* if some split, at depth e say, has a further split on both sides and both of these next splits have depth e + 1. For k = 4 doubled means e₁ = e₃ = e₂ + 1.

**Laws and changes of law.** Three laws occur.
- The uniform law on G_n: Pr and E.
- The *k-tilted law*: the uniform law with density C(F_n, k)/E C(F_n, k), where C(·, ·) is a binomial coefficient, then a uniform k-set of leaves fixed by g. It gives every pair (g, k-set of fixed leaves) the same mass. For k = 2 it is the pair-tilted law with the order of the pair forgotten.
- The *survivor k-set law*: the uniform law conditioned on F_n ≥ k, without a tilt, then a uniform k-set of leaves fixed by g. Under this law and k ≤ 8, n ≥ 3 the condition is just F_n > 0, by §9.3.

In the last two laws list the k-set as x₁ < … < x_k and let D = (D₁, …, D_{k−1}) be its depth vector.

**Theorem L (exact means; uniform law).** Let k ≥ 1 and n ≥ 3, and let 𝐞 be admissible with all e_i ≤ n − 4.
- (a) If 𝐞 is not doubled, E N_{n,𝐞} = 2^{k−1}.
- (b) In all cases E N_{n,𝐞} ≤ 2^{4k−3}.
- (c) If k = 4 and e₁ = e₃ = e₂ + 1, then E N_{n,𝐞} = 16.

So for four marks the mean is 8 for every triple of depths ≤ n − 4 that a binary tree allows, except on the line e₁ = e₃ = e₂ + 1, where it is 16.

**Corollary (uniform law).** With r = n − 3 ≥ 1, E[F_n(F_n−1)(F_n−2)(F_n−3)] = 192r³ + 528r² + 732r + 18. For n = 3 the value is 210. For every fixed k, E C(F_n, k) = (2n)^{k−1}(1 + O_k(1/n)).

**Theorem M (uniform limit; k-tilted law).** Fix k ≥ 2. The total variation distance between the law of D and the uniform law on {0, …, n−1}^{k−1} is O_k(1/n). So D/n converges in law to k − 1 independent uniform variables on [0, 1]. With probability 1 − O_k(1/n) the D_i are distinct, and then each of their (k−1)! orders has probability 1/(k−1)! + O_k(1/n). In particular, for k = 4 the first split of the four leaves is two against two (D₂ smallest) with probability 1/3 + O(1/n), and one against three with probability 2/3 + O(1/n).

**Theorem N (joint with the size; k-tilted law).** Fix k ≥ 2. Then (F_n/n, D/n) converges in law to (X₀ + Σ_{i<k}(1 − T_i)X_i, T₁, …, T_{k−1}), where the T_i are uniform on [0, 1], X₀, …, X_{k−1} are Gamma variables of shape 2 and scale 2, and all of them are independent. The limit of F_n/n is the Gamma law of shape k + 1 and scale 2.

**Theorem O (survivor k-set law).** Fix k ≥ 2. Then D/n converges in law to the law on [0, 1]^{k−1} with density

k·2^k∫₀^∞u^{k−1}(1 + 2u)^{−2}Π_{i=1}^{k−1}(1 + 2(1 − t_i)u)^{−2}du.

This is a symmetric mixture of product laws, and not a law of independent uniforms. For k = 4 the factor in front is 64. In the limit all (k−1)! orders of the D_i are still equally likely.

For k = 2, Theorems N and O give the limits in Theorems E and H.

The limit laws in Theorems M, N and O are the known ones for critical branching [HJR, HPP]; see §14. What is added is that they hold for G_n, where the two subtrees below a fixed vertex are dependent, together with Theorem L and the rate in Theorem M.

### 9.1 Lift and join

Put Ω = 2ℤ₂ × 2ℤ₂ with its Haar probability measure. By (II), Pr(𝓔) = 1/4 and F_j(g) > 0 implies g ∈ 𝓔 for j ≥ 2.

*Given 𝓔, (χ, d) is uniform on Ω.* The closed image of (π, χ): P → Δ × ℤ₂ contains (ρ, 1) and (σ, 0), hence their commutator, which is (ρ^{±2}, 0), hence every (ρ^t, s) with t ≡ s mod 2. As d ≡ χ mod 2, these are all its elements with α = 0. Its Haar measure restricted to the open subgroup of elements with t and s even is Haar measure on Ω.

For a function R ≥ 0 on G_j, j ≥ 2, that vanishes when F_j = 0, let [R](b, t) be the conditional mean of R given g ∈ 𝓔, χ(g) = b, d(g) = t. It is a function on Ω. Integrals below are for the Haar probability measures on Ω and on 2ℤ₂. Put

R^χ(b) = ∫[R](b, t)dt, R^d(t) = ∫[R](b, t)db, so that ∫R^χ = ∫R^d = 4E R.

From functions on level j we form functions on level j + 1; (u, v) are the sections of w:
- the *lift* (LR)(w) = 1{α(w) = 0}(R(u) + R(v)), which is the lift of §4 for ε = 0, now without the assumption of symmetry;
- the *join* (R₁ ∗ R₂)(w) = 1{α(w) = 0}R₁(u)R₂(v).

They vanish when F_{j+1} = 0. Let Ω′ = {(c, δ) ∈ Ω : c ≡ δ mod 4}, a subgroup of mass ½.

**Lemma 8.** Let j ≥ 2. [R₁ ∗ R₂] and [LR] vanish off Ω′. For (c, δ) ∈ Ω′ put b = (3c − δ)/2 and b′ = (3c + δ)/2. Then

[R₁ ∗ R₂](c, δ) = ∫[R₁](b, t)[R₂](b′, −t)dt, [LR](c, δ) = R^χ(b) + R^χ(b′).

Moreover E LR = E R and E(R₁ ∗ R₂) = ⅛∫R₁^d(t)R₂^d(−t)dt.

*Proof.* Let w be Haar on S₁. If one of u, v is in 𝓔, so is the other, since α(u) = α(v) and, if α(u) = 0, d(v) = −d(u) by Lemma 1. So both functions vanish unless u ∈ 𝓔, an event of probability ¼ by (I). On this event (χ(u), d(u)) is uniform on Ω. By (III), given all of u, χ(v) is uniform on 2ℤ₂. So (χ(u), d(u), χ(v)) is uniform on (2ℤ₂)³. Given u and χ(v), v has Haar measure conditioned on its values of π and χ, so R₂(v) has conditional mean [R₂](χ(v), −d(u)). Taking then the mean over u given (χ(u), d(u)),

E[R₁(u)R₂(v) | χ(u) = b, d(u) = t, χ(v) = b′] = [R₁](b, t)[R₂](b′, −t).

In the same way R(u) has conditional mean [R](b, t) and R(v) has conditional mean [R](b′, −t). By (1), χ(w) = (b + b′)/3 and d(w) = b′ − b. The map (b, b′) ↦ ((b + b′)/3, b′ − b) is an injective continuous homomorphism on (2ℤ₂)², with image Ω′: if c = (b + b′)/3 and δ = b′ − b, then 3c − δ = 2b ∈ 4ℤ₂, so c ≡ δ mod 4; conversely, for (c, δ) ∈ Ω′ the numbers (3c ∓ δ)/2 lie in 2ℤ₂. So given u ∈ 𝓔, (χ(w), d(w)) is uniform on Ω′, and t = d(u) is uniform and independent of it. If w ∈ 𝓔 and (χ(w), d(w)) ∈ Ω′, then χ(u) = (3χ(w) − d(w))/2 is even, so d(u) is even, and α(u) = χ(w) mod 2 = 0; so u ∈ 𝓔. Hence {w ∈ S₁, u ∈ 𝓔} = {w ∈ 𝓔, (χ(w), d(w)) ∈ Ω′}. This gives the two formulas. For the means multiply by Pr(S₁) = ½: E LR = ½·2·E R, and E(R₁ ∗ R₂) = ½·¼·∭[R₁](b, t)[R₂](b′, −t) db db′ dt. ∎

**Lemma 9 (one lift smooths).** Let R′ = LR, on level j + 1, and m = E R. Then R′^χ and R′^d are the constant 4m on 2ℤ₂. Hence [L²R] = 8m·1_{Ω′}. In the sup norm, ‖[L^iR]‖ ≤ 2‖[R]‖ for all i ≥ 0.

*Proof.* Fix b ∈ 2ℤ₂ and let t run over the class b + 4ℤ₂, of mass ½. Since 3b ∓ b ∈ 4ℤ₂, 3b ∓ t runs uniformly over 4ℤ₂, so (3b ∓ t)/2 is uniform on 2ℤ₂ for each sign. By Lemma 8, R′^χ(b) = ½·2·∫R^χ = 4m. Now fix t and let b run over t + 4ℤ₂. Again 3b ∓ t is uniform on 4ℤ₂, so R′^d(t) = 4m. Lemma 8 applied to R′ gives [L²R] = 8m on Ω′ and 0 off Ω′. The bound is trivial for i = 0 and clear from Lemma 8 for i = 1. For i ≥ 2, L^{i−2}R has mean m, so [L^iR] = 8m·1_{Ω′}, and 8m = 2∫[R] ≤ 2‖[R]‖. ∎

**Lemma 10.** For j ≥ 3, F_j = LF_{j−1}, E F_j = 1, [F_j] = 8·1_{Ω′} and F_j^χ = F_j^d = 4.

*Proof.* F_j = LF_{j−1} holds because a fixed leaf lies below a fixed first bit. By (II), [F₂] = 4 on Ω, so E F₂ = 1 and F₂^χ = 4. Lemma 8 gives [F₃] = 8·1_{Ω′}. Lemma 9 with m = 1 gives the rest. ∎

### 9.2 Proof of Theorem L

*Recursion.* Sort a k-tuple counted by N_{n,𝐞} by its first bits. Write 𝐞 − 1 for the vector with all entries lowered by 1. A nonempty tuple of fixed leaves forces α = 0. So

N_{n,𝐞} = L N_{n−1,𝐞−1} if min 𝐞 ≥ 1; N_{n,𝐞} = N_{n−1,𝐞′−1} ∗ N_{n−1,𝐞″−1} if min 𝐞 = 0 is attained at the index i,  (13)

with 𝐞′ = (e₁, …, e_{i−1}) and 𝐞″ = (e_{i+1}, …, e_{k−1}); an empty vector stands for one mark, F_{n−1}. If all e_i ≤ n − 4, then at a split of depth e the two subtrees have height n − e − 1 ≥ 3. So Lemma 10 applies to every single mark that occurs.

(b) We show ‖[N_{n,𝐞}]‖ ≤ 2^{4k−1} by induction on k. For k = 1 it is 8. For k ≥ 2, N_{n,𝐞} = L^e(R₁ ∗ R₂) with e = min 𝐞 and R₁, R₂ counts for i and k − i marks. By Lemma 8, ‖[R₁ ∗ R₂]‖ ≤ ‖[R₁]‖·‖[R₂]‖, and by Lemma 9 all the lifts together cost one factor 2. So the bound is 2·2^{4i−1}·2^{4(k−i)−1} = 2^{4k−1}. Then E N_{n,𝐞} ≤ ¼·2^{4k−1}.

(a) Lifts keep means, so E N_{n,𝐞} = E(R₁ ∗ R₂). If 𝐞 is not doubled, at least one of R₁, R₂ is a single mark or a lift; otherwise both are joins, and both next splits have depth e + 1. Say it is R₂; the other case is the same. By Lemmas 9 and 10, R₂^d is the constant 4E R₂. By Lemma 8, E(R₁ ∗ R₂) = ⅛·4E R₂·∫R₁^d = 2·E R₁·E R₂. The vectors belonging to R₁ and R₂ are admissible and not doubled. So induction from E F = 1 gives 2·2^{i−1}·2^{k−i−1} = 2^{k−1}.

(c) Here N_{n,𝐞} = L^{e₂}(R ∗ R) with R = F_m ∗ F_m and m = n − e₂ − 2 ≥ 3. By Lemmas 8 and 10, on Ω′ [R] = 64∫1{b ≡ t}1{b′ ≡ −t}dt with congruences mod 4. As −t ≡ t mod 4 for even t, this is 32·1{b ≡ b′ mod 4} = 32·1{δ ∈ 4ℤ₂}. For (c, δ) ∈ Ω′ with δ ∈ 4ℤ₂ also c ∈ 4ℤ₂. So R^d(t) = 16·1{t ∈ 4ℤ₂}, and E(R ∗ R) = ⅛·256·½ = 16. ∎

*What the shared coordinate does.* R^d is the conditional mean of the pair count with split depth 0, given the dihedral coordinate. Its mean over 𝓔 is 8, but it is carried by half of 𝓔. So ∫R^d(t)R^d(−t)dt is twice the product of the means. One lift on either side removes this completely.

*Remark (one level deeper).* Part (a) holds for all e_i ≤ n − 3, and for k = 4 the doubled triple (n−3, n−4, n−3) (n ≥ 4) has mean 8, not 16. Now single marks F₂ also occur. By (II), [F₂] = 4 on Ω, so F₂^d = 4 = 4E F₂, and the proof of (a) is unchanged; the lifts in it start at level ≥ 2. For the triple, R = F₂ ∗ F₂ has [R] = 16·1_{Ω′} and R^d = 8, so E(R ∗ R) = ⅛·64 = 8. (This remark is due to the reader who checked this section.)

### 9.3 Proof of the corollary

**Octets.** For n ≥ 3 the leaves fixed by g form full blocks of 8 leaves with a common prefix of length n − 3. Indeed, let a leaf be fixed and let w be the section of g at its prefix of length n − 3. Then F₃(w) > 0. But F₃ = LF₂ = 1{α = 0}·4(1_𝓔(u) + 1_𝓔(v)) takes only the values 0 and 8, since u ∈ 𝓔 iff v ∈ 𝓔 (proof of Lemma 8).

Let q_l be the mean number of l-sets of fixed octets. Choosing one leaf in each octet, 8^lq_l = Σ_𝐞E N_{n,𝐞} over the vectors 𝐞 of length l − 1 with all entries ≤ n − 4, of which there are r values for each entry. By Theorem L:
- 8q₁ = 1 and 64q₂ = 2r;
- 512q₃ = 4r(r − 1), as the admissible pairs are those with e₁ ≠ e₂ and none is doubled;
- 4096q₄ = 8r(r−1)(r−2) + 8·r(r−1)/2 + 8(r−1): triples of distinct depths, triples e₁ = e₃ > e₂, and the extra 8 for each of the r − 1 doubled triples.

A set of four fixed leaves meets 4, 3, 2 or 1 octets. So E C(F_n, 4) = 4096q₄ + 3·28·64·q₃ + (2·56·8 + 28²)q₂ + 70q₁ = 4096q₄ + 42r(r − 1) + 52.5r + 8.75 = 8r³ + 22r² + 30.5r + 0.75. Multiply by 24. For n = 3, F₃ = 8 with probability 1/8, and 24·70/8 = 210.

*General k.* The number of vectors in {0, …, n−4}^{k−1} with two equal entries or two entries that differ by 1 is O_k(n^{k−2}). All other vectors are admissible and not doubled. By Theorem L(a), (b), 8^kq_k = (2n)^{k−1} + O_k(n^{k−2}). A k-set of fixed leaves that meets only l < k octets is determined by these octets up to at most 2^{8l} choices. So the mean number of such sets is O_k(Σ_{l<k}q_l) = O_k(n^{k−2}). These are exactly the k-sets with some depth ≥ n − 3. Together

E C(F_n, k) = (2n)^{k−1} + O_k(n^{k−2}).  (14) ∎

### 9.4 Proof of Theorem M

Under the k-tilted law all pairs (g, k-set) have the same mass, so the probability of D = 𝐞 is E N_{n,𝐞}/E C(F_n, k). Let 𝒟 be the set of 𝐞 ∈ {0, …, n−4}^{k−1} whose entries differ pairwise by at least 2. On 𝒟 this probability is 2^{k−1}/E C(F_n, k) = n^{−(k−1)}(1 + O_k(1/n)), by Theorem L(a) and (14). The complement of 𝒟 in {0, …, n−1}^{k−1} has O_k(n^{k−2}) elements, so its uniform mass is O_k(1/n). Hence 𝒟 has tilted mass 1 − O_k(1/n), and its complement has tilted mass O_k(1/n). So the total variation distance is O_k(1/n). The order of the entries is a function of D, and under the uniform law on the grid each strict order has probability 1/(k−1)! + O_k(1/n). For k = 4, D₂ is the smallest in 2 of the 6 orders. ∎

### 9.5 Proof of Theorem N

Write E_k for the mean under the k-tilted law. Let m ≥ 0 and let h be continuous on [0, 1]^{k−1}. For k marked fixed leaves, C(F_n − k, m) counts the sets of m further fixed leaves. Let m₀, …, m_k be the numbers of further leaves before, between and after the marked ones, so Σm_i = m. The common prefix length of two leaves is the minimum of the adjacent ones between them. So if 𝐞 is the depth vector of all k + m leaves, then D_i is the minimum of the m_i + 1 entries of 𝐞 between the i-th and the (i+1)-st marked leaf. Hence

E_k[C(F_n − k, m)h(D/n)] = (E C(F_n, k))^{−1}Σ_{m₀+…+m_k=m}Σ_𝐞E N_{n,𝐞}·h(block minima/n),

where 𝐞 runs over the vectors of length k + m − 1. By (14) and Theorem M for k + m marks, the inner sum is (2n)^{k+m−1}(𝐄h(block minima of independent uniforms) + o(1)). The minimum of m_i + 1 independent uniforms has density (m_i + 1)(1 − t)^{m_i}, and the blocks are disjoint. So

E_k[(m!)^{−1}(F_n/n)^mh(D/n)] → 2^mΣ_{m₀+…+m_k=m}∫h(t)Π_{i=1}^{k−1}(m_i + 1)(1 − t_i)^{m_i}dt.  (15)

Here m!·C(F_n − k, m) was replaced by F_n^m. The difference is a polynomial in F_n of degree < m, and after division by n^m its mean tends to 0, by induction on m.

Multiply the right side of (15) by (−s)^m and sum over m, for |s| < ½. The end blocks m₀ and m_k give a factor (1 + 2s)^{−1} each, and the result is ∫h(t)(1 + 2s)^{−2}Π_{i<k}(1 + 2(1 − t_i)s)^{−2}dt. This is 𝐄[e^{−sX}h(T)] for the limit (X, T) in the theorem. So (15) says that all mixed moments converge to those of (X, T). For h = 1 the transform is (1 + 2s)^{−2}(∫₀¹(1 + 2ts)^{−2}dt)^{k−1} = (1 + 2s)^{−(k+1)}, the Gamma law of shape k + 1 and scale 2, which has exponential moments. So the sequence is tight, and by uniform integrability from the next moments any weak limit has the same mixed moments. For h ≥ 0 the measure 𝐄[1{X ∈ ·}h(T)] is determined by its moments, as it is at most sup h times the Gamma law. So the weak limit is unique. ∎

### 9.6 Proof of Theorem O

By Theorem F, Pr(F_n > 0) ~ 1/(2n). By Theorem G, F_n/n given F_n > 0 converges in law to the exponential law of mean 2, which has no atom at 0. So Pr(F_n ≥ k | F_n > 0) → 1, and both statements hold as well under the condition F_n ≥ k. *Change of law:* on pairs (g, k-set), the survivor k-set law has density E C(F_n, k)/(Pr(F_n ≥ k)·C(F_n, k)) with respect to the k-tilted law. With X_n = F_n/n and (14) this is

(2n)^{k−1}·2n·k!/(n^kX_n^k)·(1 + o(1)) = 2^kk!·X_n^{−k}(1 + o(1)), uniformly on {X_n ≥ ε} for every ε > 0.

By Theorem N, for continuous h the survivor means of h(D/n)1{X_n ≥ ε} converge to 𝐄[2^kk!X^{−k}h(T)1{X ≥ ε}]. The survivor mass of {X_n < ε} tends to 1 − e^{−ε/2}. First n → ∞, then ε → 0. No mass is lost: X has density x^ke^{−x/2}/(k!2^{k+1}), so 𝐄[2^kk!X^{−k}] = ∫₀^∞½e^{−x/2}dx = 1. Now insert X^{−k} = ∫₀^∞(u^{k−1}/(k−1)!)e^{−uX}du and the transform from §9.5. This gives the density. It is symmetric in t₁, …, t_{k−1} and ties have limiting mass 0, so all orders are equally likely in the limit. ∎

The two laws differ clearly. For k = 4 each D_i/n is uniform in the limit under the 4-tilted law; under the survivor law its limit density is 1/5 at t = 0 and unbounded as t → 1.

## 10. All macroscopic splits of a survivor (added in version 3)

Theorem O describes k marked fixed leaves. We now keep all fixed leaves of a survivor and record every split of two neighbours, except those at a height that is o(n).

**The points.** Let F_n(g) > 0 and let z₁ < … < z_{F_n} be all leaves fixed by g, in lexicographic order. Let e_i be the length of the common prefix of z_i and z_{i+1}, 1 ≤ i < F_n; so (e₁, …, e_{F_n−1}) is the depth vector of the whole list. Put

X_n = F_n/n, Ξ_n = Σ_{i=1}^{F_n−1} δ_{(i/n, 1 − e_i/n)},

with δ_p the unit mass at p. The point (i/n, 1 − e_i/n) is the *split* between z_i and z_{i+1}, and 1 − e_i/n ∈ [1/n, 1] is its *height*. In this section y denotes heights. Let 𝒮 = [0, ∞) × (0, 1], and let 𝓜(𝒮) be the space of locally finite measures on 𝒮 with the vague topology, whose test functions are the continuous ψ ≥ 0 with compact support, ψ ∈ C_c⁺(𝒮). A set is relatively compact in 𝒮 iff it lies in some [0, A] × [y₀, 1] with y₀ > 0.

**The limit 𝐂.** Let Ξ° be a Poisson measure on (0, ∞) × (0, ∞) with intensity dx dy/(2y²). Let X be the first abscissa of a point of height ≥ 1, and let Ξ be the restriction of Ξ° to (0, X) × (0, 1). The points of height ≥ 1 have rate ∫₁^∞dy/(2y²) = ½ per unit of x. So X is exponential of mean 2 and is independent of the points of height < 1. Hence, given X, Ξ is a Poisson measure on (0, X) × (0, 1) with intensity dx dy/(2y²). Call the law of (X, Ξ) 𝐂. It is a coalescent point process, a classical object for critical branching; see §14.

**Laws and changes of law.** Pr and E are the uniform law on G_n, Pr*_n and E*_n the survivor law. No law here is size-weighted except the k-tilted one, with mean E_k. The survivor k-set law of §9 is now written Pr^{(k)}_n. The *marked survivor law* Pr*_{n,k} is the survivor law, followed on {F_n ≥ k} by the choice of a uniform k-set of fixed leaves; on {F_n < k} no leaves are marked. The changes are:
- (i) *uniform to survivor*: if W ≥ 0 vanishes when F_n = 0, then E*_nW = E W/Pr(F_n > 0) exactly;
- (ii) *uniform to k-tilted*: exact, every pair (g, k-set of fixed leaves) gets the same mass;
- (iii) *k-tilted to survivor k-set*: the density is E C(F_n, k)/(Pr(F_n ≥ k)·C(F_n, k)), as in §9.6;
- (iv) *marked survivor to survivor k-set*: Pr^{(k)}_n is Pr*_{n,k} conditioned on F_n ≥ k. The total variation distance is Pr*_n(F_n < k), which tends to 0 by Theorem G, and is 0 for k ≤ 8 and n ≥ 3 by §9.3.

Bold 𝐄 denotes means under the limit laws.

**Theorem P (all macroscopic splits; survivor law).** Under Pr*_n, (X_n, Ξ_n) converges in law to (X, Ξ) in [0, ∞) × 𝓜(𝒮). Equivalently, for every λ ≥ 0 and ψ ∈ C_c⁺(𝒮),

E*_n exp(−λX_n − ∫ψ dΞ_n) → 𝐄 exp(−λX − ∫ψ dΞ).  (16)

Because 𝒮 contains its edges x = 0 and y = 1, no split can escape through them. No split escapes to x = ∞ either, since all abscissae are below X_n, which converges jointly; the vague topology alone would not exclude this (see the odometer in §12). So a split is lost only if its height tends to 0.

**Corollary (families; survivor law).** For 0 < y < 1 let 𝒩_n(y) be the number of splits of height ≥ y. Then 𝒩_n(y) + 1 is the number of vertices of depth ⌊(1−y)n⌋ + 1 that have a fixed leaf below them. Jointly for finitely many y, (X_n, 𝒩_n(y)) converges in law to (X, Ξ((0, X) × [y, 1))). Given X, the limit of 𝒩_n(y) is Poisson of mean X(1/y − 1)/2, so the limit of 𝒩_n(y) + 1 is geometric on {1, 2, …} with mean 1/y. Moreover, for fixed y,

E*_n𝒩_n(y) = 1/y − 1 − (1/y)(1/y − 1)(log n)/n + O_y(1/n).  (17)

For critical Galton–Watson processes the family count is the reduced process of Fleischmann and Siegmund-Schultze [FS] (not opened by us), and its geometric limit law is classical.

**What is used, and the shared coordinate.** The two sections of a fixed vertex are dependent. This dependence is dealt with once, in Lemmas 8 and 9 and Theorem L, and enters below only through (14) and Theorem M. The new steps use first moments, the planar order, and sampling for a given g. Independence of two sections is nowhere used; it appears only in the limit.

The plan: few fixed leaves lie in small families (§10.1); the law of k marks is that of k uniform marks on 𝐂 (§10.2); as k → ∞ the marks find all families that are not small (§10.3).

### 10.1 Small families

**Lemma 11 (many-to-one; uniform law).** Let l, m ≥ 0, let R ≥ 0 be a function on G_l, and let g be uniform in G_{m+l}. Then E Σ_{|v|=m, g(v)=v} R(g|_v) = E R, where g|_v is the section of g at v.

*Proof.* For m = 0 there is nothing to prove. Let m = 1. A vertex of depth 1 is fixed iff α(g) = 0, and then both are fixed. Pr(α(g) = 0) = ½, and given α(g) = 0 each of the two sections is Haar by (I), so the mean is ½·2·E R. Let m ≥ 2. A vertex cv′, c a bit, is fixed by g iff α(g) = 0 and v′ is fixed by g|_c, and g|_{cv′} = (g|_c)|_{v′}. So the sum over depth m is the sum over depth 1 of the function h ↦ Σ_{|v′|=m−1, h(v′)=v′}R(h|_{v′}). Use the case m = 1 and induction. ∎

**Lemma 12 (small families; survivor law).** Let 0 < y < 1, η > 0, and let j_n be integers with (n − j_n)/n → y. Let 𝒜_n be the number of fixed vertices v of depth j_n with a fixed leaf below them, and 𝒜_n^η the number of those with at most ηn fixed leaves below them. Then

E*_n𝒜_n → 1/y, E*_n𝒜_n^η → (1/y)(1 − e^{−η/(2y)}) ≤ η/(2y²).  (18)

*Proof.* Put l = n − j_n. The number of fixed leaves below a fixed vertex v is F_l(g|_v). Lemma 11 with R = 1{1 ≤ F_l ≤ ηn} gives E 𝒜_n^η = Pr(1 ≤ F_l ≤ ηn) under the uniform laws. Since 𝒜_n^η = 0 when F_n = 0, change of law (i) gives

E*_n𝒜_n^η = Pr(F_l > 0)·Pr(F_l ≤ ηn | F_l > 0)/Pr(F_n > 0).

By Theorem F the quotient of the two survival probabilities tends to 1/y. By Theorem G, at level l, F_l/l given F_l > 0 converges in law to the exponential law of mean 2. The limiting distribution function is continuous, so the distribution functions converge uniformly, and as ηn/l → η/y the middle factor tends to 1 − e^{−η/(2y)}. Use 1 − e^{−x} ≤ x. For 𝒜_n take R = 1{F_l > 0}: E*_n𝒜_n = Pr(F_l > 0)/Pr(F_n > 0) exactly. ∎

### 10.2 k marks: Theorems N and O with the block sizes kept

Fix k ≥ 2. For a k-set of fixed leaves let ζ₀, …, ζ_k be the numbers of other fixed leaves before the first mark, strictly between consecutive marks, and after the last mark. So F_n = k + Σζ_i. Let D be the depth vector of the marks, ζ = (ζ₀, …, ζ_k). The limits of the ζ_i/n are called Λ_i (no relation to the bound Λ of §§5, 6).

**Proposition 3 (k-tilted law).** Under the k-tilted law (ζ/n, D/n) converges in law to (Λ, T) = (Λ₀, …, Λ_k, T₁, …, T_{k−1}). Here T_i is uniform on [0, 1], Λ₀ and Λ_k are exponential of mean 2, Λ_i = (1 − T_i)Γ_i for 1 ≤ i ≤ k − 1 with Γ_i Gamma of shape 2 and scale 2, and T₁, …, T_{k−1}, Γ₁, …, Γ_{k−1}, Λ₀, Λ_k are independent. Equivalently: Λ₀, …, Λ_k are independent exponentials of mean 2, and given them the H_i = 1 − T_i are independent with Pr(H_i ≤ y | Λ) = exp(−Λ_i(1/y − 1)/2), 0 < y ≤ 1.

*Proof.* Let m₀ + … + m_k = m and let ψ be continuous on [0, 1]^{k−1}. As in §9.5, a k-set of fixed leaves together with a choice of m_i further fixed leaves in block i, for every i, is a (k + m)-set of fixed leaves, in which the composition (m₀, …, m_k) tells which leaves are the marks. There D_i is the minimum of the m_i + 1 entries of the depth vector 𝐞 of the (k + m)-set between the i-th and the (i+1)-st mark. Write b(𝐞) for the vector of these k − 1 block minima. The difference to §9.5 is that we do not sum over the compositions. By (ii), used for k and for k + m marks,

E_k[Π_{i=0}^kC(ζ_i, m_i)·ψ(D/n)] = (E C(F_n, k+m)/E C(F_n, k))·E_{k+m}[ψ(b(D′)/n)],

where D′ is the depth vector under the (k+m)-tilted law. By (14) the quotient is (2n)^m(1 + O(1/n)). By Theorem M for k + m marks, D′/n converges in law to k + m − 1 independent uniform variables, and ψ∘b is continuous. The minimum of m_i + 1 independent uniforms has density (m_i + 1)(1 − t)^{m_i}, and the blocks are disjoint. So

n^{−m}E_k[Π_iC(ζ_i, m_i)ψ(D/n)] → 2^m∫ψ(t)Π_{i=1}^{k−1}(m_i + 1)(1 − t_i)^{m_i}dt.  (19)

The difference Π_im_i!C(ζ_i, m_i) − Π_iζ_i^{m_i} is a polynomial in the ζ_i of total degree < m. By (19) for smaller m and ψ = 1, and induction on m, its mean is O(n^{m−1}). Hence

E_k[Π_i(ζ_i/n)^{m_i}ψ(D/n)] → 2^mΠ_{i=0}^km_i!·∫ψ(t)Π_{i=1}^{k−1}(m_i + 1)(1 − t_i)^{m_i}dt.

This is 𝐄[Π_iΛ_i^{m_i}ψ(T)] for (Λ, T) as first described, since 𝐄Λ_i^{m_i} = m_i!2^{m_i} for i = 0, k, and 𝐄[Λ_i^{m_i} | T_i] = (1 − T_i)^{m_i}(m_i + 1)!2^{m_i} for the others.

*From moments to laws.* The second moments of ζ/n are bounded, so the laws of (ζ/n, D/n) are tight. Let (Λ′, T′) have a subsequential limit law. All moments are bounded, so by uniform integrability 𝐄[ΠΛ′_i^{m_i}ψ(T′)] = 𝐄[ΠΛ_i^{m_i}ψ(T)] for all m_i and all continuous ψ. For ψ ≥ 0 the measure A ↦ 𝐄[1{Λ ∈ A}ψ(T)] on [0, ∞)^{k+1} is at most sup ψ times the law of Λ, for which 𝐄e^{cΣΛ_i} < ∞ if c < ½ (second description). So it is determined by its moments, and it equals the same measure for (Λ′, T′). As ψ ≥ 0 is arbitrary, the joint laws agree.

*The two descriptions.* If H is uniform on [0, 1] and Γ is independent of it with density xe^{−x/2}/4, then (HΓ, H) has density (1/y)·(ℓ/y)e^{−ℓ/(2y)}/4 = (ℓ/(4y²))e^{−ℓ/(2y)} at (ℓ, y). With u = 1/y its integral over 0 < y < 1 is (ℓ/4)∫₁^∞e^{−ℓu/2}du = ½e^{−ℓ/2}, and its integral over 0 < y < y₁, divided by this, is exp(−ℓ(1/y₁ − 1)/2). ∎

**Proposition 4 (survivor k-set law).** Under Pr^{(k)}_n, (ζ/n, D/n) converges in law to the law that has density 2^kk!·(Σ_{i=0}^kℓ_i)^{−k} with respect to the law of (Λ, T) in Proposition 3.

*Proof.* As in §9.6, by change of law (iii), Theorem F, Theorem G and (14), the density of Pr^{(k)}_n with respect to the k-tilted law is 2^kk!X_n^{−k}(1 + o(1)), uniformly on {X_n ≥ ε} for every ε > 0, where X_n = (k + Σζ_i)/n. Let ψ be bounded and continuous on [0, ∞)^{k+1} × [0, 1]^{k−1}. By Proposition 3, and since ΣΛ_i has no atoms,

Pr^{(k)}_n-mean of ψ(ζ/n, D/n)1{X_n ≥ ε} → 𝐄[ψ(Λ, T)·2^kk!(ΣΛ_i)^{−k}; ΣΛ_i ≥ ε].

The Pr^{(k)}_n-mass of {X_n < ε} tends to 1 − e^{−ε/2} by Theorem G and (iv); so it is bounded by the survivor law and not by the tilted one. ΣΛ_i has density x^ke^{−x/2}/(k!2^{k+1}), so 𝐄[2^kk!(ΣΛ_i)^{−k}] = ∫₀^∞½e^{−x/2}dx = 1, and the part ΣΛ_i < ε has mass 1 − e^{−ε/2} as well. So the limsup of the difference of the two means of ψ is at most 2 sup|ψ|(1 − e^{−ε/2}). Let ε → 0 after n → ∞. ∎

**Lemma 13 (identification; limit law).** Let (X, Ξ) have the law 𝐂, and given it let U₁, …, U_k be independent and uniform on (0, X), with order statistics U_{(1)} < … < U_{(k)}. Put Λ₀ = U_{(1)}, Λ_i = U_{(i+1)} − U_{(i)} for 1 ≤ i < k, Λ_k = X − U_{(k)}. Let H_i be the largest height of a point of Ξ with abscissa in (U_{(i)}, U_{(i+1)}), and T_i = 1 − H_i. Then (Λ, T) has the limit law of Proposition 4.

*Proof.* X has density ½e^{−x/2}, and given X the ordered marks have density k!/X^k. The linear map from (x, u₁, …, u_k) to ℓ = (u₁, u₂ − u₁, …, x − u_k) has determinant ±1, and x = Σℓ_i. So Λ has density ½e^{−Σℓ_i/2}·k!(Σℓ_i)^{−k}. This is 2^kk!(Σℓ_i)^{−k} times the density Π_{i=0}^k½e^{−ℓ_i/2} of k + 1 independent exponentials of mean 2. Given X and the marks, the H_i are determined by the points of Ξ° of height < 1 over disjoint intervals of lengths Λ_i, so they are independent, and Pr(H_i ≤ y | Λ) = exp(−Λ_i∫_y^1dy′/(2y′²)) = exp(−Λ_i(1/y − 1)/2). Over each interval there are infinitely many points, but finitely many above any positive height, so the maximum exists. This is the second description in Proposition 3, with the weight of Proposition 4. ∎

### 10.3 Proof of Theorem P

*Criterion.* Add an isolated point p to 𝒮. Then (x, Ξ) ↦ Ξ + xδ_p is a homeomorphism from [0, ∞) × 𝓜(𝒮) onto 𝓜(𝒮 ⊔ {p}), and a test function on 𝒮 ⊔ {p} is a pair (ψ, λ) with ψ ∈ C_c⁺(𝒮) and λ ≥ 0. So convergence in law is equivalent to (16) for all λ and ψ: random measures converge in law for the vague topology iff their Laplace functionals converge for all test functions [Ka, Theorem 4.11] (standard; we did not open the book and use the statement as quoted in arXiv:2302.03010, §8).

Fix λ ≥ 0 and ψ ∈ C_c⁺(𝒮) with support in [0, A] × [y₀, 1], 0 < y₀ < 1. Let ω be the modulus of continuity of ψ. Put Ψ_n = exp(−λX_n − ∫ψ dΞ_n).

*Marks.* Fix k ≥ 2. Under Pr*_{n,k}, on {F_n ≥ k}, let r₁ < … < r_k be the ranks of the marks in the list z₁, …, z_{F_n}. So r_i = i + Σ_{l<i}ζ_l, and D_i = min{e_a : r_i ≤ a < r_{i+1}}. Put

Ξ_{n,k} = Σ_{i=1}^{k−1}δ_{(r_i/n, 1−D_i/n)}, Ψ_{n,k} = exp(−λX_n − ∫ψ dΞ_{n,k}).

For k uniform marks on 𝐂 let Ξ_k = Σ_{i=1}^{k−1}δ_{(U_{(i)}, H_i)}. With ψ = 0 at height 0, ψ is continuous on [0, ∞) × [0, 1]. So Ψ_{n,k} is, up to a uniform o(1), a bounded continuous function of (ζ/n, D/n), and exp(−λX − ∫ψ dΞ_k) is the same function of (Λ, T). By Proposition 4, Lemma 13 and (iv), for fixed k,

E*_{n,k}[Ψ_{n,k}; F_n ≥ k] → 𝐄 exp(−λX − ∫ψ dΞ_k), n → ∞.  (20)

*Matching splits and marks.* Let j_n = ⌊(1 − y₀)n⌋ + 1. Then j_n ≤ n, and a split has height ≥ y₀ iff e_a < j_n. Call a fixed vertex of depth j_n with a fixed leaf below it a *family*; its *size* is the number of these leaves. Two neighbours z_a, z_{a+1} lie in different families iff e_a < j_n, that is iff their split has height ≥ y₀. So these splits are exactly the boundaries between consecutive families, and 𝒩_n(y₀) = 𝒜_n − 1 on survival, with 𝒜_n as in Lemma 12 for y = y₀. Let 𝒢_{n,k} be the event that F_n ≥ k and every family contains a mark. On 𝒢_{n,k}:
- the first and the last family contain marks, so every boundary lies between r₁ and r_k;
- two consecutive marks lie in the same or in adjacent families, so at most one boundary lies between them;
- if there is one, D_i is its depth, because all other splits between the two marks have height < y₀; if there is none, 1 − D_i/n < y₀ and ψ vanishes there.

So on 𝒢_{n,k} the points of Ξ_n and of Ξ_{n,k} of height ≥ y₀ correspond one to one, with equal heights and with abscissae that differ by at most γ_n = max_{1≤i<k}(ζ_i + 1)/n. Hence |∫ψ dΞ_n − ∫ψ dΞ_{n,k}| ≤ 𝒩_n(y₀)ω(γ_n) on 𝒢_{n,k}. Since |e^{−a} − e^{−b}| ≤ min(1, |a − b|) for a, b ≥ 0, for all M, κ > 0

E*_{n,k}|Ψ_n − Ψ_{n,k}1{F_n ≥ k}| ≤ Pr*_{n,k}(not 𝒢_{n,k}) + Pr*_n(𝒩_n(y₀) > M) + Pr*_{n,k}(F_n ≥ k, γ_n ≥ κ) + Mω(κ).  (21)

*The three probabilities in (21), for fixed k and n → ∞.*
- *Missing families.* If 𝒢_{n,k} fails, then F_n < k, or some family has size ≤ ηn, or some family of size > ηn has no mark. For given g with F_n ≥ k, a family of size s has no mark with probability C(F_n − s, k)/C(F_n, k) ≤ (1 − s/F_n)^k ≤ e^{−ks/F_n}, and there are at most F_n/(ηn) = X_n/η families of size > ηn. So for every η > 0

  Pr*_{n,k}(not 𝒢_{n,k}) ≤ Pr*_n(F_n < k) + E*_n𝒜_n^η + E*_n min(1, (X_n/η)e^{−kη/X_n}).

  The function x ↦ min(1, (x/η)e^{−kη/x}) is bounded and continuous on [0, ∞), with value 0 at 0. By Theorem G and Lemma 12 the limsup is at most η/(2y₀²) + 𝐄 min(1, (X/η)e^{−kη/X}).
- *Many splits.* Pr*_n(𝒩_n(y₀) > M) ≤ E*_n𝒜_n/M → 1/(y₀M), by Lemma 12.
- *Long gaps.* By Proposition 4, Lemma 13 and (iv), γ_n converges in law to max_{1≤i<k}Λ_i. So the limsup is at most 𝐂(max_{1≤i<k}Λ_i ≥ κ).

*The limit side.* Take the marks U₁, U₂, … as one infinite sequence, independent and uniform on (0, X) given (X, Ξ); for each k use the first k. Almost surely only finitely many points of Ξ have height ≥ y₀, and they cut (0, X) into finitely many intervals of positive length. So almost surely, for all large k, every one of these intervals contains one of the first k marks. The argument for 𝒢_{n,k} then gives |∫ψ dΞ − ∫ψ dΞ_k| ≤ Ξ((0, X) × [y₀, 1))·ω(max_{1≤i<k}Λ_i). Also max_{1≤i<k}Λ_i → 0 almost surely, since the marks become dense. By bounded convergence, as k → ∞,

𝐄 exp(−λX − ∫ψ dΞ_k) → 𝐄 exp(−λX − ∫ψ dΞ),  (22)

and 𝐂(max_{1≤i<k}Λ_i ≥ κ) → 0 and 𝐄 min(1, (X/η)e^{−kη/X}) → 0 for fixed κ, η > 0.

*Conclusion.* Let ε > 0. Choose M with 1/(y₀M) < ε, then κ with Mω(κ) < ε, then η with η/(2y₀²) < ε. None of these choices depends on k. Now choose k so large that the two terms with k in the bounds for (21), and the error in (22), are each < ε. With this k let n → ∞. By (20), (21) and (22), and since the law of Ψ_n is the same under Pr*_{n,k} and Pr*_n, limsup_n|E*_nΨ_n − 𝐄 exp(−λX − ∫ψ dΞ)| ≤ 6ε. This is (16). ∎

### 10.4 Proof of the corollary

A split has height ≥ y iff e_i ≤ (1 − y)n, that is iff e_i < j := ⌊(1−y)n⌋ + 1, and as in §10.3 the number of such splits is one less than the number of families at depth j. All points of Ξ_n have abscissa < X_n, and X_n is tight. For fixed A, almost surely Ξ has no point on the lines of height y and of abscissa A. So the numbers Ξ_n([0, A] × [y, 1]) converge in law, jointly with X_n and for finitely many y, to Ξ([0, A] × [y, 1)). As Pr*_n(X_n > A) is small for large A, uniformly in n, we may let A → ∞. Given X, the limit is Poisson of mean X∫_y^1dy′/(2y′²) = X(1/y − 1)/2. Mixed over X, with u = X/2 exponential of mean 1 and c = 1/y − 1, it takes the value m with probability ∫₀^∞e^{−u}e^{−cu}(cu)^m/m! du = c^m/(1 + c)^{m+1} = y(1 − y)^m.

For (17), E*_n𝒩_n(y) + 1 = Pr(F_l > 0)/Pr(F_n > 0) exactly, with l = n − j = yn + O(1), by the last line of the proof of Lemma 12. By Theorem F this is (2n + 2 log n + O(1))/(2yn + 2 log n + O_y(1)) = (1/y)(1 + (1 − 1/y)(log n)/n + O_y(1/n)). (Formula (17) is due to the reader who checked this section.) ∎

## 11. The free energy of old permutations (added in version 3)

Theorem B is about the identity: it takes the uniform law on the elements that act trivially down to depth j = 2m + 2. We now fix the action of a Haar element down to depth j, the *old permutation*, and ask for the same generating function at the next level. §7 did this on the fixed quartets. Here we take all quartets and let m → ∞.

**Laws.** Three laws occur.
- *Haar measure on P*, the law of the old permutation; Pr and E without comment. "For almost every g" refers to it.
- The *coset law*: g_j is fixed and the next level is uniform on its fibre. It is the uniform law conditioned on g_j, as in §7. We write E[· | g_j].
- The *type-conditioned law*: Haar measure on P conditioned on the value of typ, defined below.

Independent fair signs on the vertices of D_m also occur, as a way to compute the coset law. The passage from the coset law of one level to Haar means of sections at many levels is a change of law; it is made by Lemma 15 for almost every g, and by averaging over a Haar element g wherever E 𝔭_m or E Var(Y_m | g_j) is written.

**The environment.** For g ∈ P and a prefix e ∈ {0,1}^{2m}, which is an edge of D_m, let n_e be the number of vertices v of depth j with prefix e and g_v = 1. Put ε_e = 1 − n_e/2 (not the ε of §§4–6), and

Y_m(g) = ¼Σ_en_e, Z_m(ε; τ) = E Π_{e=xy}exp(−(τ/2)ε_es_xs_y),

with independent fair signs s_x on the vertices of D_m. For g ∈ S_j this Y_m is the one of §3, all ε_e are ±1, and for ε = (1, …, 1) we have Z_m(ε; τ) = Z_m(τ). The free energy per quartet is

𝔭_m(g, τ) = 4^{−m} log E[e^{τY_m} | g_j].

**Theorem Q (every g; coset law).**
- (a) Let g ∈ P and let v be a vertex of any depth. Put c = χ(g|_v) and δ = d(s^{α(g|_v)}g|_v). The swap bits of g at v00, v01, v10, v11 are x, x, x′, x′ with x ≡ (3c − δ)/2 and x′ ≡ (3c + δ)/2 mod 2. So every n_e is 0, 2 or 4, that is ε_e ∈ {1, 0, −1}, and ε_e = 0 iff χ(g|_e) is odd.
- (b) For every g and real τ, E[e^{τY_m} | g_j] = e^{4^mτ/2}Z_m(ε(g); τ).
- (c) E[Y_m | g_j] = 4^m/2 and Var(Y_m | g_j) = ¼·#{e : ε_e ≠ 0}.

So given an old permutation the flips at the next level form an Ising model on D_m with couplings 0 and ±τ/2, and never of half strength. For a fixed quartet, (a) is the statement in §7 that its swap bit is constant.

**Theorem R (limit; g Haar on P).** There is a deterministic function 𝔭 on ℝ such that for almost every g, 𝔭_m(g, ·) → 𝔭 locally uniformly on ℝ. 𝔭 is convex, 𝔭(τ) − τ/2 is even, and 0 ≤ 𝔭(τ) − τ/2 ≤ f(τ) with f from Theorem B. Also 𝔭(τ) = lim_m E 𝔭_m(g, τ), and 𝔭 is given by the series (24).

**Theorem S (no law).** 𝔭 is real analytic on (−a, a), with a = 1.2187… from Theorem B, and 𝔭″(0) = 1/8.

For the identity the limit is τ/2 + f(τ), with second derivative 1/4 at 0. So the two free energies differ already inside (−a, a).

**Open.** We do not know whether 𝔭 is analytic at ±a, or on |τ| > a. Theorem S says nothing there, and the spin model of §3 has a singularity at ±a. Proposition 5 shows why the question is not settled by the zero couplings.

**Proposition 5 (pure blocks; g Haar on P).** Let 0 ≤ k ≤ m. The *block* at a vertex y of depth 2(m − k) is the copy of D_k in D_m whose edges have prefix y. Call it *pure* if there are a sign κ = ±1 and a σ: vertices → 𝔽₂ with ε_e = κ(−1)^{δσ(e)} on all its edges.
- (a) The block at y is pure iff the swap pattern of g|_y at depth 2k + 2 lies in V_{2k+2}. So Pr(pure) ≥ 2/|G_{2k+2}| > 0.
- (b) For almost every g and every k, the proportion of pure blocks among the 4^{m−k} blocks at depth 2(m − k) tends to Pr(pure) as m → ∞.

On a pure block the substitution s_x → (−1)^{σ(x)}s_x gives the partition function Z_k(τ) of Theorem B. So for a typical g, undiluted copies of the model of §3 of every size have positive density. Such rare large regions are a known reason to suspect singularities in diluted models (Griffiths singularities, in the physics literature, which we did not open). We draw no conclusion from this.

### 11.1 Proof of Theorem Q

(a) Let w = g|_v and w′ = s^{α(w)}w ∈ S₁. As s changes only the first letter, w and w′ have the same sections u, u′ at 0 and 1. By (1) for w′, with χ(w′) = χ(w) = c and d(w′) = δ, χ(u) = (3c − δ)/2 and χ(u′) = (3c + δ)/2. Apply (1) to s^{α(u)}u ∈ S₁, whose sections are those of u: both have α ≡ χ(u) mod 2. These are the swap bits of g at v00 and v01. The same holds for u′. Finally x + x′ ≡ 3c mod 2. So n_e = 2 iff c is odd; otherwise x = x′ and n_e ∈ {0, 4}.

(b) The elements with the same image g_j are the gk with k ∈ S_j. As in §7, (gk)(vc) = g(v)(c + k_v + g_v) for |v| = j. By Theorem A, under the coset law (k_v) is constant on quartets, with value x_e = δσ(e) for fair independent bits σ. So quartet e has n_e swaps if x_e = 0 and 4 − n_e if x_e = 1, and

Y_m = Σ_e(n_e/4 + ε_ex_e).

Put s_x = (−1)^{σ(x)}, so that x_e = (1 − s_xs_y)/2 for e = xy. As n_e/4 + ε_e/2 = ½ for every e, τY_m = 4^mτ/2 − (τ/2)Σ_eε_es_xs_y.

(c) D_m is a simple graph. So for two different edges some endpoint lies on only one of them, and x_e, x_{e′} are independent fair bits. Hence Var(Y_m | g_j) = Σε_e²/4, and the mean is Σ_e(n_e/4 + ε_e/2) = 4^m/2. ∎

### 11.2 Types

For h ∈ P put typ(h) = (χ(h), α(h), d(s^{α(h)}h)). Its values lie in 𝒯 = {(c, i, δ) ∈ ℤ₂ × 𝔽₂ × ℤ₂ : c ≡ δ mod 2}, by d ≡ χ mod 2 on S₁. Let 𝒦 = ker χ ∩ ker π. As π(h) = σ^iρ^δ, typ(h) determines (χ, π)(h) and conversely. So the type-conditioned laws are the Haar measures on the cosets of 𝒦. The next lemma extends the conditioning on (χ, d) in Lemma 8 from 𝓔 to all of P.

**Lemma 14.** Haar measure on P is mapped by typ to Haar measure on 𝒯.
- (a) Let h have the type-conditioned law of type (c, i, δ), and let u, v be its sections at 0, 1. Then χ(u) = (3c − δ)/2, χ(v) = (3c + δ)/2 and α(u) = α(v) = c mod 2. Moreover d(s^{α(u)}u) = r with r Haar on χ(u) + 2ℤ₂, and d(s^{α(v)}v) is −r if c is even and 3 − r if c is odd. Given r, u and v are independent and type-conditioned.
- (b) Let h be Haar on P or type-conditioned. Given the types of all sections at depths ≤ D, the sections at depth D are independent and type-conditioned.
- (c) If h is type-conditioned and |x| ≥ 3, then h|_x is Haar on P.
- (d) Let g be Haar on P, and let x, x′ be vertices of depth D whose longest common prefix has length ≤ D − 4. Then g|_x and g|_{x′} are independent, and each is Haar on P.

*Proof.* The image of (χ, π) is the closed subgroup of ℤ₂ × Δ generated by (0, σ) and (1, ρ). It lies in {(c, σ^iρ^δ) : c ≡ δ mod 2}, which is a closed subgroup. It contains (1, ρ)(0, σ)(1, ρ)(0, σ) = (2, 1), hence (t + 2t′, ρ^t) for all integers t, t′, hence the whole of that subgroup. A continuous surjective homomorphism of compact groups maps Haar measure to Haar measure, and in the coordinates (c, i, δ) the Haar measure of this subgroup is that of 𝒯.

*Sections of 𝒦.* 𝒦 ≤ S₁. Let Γ₀ be the set of (u, v) ∈ Γ with χ(u) = χ(v) = 0 and α(u) = 0. If w ∈ 𝒦 has sections (u, v), then by (1) χ(u) + χ(v) = 0, χ(v) − χ(u) = 0 and α(u) = 0, so (u, v) ∈ Γ₀. Conversely, if (u, v) ∈ Γ₀ belongs to w ∈ S₁, then χ(w) = 0 and d(w) = 0 by (1), so w ∈ 𝒦. On Γ₀ the map (u, v) ↦ d(u) is a continuous homomorphism, with values in 2ℤ₂ because d(u) ≡ χ(u) mod 2.
- Its kernel is 𝒦 × 𝒦: if d(u) = 0, then u ∈ 𝒦, and π(v) = θ(1) = 1 by Lemma 1, so v ∈ 𝒦; and 𝒦 × 𝒦 ⊆ Γ₀ by Lemma 1.
- It is onto 2ℤ₂: for even r there are u, v with (χ, π)(u) = (0, ρ^r) and (χ, π)(v) = (0, ρ^{−r}), and π(v) = θ(π(u)).

(a) Let h be Haar on h₀𝒦 with h₀ of type (c, i, δ). Then s^ih is Haar on the coset s^ih₀𝒦 ⊆ S₁ and has the same sections as h. So (u, v) is Haar on a coset (u₀, v₀)Γ₀. The values of χ and α follow from (1) for s^ih. By the structure of Γ₀, the class r₀ ∈ 2ℤ₂ of (u₀, v₀)^{−1}(u, v) is Haar on 2ℤ₂, and given r₀ the pair is Haar on a coset of 𝒦 × 𝒦; so then u and v are independent, each Haar on a coset of 𝒦. Since d is additive on S₁, r = d(s^{α(u)}u) = d(s^{α(u)}u₀) + r₀. This is Haar on χ(u) + 2ℤ₂, by d ≡ χ mod 2. Finally π(u) = σ^{α(u)}ρ^r and π(v) = θ(π(u)), which is ρ^{−r} if α(u) = 0 and σρ³ρ^{−r} = σρ^{3−r} if α(u) = 1.

(b) Use (a) at each vertex of depth D, given all types at depths ≤ D, and induction on D. The types of the two sections at the children of a vertex are functions of its type and of r.

(c) First let |x| = 3, and let (c_t, i_t, δ_t) be the types along the path to x, t = 0, …, 3. By (a), given the types up to depth t − 1, δ_t is Haar on c_t + 2ℤ₂ for t ≥ 1 (for the section at 1 use c_t ≡ −r or 3 − r mod 2, as d ≡ χ mod 2). Write δ_t = c_t + 2f_t. So given c_t, f_t is Haar on ℤ₂. Also c_{t+1} = (3c_t ∓ δ_t)/2 is c_t − f_t or 2c_t + f_t, and i_{t+1} = c_t mod 2. Here c₁ is constant. So c₂ is Haar on ℤ₂. Given c₂, c₃ is Haar on ℤ₂, and i₃ = c₂ mod 2 is a fair bit. So (c₃, i₃) is Haar on ℤ₂ × 𝔽₂, and given it δ₃ is Haar on c₃ + 2ℤ₂. So typ(h|_x) is Haar on 𝒯. By (b), given its type h|_x is type-conditioned. So h|_x is Haar on P. For |x| > 3 use (I): the sections of a Haar element g are those of s^{α(g)}g, which is Haar on S₁, so they are Haar on P.

(d) Let y be the longest common prefix, and let y₁, y₁′ be the vertices of depth |y| + 1 above x and x′. Given all types at depths ≤ |y| + 1, g|_{y₁} and g|_{y₁′} are independent and type-conditioned, by (b). As x and x′ lie at least 3 levels below them, (c) shows that given these types g|_x and g|_{x′} are independent and Haar on P. This law does not depend on the types. ∎

**Lemma 15 (law of large numbers; g Haar on P).** Let ψ be a real function on some G_l. For almost every g, A_D(ψ) = 2^{−D}Σ_{|x|=D}ψ(g|_x) → E ψ as D → ∞. Also E A_D(ψ) = E ψ for every D.

*Proof.* Each g|_x is Haar on P, by (I) applied along the path to x. By Lemma 14(d) the covariance of ψ(g|_x) and ψ(g|_{x′}) vanishes unless x and x′ have the same prefix of length D − 3 (D ≥ 4). For given x there are 8 such x′. So Var A_D(ψ) ≤ 8 sup|ψ|²·2^{−D}, which is summable. Use Chebyshev's inequality and the Borel–Cantelli lemma. ∎

### 11.3 Proof of Theorem R

**Decimation.** For real K₁, K₂ and a fair sign s₀,

E exp(K₁s_xs₀ + K₂s₀s_y) = cosh(K₁ + K₂s_xs_y) = C·exp(K′s_xs_y), C² = cosh(K₁ + K₂)cosh(K₁ − K₂), tanh K′ = tanh K₁ tanh K₂.  (23)

Couplings of parallel edges add, so their hyperbolic tangents ρ₁, ρ₂ combine to (ρ₁ + ρ₂)/(1 + ρ₁ρ₂). These are the two rules of Theorem I, now for all nodes. For h ∈ P define the couplings K_k(h) and ρ_k(h) = tanh K_k(h), k ≥ 0 (numbers that depend on τ; no relation to the sequence K), by K₀(h) = −(τ/2)ε(h), where ε(h) = 1 − ½#{v : |v| = 2, h_v = 1}, and for k ≥ 1

ρ_k(h) = (b₀ + b₁)/(1 + b₀b₁), b_i = ρ_{k−1}(h|_{i0})ρ_{k−1}(h|_{i1}).

By (23) and induction, exp(K_k(g|_y)s_ps_q) is, up to a factor, the mean over the inner spins of the block at y, with ends p, q. Summing out the middle vertex z_i of this block, k ≥ 1, joins the two copies of D_{k−1} at yi0 and yi1, and by (23) contributes the factor C with log C = 𝓁_k(g|_{yi}), where for h ∈ P

𝓁_k(h) = ½ log cosh(K_{k−1}(h|₀) + K_{k−1}(h|₁)) + ½ log cosh(K_{k−1}(h|₀) − K_{k−1}(h|₁)).

The vertices yi with |y| = 2(m − k) are all vertices of depth 2(m − k) + 1. In the end one coupling K_m(g) between p and q is left, and E exp(K_m(g)s_ps_q) = cosh K_m(g). So

log Z_m(ε(g); τ) = Σ_{k=1}^mΣ_{|x|=2(m−k)+1}𝓁_k(g|_x) + log cosh K_m(g).

With Theorem Q(b) and the notation of Lemma 15,

𝔭_m(g, τ) = τ/2 + Σ_{k=1}^m2·4^{−k}A_{2(m−k)+1}(𝓁_k) + 4^{−m} log cosh K_m(g).

K_{k−1}(h|_i) depends on the swap bits of h at depth 2k + 1. So 𝓁_k is a function on the finite group G_{2k+2}.

**Bounds.** By (23) |K′| ≤ min(|K₁|, |K₂|), and parallel couplings add. So |K_k(h)| ≤ 2^k|τ|/2 by induction, and 0 ≤ 𝓁_k(h) ≤ |K_{k−1}(h|₀)| + |K_{k−1}(h|₁)| ≤ 2^{k−1}|τ|. The k-th term of the sum lies in [0, 2^{−k}|τ|], and the last term in [0, 2^{−m−1}|τ|].

**Convergence.** Define

𝔭(τ) = τ/2 + Σ_{k≥1}2·4^{−k}E 𝓁_k(·, τ),  (24)

with the mean under Haar measure. Fix τ. By Lemma 15, for almost every g and all k, A_{2(m−k)+1}(𝓁_k) → E 𝓁_k as m → ∞. The k-th terms are dominated by 2^{−k}|τ|, uniformly in m. So 𝔭_m(g, τ) → 𝔭(τ) for almost every g, and E 𝔭_m(g, τ) → 𝔭(τ), since E A_D(𝓁_k) = E 𝓁_k. Each 𝔭_m(g, ·) is convex, being a logarithm of a moment generating function up to a factor. So E 𝔭_m and its limit 𝔭 are convex, and 𝔭 is continuous. For almost every g convergence holds at all rational τ. Convex functions that converge on a dense set to a finite limit converge locally uniformly on ℝ [Ro, Theorem 10.8], and the limit is continuous, so it is 𝔭.

**Symmetry and comparison.** D_m is bipartite: D₀ is an edge, and D_m arises from D_{m−1} when every edge is replaced by two paths of length 2, so for m ≥ 1 the new vertices form one side. Changing the signs on one side gives Z_m(ε; −τ) = Z_m(ε; τ). So 𝔭(τ) − τ/2 is even. By (24) it is ≥ 0. Expanding e^{Ks} = cosh K(1 + s tanh K) for s = ±1,

Z_m(ε; τ) = Π_e cosh(ε_eτ/2)·Σ_HΠ_{e∈H}tanh(−ε_eτ/2),

where H runs over the sets of edges that have even degree at every vertex. This is at most the same expression with every −ε_eτ/2 replaced by |τ|/2, which is Z_m(−|τ|) = Z_m(τ). By Theorem B, 4^{−m} log Z_m(τ) → f(τ). ∎

### 11.4 Proof of Theorem S

Since cosh(K₁ ± K₂) = cosh K₁ cosh K₂(1 ± ρ₁ρ₂) and cosh²K = 1/(1 − tanh²K), with ρ₀ = ρ_{k−1}(h|₀) and ρ₁ = ρ_{k−1}(h|₁)

𝓁_k(h) = −½ log(1 − ρ₀²) − ½ log(1 − ρ₁²) + ½ log(1 − ρ₀²ρ₁²).  (25)

The ρ_k(h) are rational functions of tanh(τ/2), since ρ₀(h) = −ε(h)tanh(τ/2) at level 0. So they and (25) extend to complex τ near a real point as long as no denominator and no argument of a logarithm vanishes.

*Real bound.* Let t ∈ (−a, a) be real, and let t₀ = t, t_{k+1} = 2 log cosh t_k as in §3. Put η_k = tanh(|t_k|/2). From tanh(log cosh x) = sinh²x/(cosh²x + 1) one gets η_{k+1} = 2η_k²/(1 + η_k⁴), the recursion for ρ_k with all couplings equal. (b₀ + b₁)/(1 + b₀b₁) is increasing in each variable on (−1, 1)². So by induction |ρ_k(h)| ≤ η_k at τ = t, for every h ∈ P. By the end of the proof of Theorem B, t_k → 0. So η_k → 0.

*Complex bound.* If |ρ_{k−1}| ≤ 0.4 at all sections, for complex τ, then |b_i| ≤ 0.16 and |ρ_k(h)| ≤ 0.32/(1 − 0.0256) < 0.33. So the bound 0.4 passes to all higher levels.

*Analyticity.* Choose k₀ ≥ 1 with η_{k₀} < 0.2. For k ≤ k₀ there are only finitely many functions ρ_k(h) and 𝓁_k(h). At τ = t the denominators 1 + b₀b₁ and the arguments of the logarithms in (25) are positive. So there is a disc U around t on which all these functions are holomorphic and |ρ_{k₀}(h)| ≤ 0.4 for all h. By the complex bound |ρ_k(h)| ≤ 0.4 on U for all k ≥ k₀ and h. As |log(1 − w)| ≤ −log(1 − |w|) for |w| < 1, (25) gives |𝓁_k(h)| ≤ −log(1 − 0.16) − ½ log(1 − 0.0256) < 0.2 on U for k > k₀. Each E 𝓁_k is a finite average of holomorphic functions. So the series (24) converges uniformly on U to a holomorphic function, which equals 𝔭 on U ∩ ℝ.

*Second derivative.* Take t = 0. By the formula for 𝔭_m in §11.3,

E 𝔭_m = τ/2 + Σ_{k=1}^m2·4^{−k}E 𝓁_k − ½4^{−m}E log(1 − ρ_m(g)²),

and on U the last term tends to 0 uniformly. So E 𝔭_m → 𝔭 uniformly on U, and the second derivatives at 0 converge. By Theorem Q(c), (E 𝔭_m)″(0) = 4^{−m}E Var(Y_m | g_j) = ¼Pr(χ(g|_e) even) = 1/8 for every m, since g|_e is Haar on P. ∎

For the identity, τ₁ = τ² + O(τ⁴) and τ_k = O(τ⁴) for k ≥ 2, so f(τ) = τ²/8 + O(τ⁴) and f″(0) = 1/4.

*Where the proof stops.* At t = a we have t_k = a and η_k = tanh(a/2) = 0.5436… for all k, so k₀ does not exist. The complex bound works with a number ρ in place of 0.4 iff 2ρ²/(1 − ρ⁴) ≤ ρ, which needs ρ ≤ 0.4746….

### 11.5 Proof of Proposition 5

(a) Let h = g|_y. The function 1 on the edges of D_k is a cut, as D_k is bipartite. If the block is pure, all n_e are 0 or 4, so the pattern of h at depth 2k + 2 is constant on quartets, with value (1 − ε_e)/2, which is δσ(e) or δσ(e) + 1. Both are cuts, so the pattern lies in V_{2k+2} by Theorem A. Conversely, by the same theorem, a pattern in V_{2k+2} is constant on quartets with value a cut δσ, and ε_e = (−1)^{δσ(e)}. If h ∈ S_{2k+2} or sh ∈ S_{2k+2}, the pattern lies in V_{2k+2}, since s has no swap below the root. These are two different cosets of S_{2k+2}, and h is Haar on P.

(b) Whether the block at y is pure depends only on the image of g|_y in G_{2k+3}. So this is Lemma 15 with D = 2(m − k). ∎

For k = 0, 1, 2 complete lists of G_{2k+2} give Pr(pure) = 1/2, 1/16, 1/8192, equal to 2/|G_{2k+2}|. The probability that K_k(g) = 0 identically in τ is 1/2, 9/16, 5413/8192 (exact; see §12). From k = 2 on the signs can also cancel: two nonzero parallel couplings of opposite sign occur.

## 12. Checks and controls

`check.sh` (Python 3 with NumPy, about fifteen seconds) does the following. It builds the group on 9 levels from the letter maps alone and compares V_{2m+2} with the cuts of D_m for m ≤ 3, and (3) with a full list of the kernels for m ≤ 2. It enumerates G_n for n ≤ 6 and confirms Theorem C and the law of F_n. With a recursion on (χ, d), in floating point, it computes E[C_{n,k}e^{−εF_n}] up to n = 18 and Pr(F_n > 0) up to n = 14, and tests Lemmas 4 and 5 and Theorems D and F. It tests (6) for all elements of G₂, …, G₅ with a fixed leaf, from a full list of G_{j+1}.

For version 2 two scripts are added. For §8, `path.py` confirms Proposition 2(a) for every g_j with 2 ≤ j < j + k ≤ 6 and Proposition 2(b), (c) for n ≤ 6, exactly, and compares the transform in Theorem J(a) at the times 1/3, 2/3, 1 with its limit for n ≤ 18, in floating point; the error times n/log n stays below 0.72 in six cases. For §9, `marks.py` confirms Theorem L for k ≤ 5 and n ≤ 6 from full lists of G_n, and for k ≤ 4 and n = 7 from G₆ and Lemma 1; it also confirms the corollary, the remark in §9.2, and Lemma 10 by classes mod 4. From the exact means, n times the total variation distance in Theorem M for k = 4 lies between 6.1 and 11.4 at n = 320.

For version 3 two more scripts are added. For §10, `splits.py` works with full lists of G_n for n ≤ 6 in exact arithmetic. It confirms Lemma 11 for a random function R without symmetry, the exact formulas for E*_n𝒜_n and E*_n𝒜_n^η before their limits, the counting identity behind (19) (n = 4, 5, k = 2, 3, elements with at most 16 fixed leaves), and the matching of splits and marks in §10.3. It also counts the splits of the odometer used below. For §11, `dilute.py` confirms, for all elements of G₆ and all quartets at depths ≤ 6, that the swap bits have the form x, x, x′, x′ and that n_e = 2 iff χ(g|_e) is odd (Theorem Q(a)); Theorem Q(b), (c) by sums over all configurations of signs, for all cosets with m ≤ 1 and 12 random ones with m = 2 (floating point); and the values after Proposition 5 (exact). It also confirms that the rule in Lemma 14(a), started from a Haar type, gives exactly the uniform law on G_n for n = 2, 4, 6, and tests Lemma 14(d) at depth 4 in G₆.

Outside `check.sh`, a simulation of the survivor law with 3000 survivors at n = 600 was compared with 𝐂. The mean of F_n/n was 1.995 ± 0.035 (limit 2), the mean number of splits of height ≥ 0.9 was 0.099 ± 0.006 (limit 1/9), and the probability of no split of height ≥ ½ was 0.501 ± 0.009 (limit ½). The errors are one standard error. This is numerical evidence only. By (17) the relative error in the mean number of splits of height ≥ y is about (log n)/(yn). At n = 600 and y = 0.9 this is about one percent: the exact quotient before (17), with the numerical constant c ≈ 0.39 of §6, gives 0.112. So the value 0.099 is about two standard errors low, and (17) does not explain it.

For small n the split law of Theorem H is still far from its limit: at n = 6, Pr(D/n ≥ ½) = 0.595 against 0.773. The same is true for four marks: under the 4-tilted law the first split is two against two with probability 1627/3947 = 0.412 at n = 7, against 1/3.

**Controls.** *All tree automorphisms.* There V_j is the full space, u and v are independent, F_n is a Galton–Watson process with 0 or 2 children, and the same proofs run with E replaced by the whole space: E C_{n,k} = 1 for every k, so E F(F − 1) = n; in Theorem D the front factor 4 becomes 1, and in Theorems D and E 2λ becomes λ/2. *The binary odometer.* Its level group is cyclic of order 2ⁿ and acts freely, so F_n ∈ {0, 2ⁿ}, and under the pair-tilted law D stays bounded in probability. There (III) fails: u determines v.

**Controls for §§8 and 9.** *All tree automorphisms.* The swap bits are independent and the units are single vertices, so the proof of Theorem J runs from level 0 with Con = ∅. F_{j+1} − F_j has conditional variance F_j, the limit has generator ½x∂²ₓ, and the survival probability is ~ 2/n. In §9 the sections are independent and Haar, so E N_{n,𝐞} = 2^{−(k−1)} for every admissible 𝐞 with all e_i ≤ n − 1, doubled or not, and the limit of D/n is the same. So the limit law of the depths does not see the dependence in G_n. For k = 4 the dependence is visible only at finite level (the factor 2 on doubled vectors, and smaller means when a depth is n − 2 or n − 1; for n = 5, 6, 7 these are at most 4) and in the constants (8 against 1/8, and Gamma scale 2 against ½). *The binary odometer.* An element with a fixed leaf is the identity, so on survival F_j = 2^j for all j ≤ n, and F_n/n → ∞. The formula (6) fails, since given g_j all swap bits on the fixed set are equal. The k-tilted law gives all its mass to the identity. Two uniform different leaves have a common prefix of length ≥ l with probability at most 2^{−l}, so D/n → 0 in probability. Lemma 9 fails, because R(u) + R(v) = 2R(u) keeps all information about u.

**Controls for §10.** *All tree automorphisms.* The fixed vertices form a Galton–Watson process with 0 or 2 children, of offspring variance 1. With E N_{n,𝐞} = 2^{−(k−1)}, survival probability ~ 2/n and an exponential size limit of mean ½ the same proof runs, and gives X exponential of mean ½ and intensity 2dx dy/y². The family count has the same geometric limit with mean 1/y; it does not see the variance. *The binary odometer (the conclusion fails).* A surviving element is the identity, so F_n = 2ⁿ and X_n = 2ⁿ/n → ∞. So (X_n, Ξ_n) is not tight in [0, ∞) × 𝓜(𝒮). There are 2^{⌊n(1−y₀)⌋+1} − 1 → ∞ splits of height ≥ y₀, but they escape through x = ∞: the i-th split has height (1 + ν(i))/n, with ν(i) the exponent of 2 in i, so for every A the box [0, A] × [y₀, 1] is empty for large n, and Ξ_n → 0 vaguely. The proof fails at its inputs: Theorem G (F_n/n → ∞), and Theorems L and M (fact (III) fails; D/n → 0 under the k-tilted law).

**Controls for §11.** *All tree automorphisms.* Given g_j, the swap bits of the next level are independent and fair, so half couplings occur, there is no diamond graph, and the free energy is 4 log((1 + e^{τ/4})/2) for every g, which is analytic on ℝ. *The binary odometer (the limit does not exist).* Let g add the 2-adic integer z, and let U_m = (z mod 2^j)/2^j with j = 2m + 2. Given g_j the next level has 2^jU_m or 2^j(1 − U_m) swaps, each with probability ½. So for τ > 0, 𝔭_m(g, τ) = τ max(U_m, 1 − U_m) + O(4^{−m}), and for almost every z this has no limit, since the U_m are dense in [0, 1]. Lemma 14(d) fails: all swap bits of a level are determined by the same z.

## 13. What is not proved

- A rate in Theorems H, N, O and P, or a rate on path space in Theorem J(b); uniformity of Theorem J(a) as the times approach 0, 1 or each other; the best constants.
- A closed formula for the means of all doubled depth vectors with k ≥ 5. The recursion of Lemma 8 computes each of them.
- The joint law of the path (F_j) and the split depths. Theorem N gives the depths of k marks, and Theorem P all macroscopic splits, jointly with the endpoint only. The corollary to Theorem P counts only vertices with a fixed leaf below them, not all fixed vertices of a level.
- Splits at height o(n). Theorem P discards them; for the last three levels see §9.3.
- Whether the free energy 𝔭 of §11 is analytic at ±a, or anywhere on |τ| > a. Both are open. We also did not prove that 𝔭 is smooth at ±a, or a rate in Theorem R.
- Theorem G is stated for λ in compact sets.
- Theorems B and Q are statements about one level at a time, given the levels above. We say nothing about the flips of several levels jointly.
- No sampling rule, bias bound or recurrence statement for K follows from anything here. K is one sequence, and products of letter maps read along K are not known to resemble uniform elements of G_n.

## 14. Credits

- **The coordinate.** The fibre product over dihedral groups is in [MC] and [GS]. The recursion of Lemma 2 and Pr(F_n > 0) ~ 1/(2n) come from the author's earlier unpublished work.
- **Theorem A.** We did not find the identification of level kernels with cut spaces of diamond graphs in the literature. For the spin model see the end of §3.
- **Fixed points of tree automorphisms.** For a random element of an iterated wreath product of a transitive group H, Abért and Virág [AV, Corollary 2.6] show that the fixed vertices form a Galton–Watson tree with offspring variance r − 1, r the permutation rank of H, and that n·Pr(a vertex of level n is fixed) → 2/(r − 1). The closure of G is not of this kind, but has the same asymptotics with 4 in place of r − 1. For fixed-point proportions of self-similar groups see [FR]. We did not find a conditional limit law, or a sharp asymptotic for the survival probability, for the fixed points of a self-similar group whose fixed-point process is not Galton–Watson. An upper bound of wreath-product type is known for one non-martingale example [HZ, Theorem 1.3].
- **Size.** For critical Galton–Watson processes with a third moment, the exponential limit holds with error O((log n)/n) in the Wasserstein distance [PR, Theorem 3.3].
- **The pair-tilted law.** For a critical Galton–Watson process Z with offspring variance σ², Ren, Song and Sun [RSS, Theorem 1.2] realise the Z_n(Z_n − 1)-transform by a tree with two marked lines that separate at a generation uniform on {0, …, n − 1}. The size then decomposes, for Laplace transforms, into two independent contributions [RSS, Proposition 2.1]; in the limit this is X + UY with X, Y size-biased exponential of mean σ² each and U uniform, all independent [RSS, Lemma 1.3]. Theorem E is this law with σ² = 4 and U = 1 − T. The joint law of size and split generation is not stated there, but follows from the same construction by conditioning on the split generation. Sampling k particles by k marked lines is due to Harris, Johnston and Roberts [HJR]; see below. New here, as far as we know: the law holds although the two subtrees below a fixed vertex are dependent; the exact law of D for finite n; the mixed moment; and the uniform rate at each split depth.
- **The survivor pair law.** The limit in Theorem H is the known law of the split time of two uniform particles in a critical Galton–Watson tree with finite offspring variance: Johnston [Jo, formula (2.6) and Theorem 3.6 with k = 2] (continuous time, conditioned on at least two particles at the final time). According to that paper, Zubkov (1976) proved convergence, Durrett (1978) and Athreya (2012) gave other forms of the law, and O'Connell (1995) and Harris, Johnston and Roberts gave the formula as written. We did not open the first four of these papers. What is added here is that the group G, with dependent subtrees, has the same limit.
- **The path of a survivor (version 2).** The limit in Theorem J is not new. For critical Galton–Watson processes conditioned on survival, Lamperti and Ney [LN] are reported to have proved convergence of the finite-dimensional laws to a diffusion, and Durrett [Du] treats conditioned functional limit theorems for Markov processes; we did not open these two papers. What is added is that the fixed vertices in G_n, which do not reproduce independently, have the same path limit. We did not find a path limit conditioned on survival for the fixed vertices of a group whose fixed-point process is not Galton–Watson.
- **k marked leaves (version 2).** The limit laws in Theorems M, N and O are the known ones for critical branching. Harris, Johnston and Roberts [HJR] sample k uniform particles of a critical continuous-time Galton–Watson tree with offspring variance σ². Under their k-fold size bias the k − 1 scaled split times tend to independent uniform variables. Their heuristic §2.4 gives the size as Γ₀ + ΣV_iΓ_i, with V_i uniform on [0, 1] and Γ_i Gamma of shape 2 and scale σ²/2, all independent; the total is Gamma of shape k + 1. Theorem N is this law with σ² = 4 and V_i = 1 − T_i. Conditioned on at least k particles, their Theorem 4 takes k independent variables of density (1 + x)^{−2}, removes the largest, M, and sets T_i = 1 − X_i/M for the others. The density of the T_i is k∫₀^∞m^{k−1}(1 + m)^{−2}Π_{i<k}(1 + m(1 − t_i))^{−2}dm, and with m = 2u this is Theorem O. In discrete time, and also for varying environments, the same law is due to Harris, Palau and Pardo [HPP, Theorem 1.1]. Popovic [Po] describes the genealogy of a whole population by coalescence depths in planar order, as we do for the marks. For critical processes the tree of all ancestors of a surviving population (the reduced tree) was studied by Fleischmann and Siegmund-Schultze [FS], who are reported to have proved a functional limit theorem for it; not opened. New here, as far as we know: these laws hold for G_n; the exact means of Theorem L, with their exceptional line for k = 4; and the total variation rate in Theorem M.

- **All splits (version 3).** The limit in Theorem P is classical. For a critical binary birth–death process of rate 1, conditioned on its size n at time t_n with t_n/n → t, Popovic [Po, Theorem 5] proves convergence of the rescaled point process of coalescence depths to a Poisson measure on [0, 1] × (0, t) of intensity dℓ ds/s², and remarks in the introduction that the same limit should hold for every critical process with finite offspring variance. Lambert and Popovic [LP, Theorem 4.3] prove an invariance principle for the Markov chain of point measures that gives the coalescence depths of Galton–Watson trees above a threshold, in a doubly infinite population; Theorem P is an analogue with another conditioning. With offspring variance σ² the intensity is (2/σ²)dx dy/y²: σ² = 2 per unit of time gives Popovic's 1/s², and σ² = 4 gives ours. For the full tree group the fixed vertices are a Galton–Watson process [AV], and Theorem P is the classical statement there. The laws of k marks in Propositions 3 and 4 are those of [HJR] and [HPP], and the family count is the reduced process [FS] (not opened). The proof uses a standard criterion [Ka]. We claim only the transfer: the classical limit holds for G_n, where the two subtrees below a fixed vertex are dependent. We did not find a coalescent point process limit for the fixed points of a self-similar group whose fixed-point process is not Galton–Watson.
- **Free energy (version 3).** The model without dilution, its recursion and its critical points are classical; see §3. Exact recursions on diamond graphs with random couplings are standard in physics; see for example [SG] (abstract read). Theorem Q extends the statement of §7 from fixed quartets to all quartets, and Lemma 14 extends the conditioning on (χ, d) of §9. Given Lemma 14, Theorems R and S follow by standard arguments: a law of large numbers, convexity, and a high-temperature bound. We did not find Theorem Q, Lemma 14 or Theorems R and S in the literature.

The literature searches were short.

## References

- [AV] M. Abért, B. Virág, *Dimension and randomness in groups acting on rooted trees*, arXiv:math/0212191.
- [BL] P. Bleher, M. Lyubich, *Julia sets and complex singularities in hierarchical Ising models*, Comm. Math. Phys. 141 (1991); arXiv:math/9201275.
- [DIL] B. Derrida, C. Itzykson, J. M. Luck, *Oscillatory critical amplitudes in hierarchical models*, Comm. Math. Phys. 94 (1984), 115–132; hal-03285925.
- [Du] R. Durrett, *Conditioned limit theorems for some null recurrent Markov processes*, Ann. Probab. 6 (1978), 798–828 (not opened).
- [FS] K. Fleischmann, R. Siegmund-Schultze, *The structure of reduced critical Galton–Watson processes*, Math. Nachr. 79 (1977), 233–241 (not opened).
- [FR] J. Fariña-Asategui, S. Radi, *On the fixed-point proportion of self-similar groups*, arXiv:2503.00185 (preprint; read in part).
- [GS] J. Paglino, *The Kolakoski run-length decoding group*, kolakoski-results, `results/structure/group-structure`, version 3.1.
- [HJR] S. Harris, S. Johnston, M. Roberts, *The coalescent structure of continuous-time Galton–Watson trees*, Ann. Appl. Probab. 30 (2020); arXiv:1703.00299 (§§1, 2 and 3.1 read).
- [HPP] S. Harris, S. Palau, J. C. Pardo, *The coalescent structure of Galton–Watson trees in varying environments*, arXiv:2207.10923 (preprint; introduction read).
- [HZ] J. He, Z. Zhu, *Non-martingale fixed-point processes for iterated monodromy groups*, arXiv:2403.12165 (preprint; read in part).
- [Jo] S. Johnston, *The genealogy of Galton–Watson trees*, arXiv:1709.08500.
- [Ka] O. Kallenberg, *Random Measures, Theory and Applications*, Springer 2017 (not opened; Theorem 4.11 as quoted in arXiv:2302.03010, §8).
- [LN] J. Lamperti, P. Ney, *Conditioned branching processes and their limiting diffusions*, Theory Probab. Appl. 13 (1968), 128–139 (not opened).
- [LP] A. Lambert, L. Popovic, *The coalescent point process of branching trees*, Ann. Appl. Probab. 23 (2013); arXiv:1101.2241 (introduction and Theorem 4.3 read).
- [Mac] N. MacAulay, *Group Theory of the Kolakoski Sequence*, arXiv:2605.14234 (preprint).
- [MC] J. Paglino, *MacAulay's conjecture on the groups of iterated run-length decoding*, kolakoski-results, `results/structure/macaulay-conjecture`.
- [PR] E. Peköz, A. Röllin, *New rates for exponential approximation and the theorems of Rényi and Yaglom*, Ann. Probab. 39 (2011), 587–608; arXiv:0907.2009.
- [Po] L. Popovic, *Asymptotic genealogy of a critical branching process*, Ann. Appl. Probab. 14 (2004), 2120–2148; arXiv:math/0503577 (introduction and Theorem 5 read).
- [RSS] Y.-X. Ren, R. Song, Z. Sun, *A 2-spine decomposition of the critical Galton–Watson tree and a probabilistic proof of Yaglom's theorem*, arXiv:1706.07125.
- [Ro] R. T. Rockafellar, *Convex Analysis*, Princeton University Press 1970 (not opened; Theorem 10.8 as quoted in arXiv:2511.04612, Lemma 2).
- [SG] E. Nogueira Jr. et al., *Short-range Ising spin glass: multifractal properties*, arXiv:cond-mat/9701009 (abstract read).
