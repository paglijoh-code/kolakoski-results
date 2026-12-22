# If the Kolakoski sequence misses a phase type, every ergodic law or its derivative has a parity marker

**Author:** Johnny Paglino

**Abstract.** Let K = 1221121221221… be the Kolakoski sequence and X_K its two-sided hull. A *typed key of depth h* at a cut i of K is the letter K_{i+1} together with the h parity bits of i, P(i), …, P^{h−1}(i), where P(i) is the sum of the first i letters. If K omits some smooth word (that is, if Dekking's conjecture fails), then K misses a typed key of some depth h (Lemma 0.2, the tile-embedding lemma, proved here in version 2). We prove that if some typed key of depth h is missing, then:

1. every factor of K has *two-return rank* at most S₀ = 2^h − 2 (Lemma 2.1; the rank counts nested pairs of repeated factors with independent letter-count parities);
2. for **every** ergodic invariant law ξ on X_K, the support of ξ or the support of its run-length derivative Dξ contains a *parity marker*, a word all of whose occurrences in any one point are at even distance (Theorem C). Hence every adjacent pair of levels of the derivative chain of ξ carries a measurable parity lock, found almost surely by a finite search;
3. on every minimal subsystem A of X_K, either A or its derivative DA carries a *continuous* parity lock;
4. if X_K has a unique minimal subsystem, then K has a parity lock of finite length (condition (II) below).

*Version 2.1 (22 December 2026): title, one sentence of the prior-art section, one remark and one credit corrected.*

**Status.** Every result is proved here. The proofs were refereed blind twice (the rank bound by one referee, the theorem by two); no step was found wrong, and the referees' presentation repairs are applied: the transitivity of supp Dξ and the support identity supp Dξ = D(supp ξ ∩ B) are stated and used explicitly, the input constant S₀ = 2^h − 2 is named, and the uses of the colour argument and of compactness are made precise. Version 2 adds a proof of the tile-embedding lemma (Lemma 0.2), which version 1 used as an unproved input to pass from "K omits a smooth word" to "K misses a typed key". That proof was written and checked by an independent blind referee (of a different note that uses the same lemma), including by computer on all smooth words of length at most 40; it is marked in §0 as not in the refereed version of this note. The results are now unconditional in that step.

**Disclosure.** Developed with the assistance of AI research tools; all proofs were checked by independent blind review and all computations rerun.

**Prior art.**
- **Measurable versus continuous eigenvalues.** A parity lock is an eigenfunction for the eigenvalue −1. For linearly recurrent and finite-rank Cantor systems, Bressaud, Durand and Maass characterise measurable and continuous eigenvalues by summability conditions on return times, and give systems with measurable eigenvalues that are not continuous [BDM1, Theorem 1 and Proposition 12], [BDM2, Theorem 3 and §5]. Theorem C is of a different kind: a combinatorial hypothesis on K (a missing key) forces, for every ergodic shift-invariant law ξ on X_K, a *finite* marker on supp ξ or on supp Dξ, and the minimal case upgrades it to a continuous lock. K is not known to be linearly recurrent or of finite rank.
- **Dekking's question.** That K contains every smooth (C^∞) word is part of Dekking's conjecture [De]; Dekking shows that it is equivalent to complement (mirror) invariance of the language of K [De, p. 7 of the 1995 report].
- **The tile-embedding lemma.** Its proof is the usual induction on height through the finite derivative, as in the proofs that every smooth word occurs in a smooth sequence [CH, Theorem 1.30] or in the two-sided smooth hull [MWW, Lemma 2.3]. We found the tile form (a factor of an expansion of one letter with prescribed colours) stated nowhere.
- **Lifting both parities.** Lemma 3.2 uses that occurrences of a word at both parities emit complementary expansions; for one-sided smooth sequences this is Henry's Lemma 8.2.2(iii) [He, p. 111].
- **Condition (II)** (a finite-length parity lock of K) is equivalent to K being morphic, by Theorem A of our note [parity lock and morphicity](../parity-lock-morphicity/NOTE.md); it is not used here.
- **New, to our knowledge:** the two-return rank and its cap (Lemma 2.1), and Theorem C.

---

## 0. Setting

**The sequence and cuts.** K = K₁K₂… is the sequence over {1, 2} starting with 1 whose j-th run has length K_j; the j-th run consists of the letter 1 for odd j and 2 for even j [Ko]. Cut i ≥ 0 sits before K_{i+1}. Put P(i) = K₁ + … + K_i. The (i+1)-st run of K occupies the cuts [P(i), P(i+1)); it has length K_{i+1} and consists of the letter 1 + (i mod 2).

**Typed keys.** For h ≥ 1, the typed key of depth h at cut i is

  (K_{i+1}; i mod 2, P(i) mod 2, …, P^{h−1}(i) mod 2).

There are 2^{h+1} possible keys. We say K *misses a key of depth h* if one of them occurs at no cut of K.

**Smooth words.** A finite word is smooth (a C^∞-word [De]) if it and all its iterated finite derivatives are words over {1, 2}, with Dekking's convention for the finite derivative D: for a word w with run lengths r₁, …, r_m, all at most 2, D(ε) = ε; if m = 1 then D(w) = 2 when r₁ = 2 and D(w) = ε when r₁ = 1; if m ≥ 2 then D(w) = (r₁, …, r_m) with r₁ deleted if r₁ = 1 and r_m deleted if r_m = 1. (Deleting both boundary runs regardless of length gives a larger class, for which Dekking's conjecture is false.) Factors of K are smooth [De].

**Tile words.** For a letter a ∈ {1, 2} and a word v, E_a(v) is the word with runs of lengths v₁, v₂, … and letters a, 3 − a, a, …. Put W₀(c) = c and W_h(c; b₁…b_h) = E_{1+b_h}(W_{h−1}(c; b₁…b_{h−1})), the *tile word*. Applying the run rule h times to a letter c with phases b₁, …, b_h gives W_h(c; b), the word occupying [P^h(i), P^h(i+1)) when the key at i is (c; b). If a tile word W_h(Y) is omitted from K, then the key Y is missing.

*[Lemmas 0.1–0.2 and Corollary 0.3 are new in version 2. Not in the refereed version of this note: the proof was written and checked by the blind referee of another note that uses the same lemma.]*

*Concatenation rule.* E_a(xvy) = E_a(x)·E_{a′}(v)·E_{a″}(y), where a′ is a flipped |x| times and a″ is a′ flipped |v| times. If x ≠ ε the last letter of E_a(x) is 3 − a′; if v ≠ ε the first letter of E_{a″}(y) is opposite to the last letter of E_{a′}(v).

**Lemma 0.1 (interior re-embedding).** If v is a factor of a tile word W_h(c; b), then for some a ∈ {0,1}^h the tile word W_{h+4}(2; 0000a) can be written x·W_h(c; b)·y with x, y nonempty.

*Proof.* W₄(2; 0000) = 12211 =: U. Let q = 1 if c = 2 and q = 3 if c = 1, so U[q] = c with 0 < q < 4 (zero-based). Put V₀ = U and I₀ = [q, q+1). Given V_{j−1}[s, e) = W_{j−1}(c; b₁…b_{j−1}) with s ≥ 1 and e < |V_{j−1}|, choose a_j ≡ b_j + s (mod 2) and V_j = E_{1+a_j}(V_{j−1}). By the concatenation rule the block expands starting with colour 1 + b_j, so to W_j(c; b₁…b_j), and it is preceded and followed by the expansions of nonempty words, which are nonempty. After h steps V_h = W_{h+4}(2; 0000a₁…a_h) contains W_h(c; b) with nonempty words on both sides. ∎

**Lemma 0.2 (tile embedding).** Every smooth word w is a factor of a tile word W_h(c; b) with h ≥ 4.

*Proof.* Induction on |w|; w = ε is trivial.
- If D(w) = ε and w ≠ ε, then w is one run of length 1 or two runs of length 1, so w ∈ {1, 2, 12, 21}, each a factor of 12211 = W₄(2; 0000).
- Otherwise v := D(w) is smooth (its derivatives are those of w) and |v| < |w| (|D(w)| ≤ m ≤ |w|, and if m = |w| then r₁ = 1 is deleted). By induction and Lemma 0.1 there is a tile word T = W_h(c; b) = xvy with x, y nonempty. Let α be the first run of w if m ≥ 2 and it has length 1, and α = ε otherwise; let β be the last run of w if m ≥ 2 and it has length 1, and β = ε otherwise. The runs of w between α and β have lengths v and alternate in colour; let γ be the letter of the first of them. Then w = α·E_γ(v)·β, where α, if present, is the single letter 3 − γ, and β, if present, is the letter opposite to the last letter of E_γ(v). Choose b′ ∈ {0, 1} such that 1 + b′ flipped |x| times is γ. By the concatenation rule E_{1+b′}(T) = E(x)·E_γ(v)·E(y) = W_{h+1}(c; b, b′), where E(x) is nonempty and ends with 3 − γ, and E(y) is nonempty and begins with the letter opposite to the last letter of E_γ(v). So w = α·E_γ(v)·β is a factor of W_{h+1}(c; b, b′). ∎

**Corollary 0.3.** *If K omits a smooth word, then K misses a typed key of some depth h.* Indeed, take w ∉ L(K) smooth and W_h(c; b) ∋ w by Lemma 0.2; if the key (c; b) occurred at a cut i of K, the tile K[P^h(i), P^h(i+1)) = W_h(c; b) would contain w. So the results below, stated under the hypothesis "K misses a key of depth h", apply whenever Dekking's conjecture fails.

**The hull.** X_K is the set of two-sided sequences all of whose finite factors occur in K. It is compact and shift-invariant; S is the shift and C the letter complement. Every point of X_K is mixed (contains both letters) and has runs of length at most 2. A factor of a point of X_K extends to arbitrarily long factors on the left, so it occurs in K arbitrarily far from the start; in particular L(X_K) ⊆ L(K), where L denotes the language (set of finite factors).

**Run starts and the derivative.** B = {x : x_{−1} ≠ x₀} is the clopen set of run starts; every point has a run start within distance 2. On B let D(x) be the sequence of full run lengths of x, with the run at the origin indexed 0. The return map to B (move to the next run start) is intertwined with S by D. For an invariant law ξ on X_K put

  Dξ = D_*(ξ|_B)/ξ(B),

the run-start Palm law pushed to the run lengths. For a minimal subsystem A put DA = D(A ∩ B).

**Locks and markers.** A *lock* of an invariant law η is a measurable f with values ±1 and f∘S = −f η-a.s. A lock of a subshift A is a continuous such f on A. A *parity marker* of a subshift Y is a word w that occurs in Y and such that any two occurrences of w in the same point of Y are at even displacement.

**Conditions (I) and (II).** (I): for every n, some length-n factor of K occurs in K at positions of both parities. (II) is its negation: for some n, every length-n factor of K occurs in K only at positions of one parity (a parity lock of K of finite length).

## 1. The phase group

For an h-bit phase string (i, t) (first bit i, tail t) and a letter c, put

  g_c(i, t) = (1 − i, g_{1+i}^c t),

with the empty string fixed. Crossing the letter c = K_{i+1} at cut i maps the key phases at i to those at i + 1: the first bit flips, and the (i+1)-st run of K consists of c copies of the letter 1 + (i mod 2), so the tail is advanced by crossing c copies of that letter one level down. For a word U write g_U for crossing U in order, composing right to left. Each g_c preserves prefixes, so G_h = ⟨g₁, g₂⟩ acts on the binary tree of depth h and is a finite 2-group.

**Lemma 1.1 (transitivity).** G_h is transitive on the 2^h phase strings.

*Proof.* Direct computation gives
  g₁^{−1}g₂ = (fixes the first bit; sections g₁ at child 0 and g₂ at child 1),
  g₁² = (fixes the first bit; sections g₂g₁ at child 0 and g₁g₂ at child 1).
Restricted to the stabiliser of the first bit, taking the section at a child is a homomorphism. Its image at child 0 contains ⟨g₁, g₂g₁⟩ = G_{h−1}, and at child 1 it contains ⟨g₂, g₁g₂⟩ = G_{h−1}. By induction on h (base case h = 1: g₁ = g₂ = the flip), the stabiliser is transitive on each half, and g₁ flips the first bit. ∎

**Lemma 1.2 (two independent returns generate).** For a word W let d(W) = (#₁W, #₂W) mod 2 ∈ F₂². If r₁, r₂ ∈ G_h are conjugates of g_{W₁}, g_{W₂} with d(W₁), d(W₂) independent over F₂, then ⟨r₁, r₂⟩ = G_h.

*Proof.* Every proper subgroup H of a finite 2-group G has a strictly larger normaliser: H acts on G/H, which has an even number 2^k ≥ 2 of points and at least one fixed point, hence at least two; the fixed points are the cosets of N(H). So a maximal proper subgroup M is normal, and G/M has no nontrivial proper subgroup, so G/M ≅ C₂. If ⟨r₁, r₂⟩ were proper it would lie in such an M, the kernel of a nonzero homomorphism χ: G_h → F₂. A homomorphism to F₂ is a class function, and χ(g_W) = d(W)·(χ(g₁), χ(g₂)). Then d(W₁)·v = d(W₂)·v = 0 with v = (χ(g₁), χ(g₂)), and independence forces v = 0, i.e. χ = 0, a contradiction. ∎

## 2. Two-return rank and the cap

For two occurrences of an identical factor at positions p < q of a finite word V, the *return vector* is d(p, q) = d(V[p:q]) (zero-based half-open slices; overlaps allowed). Define nested classes of finite words:
- B₀ consists of the words containing both letters;
- V ∈ B_{s+1} if V has two pairs of occurrences of equal factors, each repeated factor in B_s, whose two return vectors are independent over F₂.

The two pairs may repeat different factors at unrelated places. Membership passes to superwords, and B_{s+1} ⊆ B_s (by induction; the base B₁ ⊆ B₀ holds because a repeated factor in B₀ is mixed, so its container is). The *rank* of V is the largest s with V ∈ B_s, or −1 if V is not mixed. Independent vectors are nonzero, so p ≠ q, the repeated factor is strictly shorter than its container, and the rank is finite.

**Lemma 2.1 (rank cap).** Let h ≥ 1. Every V ∈ B_{2^h−1} that is a factor of K contains a start of every typed key of depth h. Consequently, **if K misses a typed key of depth h, then every factor of K has rank at most S₀ = 2^h − 2.** Since L(X_K) ⊆ L(K), the same bound holds for every factor of every point of X_K.

*Proof.* Fix a key z = (c*; s*) of depth h. For a finite word V and an h-bit string t, propagate t formally through V: the phase string at position p is A_p t, where A_p = g_{V[:p]}, and the key at p is (V[p]; A_p t). Let D(V) be the set of initial strings t (arbitrary, not only those occurring in K) for which z occurs at no position of V. If V contains the letter c*, say V[p] = c*, then A_p^{−1}s* ∉ D(V); so a mixed word has |D(V)| ≤ 2^h − 1. If U = V[p:p+|U|] is a factor of V, then t ∈ D(V) implies A_p t ∈ D(U), and A_p is a bijection, so t ↦ A_p t maps D(V) injectively into D(U).

We show by induction on s that |D(V)| ≤ max(0, 2^h − 1 − s) for V ∈ B_s. The case s = 0 was just shown. Let V ∈ B_{s+1}; since V ∈ B_s, |D(V)| ≤ 2^h − 1 − s. Suppose equality holds and the bound is positive. Take a pair of occurrences of a factor U ∈ B_s at p < q. Both A_p D(V) and A_q D(V) are subsets of D(U) of size |D(V)| ≥ |D(U)|, so both equal D(U). Hence D(V) is invariant under A_q^{−1}A_p and its inverse A_p^{−1}A_q = A_p^{−1} g_{V[p:q]} A_p, a conjugate of g_{V[p:q]}. The same holds for the second pair, with an independent return vector. By Lemma 1.2 these two elements generate G_h, so D(V) is a nonempty proper G_h-invariant set, contradicting Lemma 1.1. So |D(V)| ≤ 2^h − 2 − s. Once the bound reaches 0 it persists, by containment. Hence D(V) = ∅ for V ∈ B_{2^h−1}.

If such a V occurs in K starting at cut i, take t to be the actual phases at i: then A_p t are the actual phases at i + p, and since t ∉ D(V), the key z occurs in K. ∎

## 3. Facts about the hull

**Lemma 3.1 (derivative on the hull).**
(a) D maps B ∩ X_K continuously into X_K and intertwines the return map to B with S.
(b) If A ⊆ X_K is minimal, the return system on A ∩ B is minimal, and DA is a minimal subsystem of X_K.
(c) If ξ is an ergodic invariant law on X_K, then Dξ is ergodic, and
  supp Dξ = D(supp ξ ∩ B).
In particular D(y) ∈ supp Dξ for every run start y ∈ supp ξ, and every word of L(supp Dξ) is the run-length word of a framed run expansion occurring in supp ξ.

*Proof.* (a) A factor of x ∈ X_K consisting of complete runs framed by their neighbouring letters occurs in K away from the start, and complete framed runs of K read consecutive letters of K, because K is its own run-length sequence. So the run-length word is a factor of K, and D(x) ∈ X_K. Continuity and the intertwining are clear.
(b) B is clopen and every orbit of A visits it, so visits of a dense orbit to relatively open subsets of A ∩ B occur at run starts; hence the return system is minimal. Its image under the factor map D is minimal for S.
(c) Inducing an ergodic law on a set of positive measure gives an ergodic law, and a factor of an ergodic law is ergodic. Since B is clopen, supp(ξ|_B) = supp ξ ∩ B; for a continuous map of compact spaces, the support of a push-forward is the image of the support. ∎

**Lemma 3.2 (a complementary pair under (I)).** If (I) holds, there is a minimal subsystem A ⊆ X_K with CA ⊆ X_K. If X_K has a unique minimal subsystem A, then A = CA.

*Proof.* Under (I), for each n a factor u of length n occurs in K at cuts of both parities. The runs emitted by these two occurrences are the expansions of u starting with the two different letters, so they are complementary words, both factors of K, of length at least n. Centre them and pass to a common convergent subsequence: the limit x lies in X_K and so does Cx. The orbit closure of x lies in X_K ∩ C(X_K); choose a minimal A in it. Then CA ⊆ X_K is also minimal. Under uniqueness, A = CA. ∎

## 4. The theorem

**Theorem C.** Suppose K misses a typed key of depth h, so that every factor of X_K has rank at most S₀ = 2^h − 2 (Lemma 2.1). Then:
(a) for every ergodic invariant law ξ on X_K, supp ξ or supp Dξ has a parity marker;
(b) for every such ξ and every j ≥ 0, one of D^jξ, D^{j+1}ξ has a measurable lock, given by the parity of the position of any occurrence of a marker; a marker occurs almost surely, at a distance that may depend on the point;
(c) for every minimal subsystem A of X_K, either A or DA has a continuous lock.

The proof uses the phase group only at the fixed depth h of the missing key. If K omits a smooth word, the hypothesis holds for some h, by Corollary 0.3.

*Proof.* Write Y = supp ξ and Z = supp Dξ. By Lemma 3.1(c), Dξ is ergodic and Z = D(Y ∩ B). Since L(Y), L(Z) ⊆ L(K), every factor of a point of Y or Z has rank at most S₀.

**Step 1 (one line at maximal rank).** Let s* be the maximal rank of a word of L(Z); it is finite (at most S₀) and at least 0, since points of X_K are mixed. Let v ∈ L(Z) have rank s*. We claim that the return vectors of all pairs of occurrences of v in points of Z span at most a line of F₂².

Z is the support of the ergodic law Dξ, so a Dξ-generic point contains every word of L(Z) (each has positive measure, since Z is the support). Suppose two pairs of occurrences of v, possibly in different points of Z, had independent return vectors; each pair lies in a finite word W_i ∈ L(Z). A generic point contains W₁ and W₂, and the window V between them is a word of L(Z) with two pairs of occurrences of v ∈ B_{s*} with independent returns, so V ∈ B_{s*+1}, contradicting maximality. This is the only use of ergodicity; the step fails for non-transitive subshifts. (Example: in the union of the orbits of (12)^∞ and (112)^∞, every factor has rank at most 0 and the word 12 has return vectors (1,1) and (0,1), but no single factor contains both.)

So there is a nonzero linear functional λ on F₂² killing every return of v: one of length (#₁ + #₂), #₁, or #₂ is even for every return. (If every return is 0, take λ = length.)

**Step 2 (the marker).**
- If λ = length, any two occurrences of v in one point of Z are at even displacement, so v is a parity marker of Z.
- Otherwise λ = #₁ or λ = #₂. Since v ∈ L(Z) and Z = D(Y ∩ B), some y ∈ Y has a run start at which the run-length word begins with v; let c be the letter of that run and c′ the letter of the run expanding the last letter of v. Let w = c̄ · E_c(v) · c̄′, where E_c(v) is the run expansion of v starting with letter c and c̄ = 3 − c. Then w occurs in Y. The frame letters force run boundaries before and after E_c(v), so the occurrences of w in a point y′ ∈ Y correspond exactly to the run starts of y′ with letter c at which D(y′) (an element of Z by Lemma 3.1(c)) begins with v.
  Take two occurrences of w in one point of Y. The number of runs between them is the length of the corresponding return of v, and it is even because both start with the same letter c; so the return has #₁ + #₂ ≡ 0. The physical displacement is #₁ + 2#₂ ≡ #₁ (mod 2). If λ = #₁ the displacement is even directly, without the colour argument. If λ = #₂, the colour argument gives #₁ ≡ #₂ ≡ 0, so the displacement is even. Either way w is a parity marker of Y.
This proves (a). This argument does not remove the "or": when λ = length, the lift gives even run counts but leaves #₁ free. For general laws on {1,2}^ℤ the "or" is needed: the orbit law of (122)^∞ has no parity marker, since its period 3 is odd, while its derivative, the orbit law of (12)^∞, has one. We do not know whether it is needed on X_K. *[The last two sentences are not in the refereed version.]*

**Step 3 (measurable locks).** Each D^jξ is an ergodic law on X_K (Lemma 3.1(c), iterated), so (a) applies to it: supp D^jξ or supp D^{j+1}ξ has a marker w. Its cylinder has positive measure, so by ergodicity almost every orbit contains w. Put f(x) = (−1)^k where k is the position of any occurrence of w in x. This is well defined because the marker property holds at every point of the support, and f∘S = −f. This proves (b).

**Step 4 (minimal subsystems).** Let A be minimal and ξ an ergodic law on A; then supp ξ = A and, by Lemma 3.1(c), supp Dξ = D(A ∩ B) = DA. By (a), A or DA has a marker w. In a minimal subshift every point contains w, so the open sets S^{−k}[w], k ∈ ℤ, cover it; by compactness finitely many, |k| ≤ R, do. Then f depends only on the window [−R, R + |w|] and is a continuous lock. This proves (c). ∎

**Corollary 4.1 (unique minimal subsystem).** If K misses a typed key and X_K has a unique minimal subsystem A, then (II) holds.

*Proof.* By Lemma 3.1(b), DA is minimal, so DA = A, and Theorem C(c) gives a continuous lock f on A. Suppose (I) held. Then A = CA by Lemma 3.2. Encode a run start x ∈ A ∩ B by (y, q) = (D(x), x₀); this is injective with continuous inverse (expansion), and its image Z_A is minimal for T(y, q) = (Sy, q̄) by Lemma 3.1(b). Since A = CA, both values of q occur over every y ∈ DA = A. Let s(1) = 1, s(2) = −1. The set {(y, q) ∈ Z_A : f(y) = s(q)} is clopen and T-invariant (f(Sy) = −f(y) and s(q̄) = −s(q)); it is nonempty and proper, since exactly one of the two values of q over each y satisfies it. This contradicts minimality of Z_A. So (I) fails, that is, (II) holds. ∎

The uniqueness hypothesis is not supplied by a lock on one subsystem.

**Contrapositive.** If, for a single ergodic law ξ on X_K, neither supp ξ nor supp Dξ has a parity marker, then K contains every typed key of every depth (and hence, by Corollary 0.3, every smooth word).

## 5. A remark for experiments

A parity marker produces truly monochromatic stretches: all its occurrences in a point have the same parity. In a fixed ergodic component, a word w of positive mass that is not a marker of the support has an odd return with positive probability somewhere, and by ergodicity occurrences of both parities recur along a typical orbit. So, at an occurrence of an unmarked word, the probability that the next k occurrences all have the same parity tends to 0 as k grows; for a marker it is 1. For fixed k one may truncate the return window at physical lag L and then let L grow: the frequency of starts whose k-th successor lies beyond L is at most k/L, up to endpoint terms, by summing successive gaps. These are tests on fixed words of positive mass; passing them does not exclude a measurable lock in a broader class of systems.

## 6. Computation

`code/rank.cpp` (C++17, about ten seconds) builds the rows I_r = [P^r(2), P^{r+1}(2)) of K and prints, for eight rows, the minimum length of a factor of the row of rank at least 0, 1, 2, …:

| row r | row length | minimum length for rank 0, 1, 2, … |
|---|---|---|
| 15 | 430 | 2, 6, 22, 245 |
| 20 | 3,263 | 2, 6, 22, 159 |
| 24 | 16,526 | 2, 6, 22, 159, 5,281 |
| 28 | 83,702 | 2, 6, 22, 159, 3,421 |
| 32 | 423,683 | 2, 6, 22, 159, 2,124 |
| 36 | 2,144,990 | 2, 6, 22, 159, 1,448 |
| 40 | 10,858,479 | 2, 6, 22, 159, 1,448, 1,685,896 |
| 45 | 82,456,319 | 2, 6, 22, 159, 1,448, 1,298,909 |

On row 15 the program also checks its minimal-word shortcut against an exhaustive scan over all pairs. So K has factors of rank at least 5. [Not in the refereed version: by Lemma 2.1, a missing key of depth h would need 5 ≤ 2^h − 2, so every typed key of depth at most 2 occurs in K. The rank of K's factors keeps growing on the rows computed, so finite prefixes do not suggest a missing key; they also cannot exclude one.]

## References

- [BDM1] X. Bressaud, F. Durand, A. Maass, *Necessary and sufficient conditions to be an eigenvalue for linearly recurrent dynamical Cantor systems*, J. London Math. Soc. 72 (2005), 799–816; arXiv:0801.4619. Theorem 1, Proposition 12.
- [BDM2] X. Bressaud, F. Durand, A. Maass, *Eigenvalues of finite rank Bratteli–Vershik dynamical systems*, arXiv:1208.3348 (preprint). Theorem 3, §5.
- [CH] J. Cassaigne, R. Henry, *The complexity of smooth words over binary alphabets*, arXiv:2603.10733 (preprint). Theorem 1.30.
- [De] F. M. Dekking, *What is the long range order in the Kolakoski sequence?*, Report 95-100, TU Delft, 1995; published in *The Mathematics of Long-Range Aperiodic Order* (R. V. Moody, ed.), NATO ASI Ser. C 489, Kluwer, 1997, 115–125.
- [He] R. Henry, *Complexité et minimalité pour les substitutions et les mots lisses*, PhD thesis, Aix-Marseille Université, 2026; HAL tel-05785290. Lemma 8.2.2 (p. 111).
- [Ko] W. Kolakoski, Problem 5304, Amer. Math. Monthly 72 (1965), 674.
- [MWW] A. C. Mitchell, J. J. Walton, M. F. Whittaker, *Self-similarity and chain mixing of the full Kolakoski shift*, arXiv:2611.06878 (preprint, v2). Lemma 2.3.

