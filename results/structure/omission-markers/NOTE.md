# If the Kolakoski sequence misses a phase type, every ergodic law or its derivative has a parity marker

**Author:** Johnny Paglino

**Abstract.** Let K = 1221121221221… be the Kolakoski sequence and X_K its two-sided hull. A *typed key of depth h* at a cut i of K is the letter K_{i+1} together with the h parity bits of i, P(i), …, P^{h−1}(i), where P(i) is the sum of the first i letters. If K omits some smooth word (that is, if Dekking's conjecture fails), then K misses a typed key of some depth h (Lemma 0.2, the tile-embedding lemma, proved here in version 2). We prove that if some typed key of depth h is missing, then:

1. every factor of K has *two-return rank* at most S₀ = 2^h − 2 (Lemma 2.1; the rank counts nested pairs of repeated factors with independent letter-count parities);
2. for **every** ergodic invariant law ξ on X_K, the support of ξ or the support of its run-length derivative Dξ contains a *parity marker*, a word all of whose occurrences in any one point are at even distance (Theorem C). Hence every adjacent pair of levels of the derivative chain of ξ carries a measurable parity lock, found almost surely by a finite search;
3. on every minimal subsystem A of X_K, either A or its derivative DA carries a *continuous* parity lock;
4. if X_K has a unique minimal subsystem, then K has a parity lock of finite length (condition (II) below).

Version 4 adds a companion to the last item, with no missing key assumed: if X_K has at most two minimal subsystems, then K has a parity lock of finite length, and so is morphic, or K contains every smooth word (Corollary 4.2). Version 5 extends this to at most five minimal subsystems if K is recurrent (Corollary 4.3); it is not known whether X_K has only finitely many minimal subsystems. Version 6 adds Section 8, on reversal: if K is recurrent and omits a smooth word, then the dimension d₂ of the space of continuous functions X_K → F₂ modulo coboundaries u + u∘S is even or infinite, while for a K that is also not morphic every reversal-invariant minimal subsystem has an odd or infinite d₂. All three hypotheses are open, and no case is excluded.

Section 7, new in version 3, asks what a missing word would cost in complexity. Let p_K(n) be the number of factors of K of length n and ρ = log 3/log(3/2) = 2.7095…; there are at least c·n^ρ smooth words of length n. If K omits a smooth word, then p_K(n) ≤ n^{ρ−ε} for some ε > 0 and all large n, provided that one of three open statements holds: the frequency of 2 converges uniformly over the factors of K, or the number of smooth words has order n^ρ, or the extreme expansions of a 2 grow at equal rates. Without any hypothesis, either this loss occurs or K contains arbitrarily long complementary pairs of words with a fixed imbalance of letters. The loss is unconditional (computer-assisted) if the missing word has height at most 32; by a computation, every smooth word of height at most 26 occurs in K. Nobody knows whether any smooth word is missing from K.

*Version 3 (22 December 2026) adds Section 7. Everything in version 2.1 is kept. Version 4 (22 December 2026) adds Corollary 4.2; nothing else is changed. Version 5 (22 December 2026) adds the end of Section 4, from Corollary 4.3 on; earlier statements and proofs are unchanged. Version 6 (24 December 2026) adds Section 8; earlier statements and proofs are unchanged.*

**Status.** Every result is proved here, with these quoted inputs: Lemma 1, Theorem A and the end of §3 of [PL] in Section 4; Theorem 3 of [DCo] for the case of a recurrent K in Corollary 4.3; and the inputs named in §7. The proofs of version 1 were refereed blind twice (the rank bound by one referee, the theorem by two); no step was found wrong, and the referees' presentation repairs are applied: the transitivity of supp Dξ and the support identity supp Dξ = D(supp ξ ∩ B) are stated and used explicitly, the input constant S₀ = 2^h − 2 is named, and the uses of the colour argument and of compactness are made precise. Version 2 adds a proof of the tile-embedding lemma (Lemma 0.2), which version 1 used as an unproved input to pass from "K omits a smooth word" to "K misses a typed key". That proof was written and checked by an independent blind referee (of a different note that uses the same lemma), including by computer on all smooth words of length at most 40; it is marked in §0 as not in the refereed version of this note. The results are now unconditional in that step. *Added in version 6:* Section 8. It is proved by hand; its quoted inputs are Theorem A of [PL] and Theorem 3 of [DCo]. The case f = 0 of Theorem 8.1 and Lemma 8.9 were found by a second AI tool that worked in parallel, and an AI reader rebuilt them. The case f ≥ 1, Lemma 8.6, Theorem 8.2 and Theorem 8.3(a), (c) were found by an AI reader with a topological proof of the formula; another AI reader checked them and gave the elementary proof that is printed here. Proposition 8.4, Corollary 8.5 and the exact hypotheses of Theorem 8.3(b) come from one AI reader; the blind referee named below was their second reader. The proofs of Lemma 8.7, Theorem 8.3(a) and Lemma 8.10 as printed were written for this version. Section 8 was then read blind by a separate AI referee, who rebuilt every proof in it and found no gap. That referee opened [OS] and read the quoted parts of [PL], [DZ] and [SCG], but did not open [DCo, Theorem 3] and [De]. [DCo, Theorem 3] had been opened and checked for version 5; [De] was not opened again for Section 8. The repairs from this reading, which concern one reference inside the proof of Theorem 8.2, wording and the status, are applied and were not read again. *Added in version 5:* Corollary 4.3, Proposition 4.6, and Lemmas 4.4, 4.5 and 4.7. A blind reader checked these additions line by line, rebuilt all proofs from the definitions and ran through the case lists by a separate program; no gap was found. The reader asked for repairs to two sentences of the prior art, to the description of [FM] and to one reference, which are applied. *Added in version 4:* Corollary 4.2; it was found by an independent reader of a later study; the proof printed here was written afterwards and checked line by line by that reader. *Added in version 3:* Section 7. Its proofs were checked by independent readers, and the text was then read blind by another referee, who found no wrong conclusion; the repairs are applied. Theorem 7.1(a) and the first statement of Corollary 7.3 are computer-assisted, with three inputs named in §7.5; Theorem 7.1(b)–(d) and Theorem 7.2 use no computation.

**Disclosure.** Developed with the assistance of AI research tools; all proofs were checked by independent blind review and all computations rerun; for the parts added in versions 5 and 6 see the status above.

**Prior art.**
- **Measurable versus continuous eigenvalues.** A parity lock is an eigenfunction for the eigenvalue −1. For linearly recurrent and finite-rank Cantor systems, Bressaud, Durand and Maass characterise measurable and continuous eigenvalues by summability conditions on return times, and give systems with measurable eigenvalues that are not continuous [BDM1, Theorem 1 and Proposition 12], [BDM2, Theorem 3 and §5]. Theorem C is of a different kind: a combinatorial hypothesis on K (a missing key) forces, for every ergodic shift-invariant law ξ on X_K, a *finite* marker on supp ξ or on supp Dξ, and the minimal case upgrades it to a continuous lock. K is not known to be linearly recurrent or of finite rank.
- **Dekking's question.** That K contains every smooth (C^∞) word is part of Dekking's conjecture [De]; Dekking shows that it is equivalent to complement (mirror) invariance of the language of K [De, p. 7 of the 1995 report].
- **The tile-embedding lemma.** Its proof is the usual induction on height through the finite derivative, as in the proofs that every smooth word occurs in a smooth sequence [CH, Theorem 1.30] or in the two-sided smooth hull [MWW, Lemma 2.3]. We found the tile form (a factor of an expansion of one letter with prescribed colours) stated nowhere.
- **Lifting both parities.** Lemma 3.2 uses that occurrences of a word at both parities emit complementary expansions; for one-sided smooth sequences this is Henry's Lemma 8.2.2(iii) [He, p. 111].
- **Condition (II)** (a finite-length parity lock of K) is equivalent to K being morphic, by Theorem A of our note [parity lock and morphicity](../parity-lock-morphicity/NOTE.md); it is used to read (II) as "K is morphic" in Corollaries 4.2 and 4.3 and in Proposition 4.6.
- **At most two minimal subsystems (Corollary 4.2).** If K is uniformly recurrent, so that X_K is minimal, the conclusion is a theorem of Cassaigne and Henry [CH, Theorem 1.40(ii)].
- **More minimal subsystems (from Corollary 4.3 on).** Recurrence enters only through Della Corte's theorem that recurrence of K implies closure of its factors under reversal [DCo, Theorem 3]. The parity column is his "history of parity" [DCo, Definition 7]. If K is recurrent and omits a smooth word, then two cuts with equal columns exist by his Theorem 2, for any number of minimal subsystems: otherwise the factors of K would be closed under the exchange of letters, and then K contains every smooth word, by the induction in the proof of Lemma 4.4(a). Proposition 4.6 concerns a K that is not recurrent. The selectors used in Lemma 4.5 are those of [DZ, Lemma 9.4].
- **Complexity and missing words (Section 7).** Credits are given in §7.1, in particular to Theorem 1 of our note [DC] for the exponential loss of tile mass caused by a missing key.
- **Reversal and coinvariants (Section 8).** Credits are given in §8.1. Theorem 8.1 is close to a theorem of Ortega and Scarparo [OS, Theorem 3.6(iii)] on the homology of actions of ℤ ⋊ ℤ₂, and we claim no novelty for it.
- **New, to our knowledge:** the two-return rank and its cap (Lemma 2.1), Theorem C, Corollaries 4.2 and 4.3, Proposition 4.6, Theorems 7.1 and 7.2, and Theorems 8.2 and 8.3 with Proposition 8.4. For the additions of versions 5 and 6 the search was short: our notes and a few web searches.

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

**Corollary 4.2 (at most two minimal subsystems; new in version 4).** *If X_K has at most two minimal subsystems, then (II) holds, or K contains every smooth word.* By Theorem A of our note [parity lock and morphicity](../parity-lock-morphicity/NOTE.md), (II) means that K is morphic.

*Proof.* The proof does not use Theorem C. Suppose that (II) fails, that is, (I) holds. Let 𝓜 be the set of minimal subsystems of X_K, with one or two members. The map A ↦ DA sends 𝓜 to 𝓜 by Lemma 3.1(b). It is onto [PL, Lemma 1], so it is a permutation of 𝓜. By Lemma 3.2 there is an A ∈ 𝓜 with CA ∈ 𝓜. As D(Cx) = D(x) for run starts x, D(CA) = DA, so CA = A.

*Expansions.* Let Y ∈ 𝓜 and v ∈ L(DY). Then v is read in D(x) for some run start x ∈ Y. The runs of x whose lengths are the letters of v, together with one letter before them and one after them, form a word of L(Y). We call it the framed expansion of v; its colours are fixed by the colour of its first run. It is longer than v. If CY = Y, then L(Y) contains the framed expansions of v in both colours.

*Case DA = A.* Here L(A) contains, with each of its words, both framed expansions. It contains the letters 1 and 2. By induction on h it contains all tile words W_h(c; b), and by Lemma 0.2 every smooth word. As L(A) ⊆ L(K), K contains every smooth word.

*Case DA = B ≠ A.* Then DB = A. A and B are disjoint and closed, so the length of their common words is bounded. Let w be a longest word in L(A) ∩ L(B); it is not empty, since both languages contain the letter 1. From w ∈ L(A) = L(DB) we see that L(B) contains the framed expansion of w in one of the colours. From w ∈ L(B) = L(DA) and CA = A we see that L(A) contains the framed expansions of w in both colours. So A and B have a common word that is longer than w, a contradiction. ∎

The proof works in the same way if X_K has finitely many minimal subsystems and every cycle of A ↦ DA on them has length at most 2. A cycle of length 3 with A = CA and two other members is not excluded by this argument.

**Contrapositive.** If, for a single ergodic law ξ on X_K, neither supp ξ nor supp Dξ has a parity marker, then K contains every typed key of every depth (and hence, by Corollary 0.3, every smooth word).

### More than two minimal subsystems

*[New in version 5.]*

**It is not known whether X_K has only finitely many minimal subsystems.** Everything in the rest of this section is conditional on that. For any finite number of minimal subsystems, our note [FM] gives the same conclusion under further open hypotheses: either on frequencies in K, or on the lengths at the two sides of cuts together with the existence of one density. 𝓜 is the set of minimal subsystems of X_K, and R is reversal, (Rx)_i = x_{−i}.

**Corollary 4.3 (at most five minimal subsystems).** *Suppose that X_K has at most five minimal subsystems and that reversal maps this collection to itself. Then K is morphic or contains every smooth word. In particular this holds if K is recurrent and X_K has at most five minimal subsystems.*

*For any finite number of minimal subsystems the same conclusion holds if each of them is invariant under reversal.*

K is *recurrent* if each of its factors occurs in K again. This is not known. If it holds, the set of factors of K is closed under reversal [DCo, Theorem 3]. Then RX_K = X_K, and reversal maps 𝓜 to itself.

*Steps.* Let 𝓜 be finite. Then A ↦ DA is a permutation of 𝓜, as in the proof of Corollary 4.2. For Y ∈ 𝓜 let Y⁺ ∈ 𝓜 be the member with D(Y⁺) = Y, and let Y^{(n)} be the member reached from Y after n such steps. The step Y → Y⁺ is *free* if C(Y⁺) = Y⁺, and *locked* otherwise. For a locked step C(Y⁺) ∉ 𝓜, since D(CY⁺) = D(Y⁺) and D is injective on 𝓜. If w ∈ L(Y), then L(Y⁺) contains the framed expansion of w in at least one colour, and in both colours if the step is free.

**Lemma 4.4 (cycles).** *Let 𝓜 be finite, suppose that K omits a smooth word, and that (II) fails. Then the permutation D of 𝓜 has a cycle with a free step. Let 𝒞 be such a cycle, with p members.*
- (a) *𝒞 has a locked step.*
- (b) *For each 0 < d < p there is Y ∈ 𝒞 such that the steps Y → Y⁺ and Y^{(d)} → Y^{(d+1)} are both locked.*
- (c) *p ≥ 3, and 𝒞 contains a free step followed by two locked steps.*

*Proof.* As in the proof of Corollary 4.2 there is A ∈ 𝓜 with CA = A. The step that ends in A is free.

(a) Suppose that all steps of 𝒞 are free. Every Y ∈ 𝒞 contains the letters 1 and 2, and L(Y⁺) contains with each word v of L(Y) both expansions of v. By induction on h, L(Y^{(h)}) contains all tile words W_h(c; b), for every Y ∈ 𝒞. So L(Y) contains all tile words, and by Lemma 0.2 all smooth words. This contradicts the omission.

(b) Suppose that for every Y ∈ 𝒞 one of the two steps is free. Let w be a common word of Y and Y^{(d)}; for instance the letter 1. One of L(Y⁺), L(Y^{(d+1)}) contains the framed expansion of w in both colours and the other one in some colour. So Y⁺ and Y^{(d+1)} have a common word longer than w. Repeating this gives common words of unbounded length for pairs Z ≠ Z^{(d)} in 𝒞. But different members are disjoint closed sets, and there are finitely many pairs, so the length of their common words is bounded.

(c) If p = 1, the only step is free, against (a). So p ≥ 2, and (b) with d = 1 gives two consecutive locked steps. Go back from them to the last free step before them. It is followed by two locked steps, and p ≥ 3. ∎

**Lemma 4.5 (reflection).** *Let Y₀, Y₁, Y₂, Y₃ be minimal subsystems of X_K with DY_{i+1} = Y_i, such that CY₁ = Y₁, CY₂ ≠ Y₂ and CY₃ ≠ Y₃. Then RY₃ ≠ Y₃.*

*Proof.* For a two-sided y and a letter a let E_a(y) be the sequence with run lengths y_k whose run 0 starts at the origin and has the letter a. Bits are added mod 2.

*Selectors.* Let Y → Z be a locked step: DZ = Y and CZ ≠ Z. Let y ∈ Y. At least one of E₁(y), E₂(y) lies in Z, since y = D(z) for a run start z ∈ Z. Not both do: they are complementary, Z ∩ CZ would be nonempty, and Z = CZ by minimality. So there is a unique bit β(y) with E_{1+β(y)}(y) ∈ Z. The sets {β = 0} and {β = 1} are closed, so β is continuous. Moving the origin to the next run gives S^{y₀}E_a(y) = E_{3−a}(Sy), so β(Sy) = β(y) + 1.

Let β and β₂ be the selectors of Y₁ → Y₂ and Y₂ → Y₃. For y ∈ Y₁ put e(y) = E_{1+β(y)}(y) ∈ Y₂ and c(y) = β₂(e(y)). As e(Sy) = S^{y₀}e(y), we get c(Sy) = c(y) + y₀.

*A constant.* Since CY₁ = Y₁, we can put k(y) = c(Cy) + c(y) + β(y) on Y₁. Then k(Sy) = k(y) + (3 − y₀) + y₀ + 1 = k(y). So k is continuous and invariant on a minimal system, and k = κ is constant.

*Reversal.* The run at the origin of E_a(y) has its last letter at y₀ − 1. So E_a(Ry) = S^{−(y₀−1)}R E_a(y). Hence D(RZ) = R(DZ) for subshifts. Also R commutes with C. So the sets RY_i are minimal and satisfy the same relations as the Y_i. Let β′, β₂′, c′, κ′ be the objects that belong to them. The identity gives β′(Ry) = β(y) and e′(Ry) = S^{−(y₀−1)}R e(y), where e′ is e for the sets RY_i. It gives also β₂′(Rx) = β₂(x) for x ∈ Y₂. So c′(Ry) = c(y) + y₀ − 1. Add this for y and for Cy:

  κ′ = c′(CRy) + c′(Ry) + β′(Ry) = c(Cy) + c(y) + (3 − y₀) + y₀ − 2 + β(y) = κ + 1.

If RY₃ = Y₃, then RY₂ = Y₂ and RY₁ = Y₁ by taking derivatives. The selectors are determined by the sets, so β′ = β, β₂′ = β₂, c′ = c and κ′ = κ. This is a contradiction. ∎

*Proof of Corollary 4.3.* Suppose that K omits a smooth word and is not morphic. By [PL, Theorem A] (II) fails. Let 𝒞 be a cycle as in Lemma 4.4. If every member is invariant under reversal, Lemma 4.4(c) contradicts Lemma 4.5. This proves the last statement.

Now let R𝓜 = 𝓜 and |𝓜| ≤ 5. R commutes with D and C. So R𝒞 is a cycle with p ≥ 3 members, and R maps free steps to free steps. If R𝒞 ≠ 𝒞, the two cycles have 2p ≥ 6 members together, which is impossible. So R𝒞 = 𝒞, and there is d with RY = Y^{(d)} for all Y ∈ 𝒞, where 0 ≤ d < p and p divides 2d. If p = 3 or p = 5, then d = 0. If p = 4 and d = 2, two steps at distance 2 are both free or both locked. This is false for the first and the third step in Lemma 4.4(c). So d = 0 in all cases, every member of 𝒞 is invariant under reversal, and Lemma 4.5 gives the contradiction. ∎

With six members the argument leaves open two cycles of length three that R exchanges, and a cycle of length six that R turns by three steps.

**Without recurrence.** The *column* of a cut s of K is the sequence (s, P(s), P²(s), …) mod 2.

**Proposition 4.6.** *Suppose that X_K has at most four minimal subsystems, that K is not morphic, and that K omits a smooth word. Then infinitely many cuts of K have the same column.*

By Corollary 4.3, K is then not recurrent. Two cuts s < s′ have the same column exactly if the word between them has even length after every number of expansions inside K. Della Corte conjectures that this never happens [DCo, Conjecture 1]. A lock as in (II) also gives equal columns, because then the column of a cut is determined by a fixed number of letters after it [PL, §3]. **So under his conjecture, at most four minimal subsystems already imply that K contains every smooth word.**

We first show that long words of a member stay in the cycle. 𝓜 is finite, and K(s, e] is the word K_{s+1}…K_e. Choose L ≥ 3 and s₀ ≥ 1 as follows.
- Different members of 𝓜 have no common word of length L.
- For a locked step Y → Y⁺ we have CY⁺ ∉ 𝓜, so CY⁺ ⊄ X_K, and some u ∈ L(CY⁺) is not in L(X_K). By minimality every word of L(CY⁺) of length at least L contains u, if L is large.
- Each of these finitely many words u occurs only finitely often in K, since otherwise a centred limit would put it into L(X_K). No u starts at a cut ≥ s₀.

**Lemma 4.7 (stays).** *Let Y ∈ 𝓜, s ≥ s₀, e − s ≥ L and w = K(s, e] ∈ L(Y). Then K(Pⁿ(s), Pⁿ(e)] ∈ L(Y^{(n)}) for all n ≥ 0. If the step Y → Y⁺ is locked, the parity of s is determined by w and Y.*

*Proof.* We have K(P(s), P(e)] = E_a(w) with a = 1 + (s mod 2). One of E₁(w), E₂(w) lies in L(Y⁺), so each of them lies in L(Y⁺) or in L(CY⁺). Let the step be locked. A word of L(CY⁺) of length at least L contains a word u ∉ L(X_K). So no word of this length lies in both L(Y⁺) and L(CY⁺), and exactly one of E₁(w), E₂(w) lies in L(Y⁺). Also E_a(w) starts at P(s) ≥ s ≥ s₀, so it contains no u. So it is the one in L(Y⁺), and this determines a. The new word has length at least L and starts at a cut ≥ s₀. Repeat. ∎

*Every long factor of K contains such words.* There is G such that every factor of K of length G contains a word of length L of some L(Y), Y ∈ 𝓜. Otherwise a limit gives a point of X_K without such words. Its orbit closure contains a minimal subsystem, a contradiction.

*Proof of Proposition 4.6.* *Masks.* We show: if A ≠ B are members, then for every n at least one of the steps A^{(n)} → A^{(n+1)} and B^{(n)} → B^{(n+1)} is locked. By Lemma 4.4 there is a cycle 𝒞 with p ∈ {3, 4} members that contains a free step followed by two locked ones.
- If p = 3, 𝒞 has one free step. If there is a fourth member Z, then DZ = Z. Its step is locked, since otherwise {Z} would be a cycle without a locked step, against Lemma 4.4(a).
- If p = 4, the pattern is free, locked, locked, and an unknown fourth step. By Lemma 4.4(b) with d = 2, two steps at distance 2 are locked. So the fourth step is locked.

So 𝓜 has exactly one free step. As A^{(n)} ≠ B^{(n)}, the claim follows.

*A word that repeats.* Mark the cuts s ≥ s₀ at which a word of length L of some member starts, and label them by this member; the label is unique. By the choice of G, consecutive marked cuts have bounded distance. Every label occurs infinitely often, since every word of X_K does. So infinitely often two consecutive labels are different. By the pigeonhole principle there is one word W that occurs at infinitely many cuts ≥ s₀, begins with a word of length L of L(A) and ends with a word of length L of L(B), with fixed A ≠ B.

*One column.* Let W occur at the cuts s, s′ ≥ s₀. We show by induction on n that for 0 ≤ j ≤ |W|

  Pⁿ(s + j) − Pⁿ(s) = Pⁿ(s′ + j) − Pⁿ(s′), K(Pⁿ(s), Pⁿ(s + |W|)] = K(Pⁿ(s′), Pⁿ(s′ + |W|)], (4.1)

and that Pⁿ(s) ≡ Pⁿ(s′) mod 2. For n = 0 (4.1) is clear. Let (4.1) hold for n. By Lemma 4.7 the images of the first and of the last L letters of W are words of L(A^{(n)}) and L(B^{(n)}), of length at least L. One of the two steps is locked. So the parity of the starting cut of that image is determined by the image, and it is the same for s and s′. By (4.1) this image starts equally far from Pⁿ(s) and from Pⁿ(s′). Hence Pⁿ(s) ≡ Pⁿ(s′). So the two equal words are expanded with the same first letter, and (4.1) holds for n + 1. All late occurrences of W therefore have the same column. ∎

`code/reflection.py`, run by `check.sh`, tests the identities in the proof of Lemma 4.5 on random finite rows. This is not used in the proof.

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

On row 15 the program also checks its minimal-word shortcut against an exhaustive scan over all pairs. So K has factors of rank at least 5. [Not in the refereed version: by Lemma 2.1, a missing key of depth h would need 5 ≤ 2^h − 2, so every typed key of depth at most 2 occurs in K. The rank of K's factors keeps growing on the rows computed, so finite prefixes do not suggest a missing key; they also cannot exclude one. Version 3: §7.5 quotes a larger computation, which finds every typed key (2; b) of depth 26.]

## 7. What a missing word would cost in complexity

*[New in version 3; not in the refereed versions 1 and 2. Refereed separately: the proofs by independent readers, the text by a blind referee.]*

Nobody knows whether any smooth word is missing from K. This section describes what a missing word would do to the number of factors of K. The answer is conditional in general, and unconditional only for missing words of small height. Logarithms are natural.

### 7.1 Statements

Let p_K(n) be the number of factors of K of length n, and p(n) the number of all smooth words of length n. Put

  ρ = log 3/log(3/2) = 2.70951…, σ = ρ − 1 = log 2/log(3/2) = 1.70951…, so (3/2)^{−σ} = ½.

Cassaigne and Henry prove p(n) ≥ c·n^ρ with c > 0 [CH, Theorem 1.31] and conjecture, following Dekking, that p(n) = Θ(n^ρ) [CH, Conjecture 1.19]. If every smooth word occurs in K, then p_K = p.

*Height.* By Lemma 0.2 and Lemma 0.1 every smooth word u is a factor of a tile word W_h(2; b). The *height* h(u) is the least h ≥ 1 for which this happens for some b ∈ {0,1}^h, and b(u) is such a string b for h = h(u).

We say that K *loses a power* if there is an ε > 0 with

  p_K(n) ≤ n^{ρ−ε} for all large n. (L)

Then the share of the smooth words of length n that occur in K (each word counted once) is at most C·n^{−ε}, so it tends to 0. Let ℓ₋(n) and ℓ₊(n) be the least and the largest length of W_n(2; b), b ∈ {0,1}ⁿ, and let λ₋, λ₊ be the limits of ℓ₋(n)^{1/n} and ℓ₊(n)^{1/n} [DZ, Theorem 11(a)].

**Theorem 7.1.** Suppose K omits a smooth word u. In each of the following cases K loses a power.

- (a) h(u) ≤ 32. *(Computer-assisted, see §7.5.)*
- (b) The frequency of the letter 2 converges uniformly over the factors of K: for some number f, the largest value of ||w|₂/n − f| over the factors w of K of length n tends to 0. (|w|₂ is the number of 2s in w.)
- (c) p(n) = O(n^ρ), that is, the conjecture on the number of smooth words holds.
- (d) λ₋ = λ₊: the shortest and the longest n-fold expansions of a 2 grow at the same exponential rate.

The number ε depends on u. None of (b), (c), (d) is known to hold. Case (a) is not known to be empty, but it is narrow: by a computation every smooth word of height at most 26 occurs in K (§7.5), so (a) concerns heights 27 to 32 only.

**Theorem 7.2 (what a missing word without this cost needs).** Suppose K omits a smooth word u of height h and does not lose a power. Then there are arbitrarily long words w such that w and its complement w̄ are both factors of K and

  | |w|₂/|w| − ½ | > (3/8)·2^{−h/2}.

So a word can be missing without a loss of a power only if K keeps, at arbitrarily large lengths, a fixed imbalance between the two letters. By Theorem 7.1 it also needs p(n)/n^ρ to be unbounded and λ₋ < λ₊.

**Corollary 7.3.** Suppose limsup log p_K(n)/log n ≥ ρ. Then K contains every smooth word of height at most 32 (computer-assisted). If moreover (b), (c) or (d) holds, K contains every smooth word. Conversely, if K contains every smooth word, then limsup log p_K(n)/log n ≥ ρ.

*Proof.* The hypothesis says that (L) fails for every ε > 0. The converse is p_K = p ≥ c·n^ρ. ∎

*What this does not say.* No lower bound of the kind needed in Corollary 7.3 is known, so nothing is decided about Dekking's conjecture. In (b) uniform convergence is a hypothesis, so nothing follows about the density of 2s in K.

**Credits.**
- *Loss of mass from a missing key.* That a missing key costs an exponential factor is Theorem 1 of [DC]: if K misses a key of depth h, then the keys of depth n that occur in any one row of K have total tile length at most 2·3ⁿ(1−q)^{⌊n/(h+1)⌋}, with q > 0 the same for all rows. (The proof there gives the same bound for all rows together.) There lengths are added, and no bound on their distortion is needed. Lemma 7.5(a) below uses the same idea, that every tile contains a forbidden continuation. Under equal rates this idea gives (d), by counting strings instead of adding lengths. For the minimal residue of the hull, an exponent below ρ under (d) is [DZ, Theorem 29(e)]. The new point in (a), (b) and Theorem 7.2 is that tiles may differ in length: the loss survives as long as the imbalance is small compared with 2^{−h/2}.
- *Omission under uniform recurrence.* If K is uniformly recurrent and omits a smooth word, it is linearly recurrent and morphic [CH, Theorem 1.40(ii)]. No recurrence is assumed here.
- *Descent.* The descent to a binary tree is that of Weakley and of Cassaigne and Henry for bispecial words [CH, §3]; we use it for right-special words, inside the language of K.
- *Quadratic effect.* That averaging over complementary pairs leaves only the square of the imbalance was used by Correia [Co] (preprint, not peer reviewed) for an upper bound on p(n).
- We did not find Theorems 7.1 and 7.2 in the literature.

**Laws.** All statements are about counting words or about worst cases. The proof of Proposition 7.6 uses an auxiliary random walk on a tree; inequality (7.3) turns it back into a bound for a sum over words. The sums in §7.6 run over all 2^m colour strings with equal weight (fair colours), and are used as sums. No law on the cuts, sites or ancestors of K occurs.

### 7.2 From factors of K to a binary tree

For q ∈ {1, 2} and a nonempty word w let J_q(w) = c₀·E_a(w)·q, where a is chosen so that the last run of E_a(w) has the letter 3 − q, and c₀ = 3 − a. Put J_q(ε) = (3−q)q. A *record* is a word p = p₁…p_k over {1, 2}, k ≥ 0; put

  M(p) = J_{p₁}(J_{p₂}(… J_{p_k}(ε))), M(ε) = ε, N(p) = ΣM(p) + 6,

where Σ is the sum of letters. New letters are added on the left, and 1p, 2p are the *children* of p. In J_q(w) every run of E_a(w) is bounded by the opposite letter on both sides, so these runs are complete, and D(M(qp)) = M(p).

*J_q takes suffixes to suffixes:* if w is a suffix of w′, then E(w) is a suffix of E(w′), since both end with a run of 3−q, and the letter of J_q(w′) before it is the opposite of the first letter of E(w), whether it is a pad or belongs to an earlier run. For w = ε note that J_q(w′) ends with (3−q)q. Hence M(p₁…p_j) is a suffix of M(p₁…p_k) for j ≤ k.

Let 𝓡 be the set of records p for which M(p) is a factor of K, and 𝓡_k its records of length k.

**Lemma 7.4.** (a) 𝓡 is closed under deleting first letters and under deleting last letters.
(b) p_K(n+1) − p_K(n) ≤ 4·#{p ∈ 𝓡 : |M(p)| < n} for n ≥ 1.
(c) If Σ_{p∈𝓡} N(p)^{−s} < ∞ for some s > 0, then p_K(n) ≤ C·n^{1+s} for all n ≥ 1.

*Proof.* (a) Let qp ∈ 𝓡 with p ≠ ε. The letters of M(p) are the lengths of consecutive complete runs of K (the first run of K has length K₁ and is complete too). The run-length sequence of K is K, so M(p) is a factor of K. For last letters use the suffix property.

(b) Every factor of K can be extended to the right inside K, so the left side is the number of *right-special* words v of length n: v1 and v2 are factors of K. Let v be right special, not constant, with last letter q. Runs of K have length at most 2, and vq is a factor, so the last visible run of v is the single letter q. In vq̄, q̄ = 3−q, it is a complete run of length 1, in vq a complete run of length 2. Let v′ be the word of the lengths of the other visible runs of v, without the first one if its visible length is 1. These runs are complete, so v′1 and v′2 are factors of K. Moreover |v′| < |v|, and

  v = J_q(v′) if the first run was left out, and v is J_q(v′) without its first letter otherwise. (7.1)

If v′ ≠ ε it is right special again. Repeat until a word t is constant or t′ = ε. A constant right-special word is 1 or 2, since 111 and 222 are not factors, and t′ = ε means t ∈ {12, 21}. So t is one of 1, 2, 12, 21. Let p = p₁…p_k be the letters q removed, the first one first.

*M(p) is a proper suffix of v.* This holds for t, with ε. Let w be a proper suffix of v′ and x the letter of v′ before it. The run of v described by x ends with the opposite of the first letter of E(w), or with q̄ if w = ε. So J_q(w) is a suffix of v. It is proper: if x is the first letter of v′ and the first run of v was kept, that run shows two letters; in the other cases an earlier run of v is visible.

So M(p) is a factor of K, p ∈ 𝓡 and |M(p)| < n. By (7.1) and the suffix property, v is a suffix of J_{p₁}(…J_{p_k}(t)), so v is determined by p, t and n. There are four choices of t.

(c) If |M(p)| < n, then N(p) ≤ 2|M(p)| + 6 < 2n + 6. So the number in (b) is at most (2n+6)^s·Σ_𝓡N^{−s}. Sum over n. ∎

**Lemma 7.5.** (a) Let u be a smooth word that K omits, h = h(u). For every p ∈ 𝓡, p ≠ ε, there is b ∈ {1,2}^h with bp ∉ 𝓡.
(b) For every record p, N(1p) + N(2p) = 3N(p) and 4/3 ≤ N(cp)/N(p) ≤ 5/3 for c = 1, 2. So the two values are (3/2)N(p)(1 ∓ η(p)) with |η(p)| ≤ 1/9. If M(cp) contains (½+δ)|M(cp)| letters 2, then |η(p)| ≤ (2/3)|δ|.

*Proof.* (a) M(p) contains a letter 2; fix one. When a letter c is added to p, this 2 expands to a run whose letter is a bijective function of c, because runs alternate, and whose place is then known. When a further letter is added, this block expands to E_a(block), where a is again a bijective function of the new letter, given the earlier ones. After h steps the block is W_h(2; b′), and the map from the added letters to b′ is triangular and bijective. Choose the letters so that b′ = b(u). Then M(bp) contains u.

(b) M(1p) and M(2p) are complementary words of the same length m = ΣM(p) + 2. So the sum of all their letters is 3m; adding 12 gives 3N(p), as N(p) = m + 4. Let s be the number of 2s in M(cp). Then N(cp) = m + s + 6. Since M(cp) does not contain 111, s ≥ (m−2)/3, so N(cp) ≥ (4/3)(m+4). The upper bound follows from the sum. Finally |η(p)| = |N(2p) − N(1p)|/(3N(p)) = |2s − m|/(3(m+4)) ≤ (2/3)|δ|. ∎

### 7.3 The criterion

For 0 ≤ x < 1 put G(x) = ½[(1+x)^{−σ} + (1−x)^{−σ}]. This is an increasing function with G(0) = 1 and G(x) − 1 = (σ(σ+1)/2)x² + O(x⁴), σ(σ+1)/2 = 2.316….

**Proposition 7.6.** Let 𝓣 be a set of records closed under deleting first letters, h ≥ 1, 0 ≤ J ≤ h, 0 ≤ η₀ < 1 and 0 ≤ η₁ ≤ 1/9, with η₀ = η₁ if J > 0. Suppose that for all p ∈ 𝓣 with |p| ≥ k₀:

- (i) for each a ∈ {1,2}^J there is a string b_a of h letters, of which the J letters added first are a, such that b_a p ∉ 𝓣;
- (ii) |η(p)| ≤ η₀ if both children of p are in 𝓣, and |η(p)| ≤ η₁ if exactly one is.

Put e = 1 − ½(1−η₁)^{−σ}, π = ½(1+η₀)^{−σ}/G(η₀) and

  T = (2 + J·2^{J−h})/(2^J·e·π^{h−1}). (7.2)

If (G(η₀) − 1)·T < 1, then there are C and ϑ < 1 with Σ_{p∈𝓣, |p|=k} N(p)^{−σ} ≤ Cϑ^k for all k ≥ k₀, and Σ_{p∈𝓣} N(p)^{−s} < ∞ for some s < σ.

For J = 0, (i) asks for one string, and T = 2/(e·π^{h−1}).

*Proof.* Note 0 < e ≤ ½ and π ≤ ½. For a child cp of p put w_c = (N(cp)/N(p))^{−σ} = ½(1 ∓ η(p))^{−σ}. So w₁ + w₂ = G(η(p)) ≥ 1.

*The walk.* Start at p⁰ ∈ 𝓣 with |p⁰| ≥ k₀. At a vertex p with both children in 𝓣 (a *fork*), go to cp with probability w_c/G(η(p)). At a vertex with exactly one child cp in 𝓣, go to it with probability w_c ≤ 1 − e, and otherwise *exit* along the other letter. At a vertex with no child in 𝓣, exit along a fair letter. After the exit use independent fair letters for ever. Let τ ≥ 1 be the step of the exit. Multiplying the step weights gives, for k ≥ 0,

  Σ N(p)^{−σ} ≤ N(p⁰)^{−σ}·G(η₀)^k·Pr(τ > k), (7.3)

where the sum is over the descendants p ∈ 𝓣 of p⁰, k generations below it. Indeed each such p is reached inside 𝓣, a weight at a fork is the probability times G(η(p)) ≤ G(η₀), and at the other vertices weight and probability agree.

*The exit is fast: E τ ≤ T from every starting vertex.* Let p^j be the vertex after j steps. On {τ > j} we define an event A_j about the letters of steps j+1, …, j+h.

Case J > 0. A_j is the event that these letters spell b_a for some a, where b_a belongs to p^j. Follow one b_a. Since b_a p^j ∉ 𝓣 and 𝓣 is closed under deleting first letters, the path leaves 𝓣 at some step. Before it every step has probability at least π: at a fork by the definition of π, and at a vertex with one child in 𝓣 because w_c ≥ ½(1+η₀)^{−σ} ≥ π (here η₁ = η₀ is used). The exit step has probability at least e, and the later letters are fair, with ½ ≥ π. The strings b_a are different, so the events are disjoint and Pr(A_j | first j steps) ≥ 2^J·e·π^{h−1} on {τ > j}.

Case J = 0. Follow b up to the first vertex that has a child outside 𝓣; it is reached after i ≤ h−1 steps. Let b* agree with b on these i steps, then take a letter that leads outside 𝓣, then h−1−i letters 1. A_j is the event that the letters spell b*. All vertices before the exit are forks, so again Pr(A_j | first j steps) ≥ e·π^{h−1} on {τ > j}.

If A_j holds and τ > j, then j < τ ≤ j+h. Let τ = j + n, 1 ≤ n ≤ h. Given the path up to its step τ, the strings that are still possible agree with n known letters, and strings for different a differ in the first J letters. So at most max(1, 2^{J−n}) of them are left, and each prescribes h−n later letters, which are fair. The conditional probability is at most max(1, 2^{J−n})·2^{−(h−n)}. This is 2^{J−h} for n ≤ J, and the terms with n > J add up to at most 2. Hence

  2^J·e·π^{h−1}·Σ_{j≥0} Pr(τ > j) ≤ Σ_{j≥0} Pr(τ > j, A_j) ≤ 2 + J·2^{J−h}, (7.4)

that is, E τ ≤ T.

*Exponential moment.* For m ≥ 1, C(τ, m) = Σ_{0≤j<τ} C(τ−j−1, m−1) (binomial coefficients), and on {τ > j} the number τ − j is the exit time of the walk started at p^j. By induction on m, E C(τ, m) ≤ T^m from every starting vertex. So E(1+θ)^τ = Σ_m θ^m E C(τ, m) ≤ 1/(1−θT) if 0 < θT < 1. Choose θ > G(η₀) − 1 with θT < 1. By (7.3) and Markov's inequality the sum over the descendants of p⁰ is at most N(p⁰)^{−σ}·(G(η₀)/(1+θ))^k/(1−θT). There are finitely many p⁰ of length k₀. This is the first claim, with ϑ = G(η₀)/(1+θ).

As N(p) ≤ 6(5/3)^{|p|}, for s < σ the sum of N(p)^{−s} over |p| = k is at most C′ϑ^k(5/3)^{(σ−s)k}. For s close to σ this is summable over k. ∎

**Lemma 7.7.** For J = 0, η₁ = 1/9 and η₀ = 2^{−h/2}/4 the condition (G(η₀) − 1)·T < 1 holds for every h ≥ 1.

*Proof.* e = 1 − ½(9/8)^σ > 0.388. As η₀ < 0.177, the series of G gives G(η₀) − 1 ≤ 2.5η₀² = (2.5/16)·2^{−h}. Next, π^{−(h−1)} = 2^{h−1}((1+η₀)^σG(η₀))^{h−1} ≤ 2^{h−1}·exp((h−1)(1.71η₀ + 2.5η₀²)). Since (h−1)2^{−h/2} ≤ 3/4 and (h−1)2^{−h} ≤ 1/4 for all integers h ≥ 1, the exponential is at most e^{0.37} < 1.45. So the product is at most (2.5/16)·½·(2/0.388)·1.45 < 0.6. ∎

### 7.4 Proof of Theorem 7.2 and of Theorem 7.1(b)

*Theorem 7.2.* If K does not lose a power, then Σ_{p∈𝓡}N(p)^{−s} = ∞ for every s < σ, by Lemma 7.4(c). Let k₀ ≥ 1. The set 𝓡 satisfies (i) with J = 0, by Lemma 7.5(a), and |η(p)| ≤ 1/9 always. So by Proposition 7.6 and Lemma 7.7 there must be a fork p ∈ 𝓡 with |p| ≥ k₀ and |η(p)| > 2^{−h/2}/4. The words M(1p) and M(2p) are complementary factors of K, of length N(p) − 4 ≥ 6(4/3)^{k₀} − 4, and by Lemma 7.5(b) their imbalance satisfies |δ| ≥ (3/2)|η(p)| > (3/8)·2^{−h/2}. ∎

*Theorem 7.1(b).* Suppose K does not lose a power, and take the words w of Theorem 7.2. The frequencies of 2 in w and in w̄ are x and 1 − x. Both tend to f as |w| → ∞, so x → ½. This contradicts Theorem 7.2. ∎

### 7.5 Proof of Theorem 7.1(a)

**Three computer-assisted inputs.**

- **(K26)** *Every typed key (2; b) of depth 26 occurs in K.* So every tile word W₂₆(2; b) is a factor of K, and the same holds at every smaller depth. A smooth word that K omits therefore has height at least 27. The program `code/keys.c` finds all 2²⁶ keys; the last new one appears at cut 2,329,670,373. Two other programs of ours, not included here, agree. One finds the same keys and the same last cut. The other finds all 2²⁷ phase strings of depth 27 at cuts M ≤ 4·10⁹. This is the same statement, because if M has the phases b₁…b₂₇, then the cut P(M) has the typed key (1+b₁; b₂…b₂₇).
- **(Block)** *For every factor w of K, | |w|₂ − ½|w| | ≤ 0.000075·|w| + O(1).* This is [BD, Lemma 3], which rests on the certificate of our density bound. The similar bound of [CH, Proposition 5.1] for all long smooth words, which quotes computations of Rao and Nilsson, would do as well.
- **(Cover)** *Let J = 6. There is a length L such that every smooth word of length at least L, read from any entering phase in {0,1}^J (the J phases at its left end; they change from letter to letter by the crossing rule of §1), contains a letter 2 with typed key (2; s), for every s ∈ {0,1}^J.* The search in `code/cover.c` ends, with L = 25,084. A plain letter-by-letter search by another program, not included here, also ends for J = 6. It asks for all keys (1; s) as well, and its longest exception has 2,371 letters. So the case J = 6 rests on two programs. The input is stated for all smooth words, not only for factors of K.

*Proof of (a).* Let K omit u, h = h(u) ≤ 32. By (K26), h ≥ 27. We apply Proposition 7.6 to 𝓣 = 𝓡 with J = 6.

*Hypothesis (i).* Let p ∈ 𝓡 be so long that |M(p)| ≥ L. When J letters a are added to p, the colours with which M(p) is expanded, at its left end, are a bijective function of a (as in the proof of Lemma 7.5(a)): as a runs over {1,2}^J, the entering phase of M(p) runs over {0,1}^J. By (Cover), for each a some letter 2 of M(p) has as its J phases the first J letters of b(u). Its block after J steps is W_J(2; ·) with these colours. Choose the other h − J letters so that the block continues to W_h(2; b(u)), as in Lemma 7.5(a). This gives the string b_a, and M(b_a p) contains u.

*Hypothesis (ii).* If p has a child in 𝓡, one of the complementary words M(1p), M(2p) is a factor of K. By (Block) and Lemma 7.5(b), |η(p)| ≤ (2/3)·0.00008 =: η₀ = η₁ if |p| is large.

*The number.* G(η₀) − 1 < 6.6·10⁻⁹, e and π are close to ½, and T is about 2^{h−J+1}. For J = 6 the product (G(η₀) − 1)·T is less than 0.89 at h = 32 and smaller for 27 ≤ h < 32 (`code/check.py`, with 60 digits). Proposition 7.6 and Lemma 7.4(c) give (L). ∎

*Remark (where the limit 32 comes from).* With J = 0, that is with one forbidden string below each vertex, the criterion holds only for h ≤ 26, where (K26) leaves nothing to prove. Each further unit of J gains one unit of height. With J = 7 the same search also ends (`long.sh`; this case rests on one program), and heights up to 33 are covered. In general the criterion holds with J = h − 26 for every h from 27 to 1000 (`code/check.py`). So for a missing word of such a height h, K loses a power if every long smooth word meets every typed key (2; s) of depth h − 26 from every entering phase. We do not know whether this is true for all depths.

### 7.6 Proof of Theorem 7.1(c)

Let S_m = Σ_{b∈{0,1}^m} |W_m(2; b)|^{−σ}. By [OA, Theorem 4], for the alphabet {1, 2}, p(n) = Θ(n^ρ) holds if and only if S_m ≤ S for all m ≥ 1 and some S. As p(n) ≥ c·n^ρ always, (c) gives this. For a record p put T_m(p) = Σ_{|b|=m} N(bp)^{−σ}.

*Upper bound.* Let p ≠ ε and let s be the number of 2s in M(p), ℓ = |M(p)|. Then s ≥ N(p)/16: for ℓ ≤ 5 use s ≥ 1 and N(p) ≤ 2ℓ + 6 ≤ 16; for ℓ ≥ 5 use s ≥ (ℓ−2)/3 and that (ℓ−2)/(3(2ℓ+6)) increases with ℓ and equals 1/16 at ℓ = 5. By the bijection in the proof of Lemma 7.5(a), as b runs over {1,2}^m the block of each of these 2s in M(bp) runs once over all W_m(2; ·). Let L_i(b) be the lengths of the s blocks. Then N(bp) ≥ Σ_iL_i(b), and by convexity of x^{−σ}

  T_m(p) ≤ s^{−σ−1}Σ_iΣ_b L_i(b)^{−σ} = s^{−σ}S_m ≤ 16^σ·S·N(p)^{−σ}. (7.5)

*Lower bound.* Since w₁ + w₂ = G ≥ 1 at every vertex, T_m(p) ≥ N(p)^{−σ} for all p and m.

*Conclusion.* Let K omit u, h = h(u), and for p ∈ 𝓡, p ≠ ε, let b(p) be the string of Lemma 7.5(a). As N(b(p)p) ≤ 2^hN(p), the two bounds give T_m(b(p)p) ≥ 2^{−hσ}N(p)^{−σ} ≥ κ·T_{m+h}(p) with κ = 2^{−hσ}16^{−σ}/S > 0. Fix n and let A_k = Σ_{p∈𝓡_k}T_{n−k}(p), 1 ≤ k ≤ n. Since T_{n−k}(p) = Σ_{|b|=h}T_{n−k−h}(bp) and b(p)p ∉ 𝓡, we get A_{k+h} ≤ (1−κ)A_k, and in the same way A_{k+1} ≤ A_k. So

  Σ_{p∈𝓡_n}N(p)^{−σ} = A_n ≤ (1−κ)^{⌊(n−1)/h⌋}A₁,

and A₁ is bounded in n by (7.5). This is exponential decay in n. As at the end of the proof of Proposition 7.6, Σ_𝓡N^{−s} < ∞ for some s < σ. Lemma 7.4(c) gives (L). ∎

### 7.7 Proof of Theorem 7.1(d)

If λ₋ = λ₊, both are 3/2 [DZ, Theorem 11(b)]. By Lemma 7.5(a) and Lemma 7.4(a), |𝓡_{k+h}| ≤ (2^h − 1)|𝓡_k| for k ≥ 1. So |𝓡_k| ≤ Cγ^k with γ = (2^h − 1)^{1/h} < 2. For |p| = k ≥ 1, M(p) contains the (k−1)-fold expansion of the letter 2 of M(p_k), so N(p) ≥ ℓ₋(k−1). For every a < 3/2 this is at least c_a·a^k with c_a > 0. As (3/2)^σ = 2 > γ, we can choose a < 3/2 and s < σ with a^s > γ. Then Σ_𝓡N^{−s} ≤ C_a·Σ_k(γ/a^s)^k < ∞, and Lemma 7.4(c) gives (L). ∎

### 7.8 Computations for this section

`check.sh` runs `code/cover.c` for J = 4 (letter by letter), J = 5 and J = 6, and `code/check.py`. The latter evaluates the criterion and tests Lemmas 7.4 and 7.5, hypothesis (i) and the bound E τ ≤ T on small cases; these tests are not used in proofs. `long.sh` runs the case J = 7 and `code/keys.c`.

## 8. Reversal and coinvariants

*[New in version 6. See the status for who has read what.]*

This section attaches a finite or infinite number d₂ to a subsystem of the hull and shows what reversal says about its parity. **Everything about K is conditional**: that K omits a smooth word, that K is recurrent, and that K is not morphic are all open, and no case is excluded here. There is no hypothesis on the number of minimal subsystems. All statements are exact; no probability is used.

### 8.1 Statements

*Reversal.* R₀ is the reflection about the site 0, (R₀x)_i = x_{−i}, and R₁ = SR₀ is the reflection about the cut before the site 0, (R₁x)_i = x_{−1−i}. So S = R₁R₀. (R₀ is the map R of Section 4.)

*Coinvariants.* For a subshift Y let C(Y) be the space of continuous functions Y → F₂, that is, of functions that read a finite window, and

  H₂(Y) = C(Y)/{u + u∘S : u ∈ C(Y)}, d₂(Y) = dim H₂(Y) ≤ ∞.

[f] is the class of f, and [1] the class of the constant 1. [1] = 0 means that Y has a continuous lock: 1 = u + u∘S says that u changes at every step. Let R₀Y = Y. Since R₀S = S^{−1}R₀, both reflections act on H₂(Y), and in the same way. Call this involution J, and put N = 1 + J. Then N² = 0, so im N ⊆ ker N. Let F_i be the set of points of Y fixed by R_i, and f = |F₀| + |F₁| ≤ ∞ the number of *reflected points*.

**Theorem 8.1 (formula).** *Let Y be a subshift with R₀Y = Y on which every continuous shift-invariant function is constant. Then*

  dim(ker N/im N) = 1 if f = 0, and = f − 1 if f ≥ 1.

*So, if d₂(Y) is finite, it is odd for f = 0, and d₂(Y) ≡ f − 1 (mod 2) for f ≥ 1. If f = 0 and Y has no continuous lock, then d₂(Y) ≥ 3.*

The hypothesis holds if Y is minimal, and also for the hull of a recurrent K.

**Theorem 8.2 (the hull).** *Let K be recurrent. Then R₀X_K = X_K, and on H₂(X_K)*

  dim(ker N/im N) = 0 if K omits a smooth word, and = 3 if K contains every smooth word.

*So if K is recurrent and omits a smooth word, d₂(X_K) = 2·rank N is even or infinite; it is at least 2 if K is not morphic.*

**Theorem 8.3 (minimal subsystems).** *Suppose that K omits a smooth word and is not morphic, and let M ∈ 𝓜 with R₀M = M.*
- *(a) d₂(M) is odd or infinite, and at least 3 if M has no continuous lock.*
- *(b) If A ∈ 𝓜 with CA = A and R₀A = A, then d₂(DA) is infinite or odd and at least 3, and d₂(A) = 2d₂(DA) − 1 ≥ 5.*
- *(c) If K is recurrent, then d₂(X_K) ≥ d₂(M) + 1. With A as in (b), d₂(X_K) ≥ 6.*

If K is recurrent, reversal permutes 𝓜, but it need not fix a member. So R₀A = A is a real hypothesis in (b). It holds if K is recurrent and 𝓜 has exactly one member with CA = A.

**Bounds by the number of columns.** Let b_h be the number of strings φ of h digits such that both φ0 and φ1 begin the columns of infinitely many cuts of K. This is the difference v(h+1) − v(h) of our note [SCG], where v(h) counts the strings of h digits that begin the columns of infinitely many cuts. Put c₀ = liminf b_h ≤ ∞. Whether c₀ is finite is open; a finite c₀ is not expected: all 2^h strings occur for h ≤ 23 [PL, §6].

**Proposition 8.4.** *Let Z be the set of all y ∈ X_K such that both expansions E₁(y), E₂(y) lie in X_K. Then d₂(M) ≤ c₀ for every nonempty closed shift-invariant M ⊆ Z. In particular d₂(DA) ≤ c₀ for every A ∈ 𝓜 with CA = A.*

**Corollary 8.5.** *Suppose that K omits a smooth word and that c₀ is finite. Let Y₀, Y₁, …, Y_m ∈ 𝓜 with DY_j = Y_{j−1}, and let k ≥ 1 of the indices j = 1, …, m satisfy CY_j = Y_j. If Y_j is invariant under reversal for the first of these k indices, then k ≤ log₂(c₀ − 1).*

**What this is good for, and what not.** Theorem 8.2 can be read as a criterion: a recurrent K contains every smooth word if and only if ker N ≠ im N on H₂(X_K). But the proof shows that this is the known criterion "the exchanged prefixes of K are factors of K" in other words. So it is no new way to Dekking's conjecture. Theorems 8.2 and 8.3 together say that, for a recurrent K that is not morphic and omits a word, the hull has an even or infinite d₂ and all its reversal-invariant minimal members have odd or infinite ones. This is a restriction on a hypothetical object. It is not a contradiction.

**Credits.** The relation in Theorem 8.1 is close to a theorem of Ortega and Scarparo [OS, Theorem 3.6(iii)]: for a minimal action of ℤ ⋊ ℤ₂ on a Cantor set that is not free, with ℤ generated by ϕ and ℤ₂ by σ, the homology groups H_{2n−1}(ℤ ⋊ ℤ₂, C(X, ℤ)), n ≥ 1, are isomorphic to C(Fix σ ⊔ Fix ϕσ, ℤ₂). Their proof uses an exact sequence for free products [OS, Theorem 3.1] and the computation for one involution [OS, Lemma 3.3]; the latter is step 2 in the case f ≥ 1 below. We claim no novelty for Theorem 8.1. We did not find the statement on ker N/im N itself there; the direct proof is given because it is short and does not need minimality. That a recurrent K has a language closed under reversal is [DCo, Theorem 3]. That exchange invariance of the language gives every smooth word is Dekking's [De]. The two-sided sequence z_K is studied in [DZ, §§10, 13]. We found no earlier use of coinvariants for K; the search was short.

### 8.2 Proof of Theorem 8.1

V_i is the space of all v ∈ C(Y) with v∘R_i = v. A *norm* for R_i is a function g + g∘R_i. For every u, since S = R₁R₀,

  u + u∘S = (u + u∘R₁) + (u∘R₁ + u∘R₁∘R₀).  (8.1)

So every coboundary is a norm for R₁ plus a norm for R₀. Norms for R₀ and R₁ both have classes in im N, and each element of im N is the class of a norm for R₀, and also of one for R₁. If h ∈ V₀ ∩ V₁, then h is shift-invariant, so constant.

*An observation on ker N.* Let N[g] = 0, so g + g∘R₀ = u + u∘S for some u. In (8.1) the left side and the last bracket are invariant under R₀. So u + u∘R₁ is invariant under R₀ and R₁, and is a constant c. Hence

  (g + u∘R₁) + (g + u∘R₁)∘R₀ = c, u∘R₁ + (u∘R₁)∘R₁ = c.  (8.2)

For the first equation add u∘R₁ + u∘R₁∘R₀ to both sides of g + g∘R₀ = u + u∘S and use (8.1).

**The case f = 0.** *Selectors.* R_i has no fixed point. So each point has a clopen neighbourhood U with U ∩ R_iU = ∅. Finitely many U_1, …, U_n have the property that the sets U_j ∪ R_iU_j cover Y. For x ∈ Y take the first j with x ∈ U_j ∪ R_iU_j and put s(x) = 1 if x ∈ U_j, and s(x) = 0 otherwise. Then s is continuous and s∘R_i = s + 1. Let a be such a selector for R₀, and b one for R₁.

If v ∈ V₀, then v = av + (av)∘R₀ is a norm. The same holds for V₁ with b. So the classes of V₀ and of V₁ lie in im N.

N[a] = N[b] = [1], so [a + b] ∈ ker N. Suppose [a + b] ∈ im N. Then a + b is a norm plus a coboundary, so by (8.1) a + b = v₀ + v₁ with v_i ∈ V_i. The function a + v₀ = b + v₁ changes by 1 under R₀ and under R₁. So it is shift-invariant, hence constant, a contradiction. So [a + b] ∉ im N.

Conversely let N[g] = 0. By (8.2) g + u∘R₁ + ca ∈ V₀ and u∘R₁ + cb ∈ V₁. Add these two functions: [g] ≡ c[a + b] modulo im N. So ker N/im N has dimension 1.

**The case f ≥ 1.** *Step 1: ker N is the set of classes [p + q], p ∈ V₀, q ∈ V₁.* These classes lie in ker N. Conversely let N[g] = 0, and evaluate the first equation in (8.2) at a point of F₀, or the second at a point of F₁. This gives c = 0. So g + u∘R₁ ∈ V₀ and u∘R₁ ∈ V₁, and g is their sum.

*Step 2: h ∈ V_i is a norm for R_i if and only if h = 0 on F_i.* "Only if" is clear. If h = 0 on F_i, the support of h is clopen, invariant under R_i, and contains no fixed point. As above it has a selector s, a continuous function on the support with s∘R_i = s + 1. Then h = hs + (hs)∘R_i.

*Step 3.* Let p ∈ V₀ and q ∈ V₁. We claim that [p + q] ∈ im N if and only if there is a constant c with p = c on F₀ and q = c on F₁. Let [p + q] ∈ im N. As before p + q = p′ + q′ with a norm p′ for R₀ and a norm q′ for R₁. Then p + p′ = q + q′ lies in V₀ ∩ V₁ and is a constant c. By step 2, p = c on F₀ and q = c on F₁. Conversely, if there is such a c, then p + c and q + c are norms by step 2, and p + q is their sum.

*Step 4.* Every continuous function on F_i is the restriction of some h ∈ V_i: F_i is closed; cover it by finitely many clopen sets of Y on which the function is constant on F_i; make them disjoint, and replace each set U by U ∩ R_iU, which contains the same points of F_i.

So (p, q) ↦ [p + q] induces an isomorphism from (C(F₀) ⊕ C(F₁))/{(0, 0), (1, 1)} onto ker N/im N. (By steps 1 and 3 it is well defined, onto and injective on restrictions.) The dimension is f − 1.

*Conclusion.* If d₂(Y) < ∞, then d₂(Y) = dim ker N + rank N = 2·rank N + dim(ker N/im N). If f = 0 and Y has no continuous lock, then N[a] = [1] ≠ 0, so rank N ≥ 1 and d₂(Y) ≥ 3. ∎

### 8.3 The reflected points of the smooth sequences

Let X be the set of all two-sided sequences over {1, 2} all of whose factors are smooth. The derivative D is defined on the run starts in X, as in Section 0. X_K ⊆ X. Let

  z_K = … K₄K₃K₂.K₁K₂K₃K₄ …, (z_K)_{−j} = (z_K)_j = K_{j+1} for j ≥ 0.

Its run lengths, read from the run at the origin, are z_K again: K₁ = 1 is a run of length 1, and the runs to the right of it have the lengths K₂, K₃, …. So Dz_K = z_K and D(Cz_K) = z_K.

**Lemma 8.6.** *The points of X fixed by R₀ are z_K and Cz_K. The points of X fixed by R₁ are the two expansions of Cz_K, placed so that the run belonging to the central 2 occupies the sites −1 and 0. So X has exactly four reflected points.*

*Proof.* Let R₀x = x. The run of x that contains the site 0 is symmetric about 0. So its length is odd, hence 1. Therefore Dx, with the central run at the site 0, has the letter 1 there, and R₀Dx = Dx. Repeat this: y = Dx and all Dʲy, j ≥ 0, are fixed by R₀ and have the letter 1 at 0. This determines y. Indeed, if we know the sites −r, …, r of Dʲ⁺¹y, r ≥ 0, we know the runs of Dʲy with these numbers, since the central one consists of a 1; also the first letters of the next runs on both sides. So we know at least the sites −r − 1, …, r + 1 of Dʲy. Starting from the central 1 of Dⁿy, we get at least the sites −n, …, n of y. The sequence z_K has the same property, so y = z_K. (This is [DZ, Lemma 10.3(a)].) So x is one of the two expansions of z_K, that is, z_K or Cz_K. Both are fixed by R₀.

Let R₁x = x. Then x_{−1} = x₀, so the sites −1 and 0 form a run of length 2. So Dx, with this run at the site 0, is fixed by R₀ and has the letter 2 there. Hence Dx = Cz_K. Conversely, both expansions of Cz_K, placed as stated, are fixed by R₁. ∎

**Lemma 8.7.** *If K is recurrent, then z_K ∈ X_K.*

*Proof.* Fix n. Let the prefix K₁…K_L occur again, at a cut m₀ ≥ 1, with a large L. If K_{m₀} = 1, then K has three consecutive runs 11, 22, 11 there, because K starts with 122112, and so K contains 222. This is impossible. So K_{m₀} = 2, and m₀ is the start of a run of 1s. So m₀ = P(m₁) with m₁ ≥ 1 even, and the complete runs of the prefix show that a prefix of K occurs at m₁. Its length tends to infinity with L. Repeat this n times, and get m₀ = Pⁿ(m_n) with m_n, m_{n−1}, …, m₁ ≥ 1 all even. So the letter after each cut m_j, j < n, is a 1 and the letter before it is a 2. Going from m_{j+1} to m_j, known letters on both sides expand to known letters: if r letters to the left of m_{j+1} are known, then the r runs before m_j are known, and one more letter. The cut before the site 0 of z_K and all its images under expansion have the same colours, and Dz_K = z_K. So at least n letters on each side of m₀ in K agree with z_K. As n was arbitrary, z_K ∈ X_K (the places m₀ can be chosen arbitrarily far to the right, since prefixes of K occur infinitely often). ∎

### 8.4 Proof of Theorem 8.2

Let K be recurrent. By [DCo, Theorem 3] the set of factors of K is closed under reversal, so R₀X_K = X_K. Every factor of K occurs infinitely often, so X_K has the same factors as K. Let g be a continuous shift-invariant function on X_K. It reads windows of some length, and it has the same value on two consecutive windows of K. So it is constant on the windows of K, hence on X_K. Theorem 8.1 applies, and f is the number of the four points of Lemma 8.6 that lie in X_K. By Lemma 8.7 one of them, z_K, does.

*K contains every smooth word.* Then X_K = X and f = 4. The dimension is 3.

*K omits a smooth word.* Suppose Cz_K ∈ X_K. Then all exchanged prefixes of K are factors of K. Every factor of K lies in a prefix, so the set of factors of K is closed under exchange. Let v be a factor of X_K. It occurs infinitely often in K, and K is its own run-length sequence. So the runs of K whose lengths are the letters of v, with one letter before and one after them, form a factor of K. This is a framed expansion of v, as in the proof of Corollary 4.2. By closure under exchange K contains both. They are factors of X_K again, since K is recurrent. As in the proof of Lemma 4.4(a), K contains all tile words, and by Lemma 0.2 every smooth word, a contradiction. So Cz_K ∉ X_K. The two points fixed by R₁ are not in X_K either, because their derivative is Cz_K and D maps run starts of X_K into X_K (Lemma 3.1(a); a shift of a point brings a run start to the origin). So f = 1, and ker N = im N.

Then d₂(X_K) = 2·rank N if it is finite. Suppose finally that K is not morphic, and [1] = 0. Then 1 = u + u∘S on X_K, and u reads windows of some length l. Along K the value of u changes at every step. So every factor of K of length l occurs only at places of one parity. This is (II), and K is morphic by [PL, Theorem A], a contradiction. So [1] ≠ 0. It lies in ker N = im N, and rank N ≥ 1. ∎

### 8.5 Lifting, and the proof of Theorem 8.3

**Lemma 8.8 (inducing).** *Let U be a clopen subset of a subshift Y such that every orbit visits U with bounded gaps, in both directions. Let T be the return map of U. Then f ↦ f_U, f_U(x) = f(x) + f(Sx) + … up to but excluding the next visit, induces an isomorphism from H₂(Y) onto C(U)/{u + u∘T}.*

*Proof.* The sums of u + u∘S telescope to u + u∘T, so the map is defined. It is onto: extend a function on U by 0. It is injective: let f_U = u + u∘T. Define v(Sʲx) = u(x) + f(x) + … + f(S^{j−1}x) for x ∈ U and 0 ≤ j < the return time. Then v is continuous and f = v + v∘S. ∎

**Lemma 8.9 (change of d₂ under a lift).** *Let A ∈ 𝓜 and Y = DA. If CA ≠ A, then d₂(A) = d₂(Y). If CA = A, then Y has no continuous lock, and d₂(A) = 2d₂(Y) − 1. (Infinite values are allowed.)*

*Proof.* Induce on the run starts A ∩ B. The map x ↦ (Dx, x₀) is a homeomorphism from A ∩ B onto the set of pairs (y, a) with y ∈ Y and E_a(y) ∈ A. The return map becomes (y, a) ↦ (Sy, 3 − a).

If CA ≠ A, then A and CA are disjoint, so for each y there is exactly one a. The system is conjugate to (Y, S), and Lemma 8.8 gives the first formula.

Let CA = A. Then all pairs (y, a) occur. If Y had a function ε with ε∘S = ε + 1, then ε(y) + a (mod 2) would be a continuous invariant function on the induced system that is not constant. But the induced system is minimal (Lemma 3.1(b)). So Y has no continuous lock. Induce once more, on the pairs with a = 1. The result is (Y, S²). So d₂(A) is the dimension of C(Y)/{u + u∘S²}. Write Uu = u + u∘S; then U²u = u + u∘S². With 𝒞 = C(Y),

  dim 𝒞/U²𝒞 = dim 𝒞/U𝒞 + dim U𝒞/U²𝒞.

U maps 𝒞/U𝒞 onto U𝒞/U²𝒞. If Ug = U²u, then g + Uu is invariant, so constant, because Y is minimal. So the kernel of this map consists of 0 and [1], and [1] ≠ 0. The second dimension is d₂(Y) − 1. ∎

*Proof of Theorem 8.3.* (a) M is minimal, so Theorem 8.1 applies. We show f = 0. Suppose that M has a reflected point. By Lemma 8.6 its second derivative is a shift of z_K, so z_K ∈ D²M. D²M is a minimal subsystem of X_K. It contains all words of K, and all words of X_K occur in K. So D²M = X_K, and X_K has a unique minimal subsystem. K misses a typed key (Corollary 0.3). By Corollary 4.1, (II) holds, and K is morphic by [PL, Theorem A], a contradiction.

(b) R₀ commutes with D and C up to shifts, as in the proof of Lemma 4.5. So Y = DA satisfies R₀Y = Y. By Lemma 8.9 it has no continuous lock. By (a) d₂(Y) is infinite or odd and at least 3. Lemma 8.9 gives d₂(A).

(c) Every continuous function on M is the restriction of one on X_K. So H₂(X_K) → H₂(M) is onto, and d₂(X_K) ≥ d₂(M). If d₂(X_K) is finite, it is even and d₂(M) is odd, so they differ. With (b) this gives 6. ∎

### 8.6 Proof of Proposition 8.4 and of Corollary 8.5

*Phases.* Let M ⊆ X_K be nonempty, closed and shift-invariant, and h ≥ 1. Call the origin of x ∈ M a *cut of level h* if it is a run start of x, the origin is a run start of Dx, and so on up to D^{h−1}x. Its *phase* is the string φ = (φ₀, …, φ_{h−1}) such that D^{h−1−j}x has the letter 1 + φ_j at the origin. The cuts of level h have gaps of at most 2^h. From a cut of level h to the next one, x reads the tile word W_h(a; φ₀…φ_{h−1}), where a is the letter of D^hx at the origin, and the phase at the next cut is g_aφ, with g_a from Section 1. Let Φ_h(M) be the set of all phases that occur in M, and r = |Φ_h(M)|.

**Lemma 8.10.** *d₂(M) ≤ liminf_h |Φ_h(M)|.*

*Proof.* The phase φ at a cut of level h determines h letters of x on each side of the cut. For φ₀ gives the letters of D^{h−1}x on both sides of the cut, since they are different. If j letters on each side are known in one row, the next digit gives the runs belonging to them in the next row, and one more letter on each side.

Let f ∈ C(M) read a window that reaches at most h letters to the left and to the right. Then the sum of f from one cut of level h to the next is a function of the pair (a, φ). These pairs are the edges of a finite graph Γ with the vertex set Φ_h(M): (a, φ) leads from φ to g_aφ. Let e be the number of edges and c the number of connected components. A weight of the form u(φ) + u(g_aφ) is a coboundary of the induced system. By Lemma 8.8 the classes of all these f span a space of dimension at most e − (r − c).

At most two edges leave a vertex. If r < 2^h, then each component has a vertex that only one edge leaves. Otherwise the set of vertices of this component would be mapped into itself by g₁ and by g₂, so it would be invariant under G_h, and by Lemma 1.1 it would have 2^h elements. So e ≤ 2r − c, and the dimension is at most r.

If the liminf is finite, r < 2^h holds and r equals the liminf for infinitely many h. The classes of functions with windows as above, for these h, exhaust H₂(M). ∎

*Proof of Proposition 8.4.* Let M ⊆ Z and φ ∈ Φ_h(M), at the origin of x ∈ M. Let w be a long word of x around the origin. Both expansions of x lie in X_K, so for each letter a the word w occurs in K arbitrarily far to the right as a list of run lengths in such a way that the run belonging to the origin consists of the letter a. The origin then becomes a cut m of K with m ≡ a − 1 (mod 2). If w is long enough, it shows that m = P^h(i) for a cut i whose column begins with φ. So the column of i begins with φ followed by the digit a − 1. Both digits occur, for infinitely many i. So |Φ_h(M)| ≤ b_h, and Lemma 8.10 gives d₂(M) ≤ c₀. If CA = A ∈ 𝓜, then DA ⊆ Z. ∎

*Proof of Corollary 8.5.* Let i be the smallest and l the largest of the k indices. The word lists of DY_i occur in K with both colours, so (I) holds, and K is not morphic by [PL, Theorem A]. By Theorem 8.3(b), d₂(Y_{i−1}) ≥ 3. By Lemma 8.9, d₂ − 1 is doubled at each of the k indices, and unchanged at the other steps. (An infinite value would stay infinite.) From Y_{i−1} to Y_{l−1} there are k − 1 of them. So d₂(Y_{l−1}) − 1 ≥ 2·2^{k−1} = 2^k. By Proposition 8.4, d₂(Y_{l−1}) ≤ c₀. So 2^k ≤ c₀ − 1. ∎

### 8.7 Examples and limits

`code/coinvariants.py`, run by `check.sh`, tests Theorem 8.1 on seven minimal sequences. It computes d₂ and N from finite windows and f from long palindromes. This is a test on finite tables and is not used in a proof.

| | d₂ | rank N | dim(ker N/im N) | f |
|---|---|---|---|---|
| Fibonacci | 2 | 0 | 2 | 3 |
| Tribonacci | 3 | 0 | 3 | 4 |
| Thue–Morse | 1 | 0 | 1 | 2 |
| period doubling | 1 | 0 | 1 | 2 |
| the sequence over {1, 3} that equals its own run lengths | 3 | 0 | 3 | 4 |
| limit of W → W·ab·W^R, from W = aab | 1 | 0 | 1 | 0 |
| limit of W → W·ab·W^R·ba·W, from W = aab | 3 | 1 | 1 | 0 |

(W^R is the reversal of W.) The last two rows show that d₂ = 1 and d₂ = 3 both occur without reflected points.

- *Not claimed.* Nothing here shows that K is recurrent, that K is not morphic, or that K contains every smooth word.
- *Without reversal nothing remains.* If R₀A = A is dropped in Theorem 8.3(b), Lemma 8.9 gives only d₂(DA) ≥ 1, and 1 is the fixed value of d ↦ 2d − 1. So Corollary 8.5 needs its hypothesis on reversal.
- *Proposition 8.4 is for subsets of Z only.* It gives no upper bound for d₂(X_K).
- *Other alphabets.* Theorem 8.1 is general. Lemma 8.6 and Theorem 8.2 are for {1, 2}: the proof uses that a run of odd length has length 1.

## References

Our notes (Johnny Paglino, this collection):
- [BD] *Block discrepancy of the Kolakoski sequence*, [results/density/block-discrepancy](../../density/block-discrepancy/NOTE.md). Lemma 3.
- [DC] *Does the Kolakoski sequence contain every smooth word? A chain of reductions to opposite-seed counts*, [results/structure/dekking-chain](../dekking-chain/NOTE.md). Theorem 1.
- [DZ] *A zero-one law for opposite-parity repeats, and Dekking's conjecture*, [results/structure/dekking-zero-one](../dekking-zero-one/NOTE.md). Lemmas 9.4 and 10.3, Theorems 11, 29(e), §§10, 13.
- [FM] *What follows if the Kolakoski sequence has finitely many minimal subsystems*, [results/structure/finitely-many-subsystems](../finitely-many-subsystems/NOTE.md). Theorems 2 and 3.
- [SCG] *What slow growth of the number of parity columns of the Kolakoski sequence would force*, this collection, [structure/slow-column-growth](../slow-column-growth/NOTE.md). Definition (1).
- [OA] *Smooth words over two letters: the growth exponent exists, and over two odd letters it is larger than conjectured*, [results/relatives/odd-alphabet-complexity](../../relatives/odd-alphabet-complexity/NOTE.md). Theorem 4.

Literature:
- [BDM1] X. Bressaud, F. Durand, A. Maass, *Necessary and sufficient conditions to be an eigenvalue for linearly recurrent dynamical Cantor systems*, J. London Math. Soc. 72 (2005), 799–816; arXiv:0801.4619. Theorem 1, Proposition 12.
- [BDM2] X. Bressaud, F. Durand, A. Maass, *Eigenvalues of finite rank Bratteli–Vershik dynamical systems*, arXiv:1208.3348 (preprint). Theorem 3, §5.
- [CH] J. Cassaigne, R. Henry, *The complexity of smooth words over binary alphabets*, arXiv:2603.10733 (preprint). Theorems 1.30, 1.31, 1.40(ii), Conjecture 1.19, Proposition 5.1, §3.
- [Co] T. Correia, *An upper factor-complexity exponent within 0.00000002 of log(3)/log(3/2) for smooth binary words*, preprint, not peer reviewed, 8 December 2026, doi:10.5281/zenodo.24974212.
- [DCo] A. Della Corte, *Kolakoski sequence: links between recurrence, symmetry and limit density*, Open J. Discrete Appl. Math. 4 (2021), 29–44; arXiv:2002.08306. Theorems 2 and 3, Definition 7, Conjecture 1; numbers are those of the arXiv version.
- [De] F. M. Dekking, *What is the long range order in the Kolakoski sequence?*, Report 95-100, TU Delft, 1995; published in *The Mathematics of Long-Range Aperiodic Order* (R. V. Moody, ed.), NATO ASI Ser. C 489, Kluwer, 1997, 115–125.
- [PL] *Parity lock is equivalent to morphicity for the Kolakoski word*, this collection, [structure/parity-lock-morphicity](../parity-lock-morphicity/NOTE.md). Lemma 1, Theorem A, §§3, 6.
- [He] R. Henry, *Complexité et minimalité pour les substitutions et les mots lisses*, PhD thesis, Aix-Marseille Université, 2026; HAL tel-05785290. Lemma 8.2.2 (p. 111).
- [OS] E. Ortega, E. Scarparo, *Almost finiteness and homology of certain non-free actions*, arXiv:2007.02329 (version 2). Theorems 3.1 and 3.6(iii), Lemma 3.3.
- [Ko] W. Kolakoski, Problem 5304, Amer. Math. Monthly 72 (1965), 674.
- [MWW] A. C. Mitchell, J. J. Walton, M. F. Whittaker, *Self-similarity and chain mixing of the full Kolakoski shift*, arXiv:2611.06878 (preprint, v2). Lemma 2.3.

