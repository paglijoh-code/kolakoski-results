# What a proof of even spreading must use

**Author:** Johnny Paglino

*Version 1.1 (24 December 2026). It adds Section 10 to version 1 of the same day.*

**Abstract.** *In plain words.* Start with the letter 1. Replace each letter of a row by a run of that length, with 1s and 2s in turn, and do this again and again. The first letter of each row is chosen by a fair coin. Is the length of the n-th row odd about half of the time? This is open. We study a stronger statement, *even spreading*: the maps that describe how one row changes the next ones, seen at any fixed depth, are evenly spread over a finite group.

1. **If even spreading holds, the parities of the row lengths are fair and independent in the limit, and almost every such row contains every smooth word.** A smooth word is a word that can occur in such rows.
2. We describe the group of the maps completely: an element is one bit together with a tree of lengths (2-adic integers) that satisfies two sum rules. The rules are MacAulay's.
3. In the long run a share of at most 11/18 of the rows has odd length.
4. **The group law, the two rules and stationarity of the limit laws do not suffice to prove even spreading.** The limit laws of the maps obey the group law, the two rules that define the maps, and a stationarity. We describe laws that obey all of these exactly, among them laws with any given mass at the identity map. Under such a law odd lengths can even die out.
5. We build two imitations of the pair of maps. They agree with the real pair to any prescribed depth and have positive lengths of the right size. Each obeys one of the two rules at every depth, and the other only down to the prescribed depth. For the first one odd lengths die out; for the second one the odd share stays, in the limit, at most 24/49.
6. The two rules together give a rule for the parities of the lengths alone. Used only below a finite top of the tree, this rule does not exclude that odd lengths die out: we give a top with an odd root below which they do (computer-assisted). That top is not the real one, and it violates the first sum rule.

So a proof of even spreading needs more than the three relations of item 4 between the limit laws. It also needs some fact about the two maps that does not follow from one of the rules together with the other rule down to a fixed depth.

**What this note does not give.** It does not prove even spreading, not even that the odd share does not tend to 0. The imitations are not counterexamples to it. All rows here have random first letters. Nothing follows for the Kolakoski sequence, which belongs to one single choice of these letters, nor for its density of 1s.

**Status.** Theorem 9 is proved with a computer check of a table with 979 states. All other statements are proved by hand, from results of our earlier notes that are named where they are used. *Reading.* *Sections 1 to 9:* the proofs follow source texts that a second AI reader has read, except for the case of odd lengths in the proof of Theorem 1, which was rewritten for this note, and the remark after Theorem 5 on lengths. The repairs asked for, in the proofs of Theorems 2, 3, 6 and 7, are applied; the elements y_k in the proof of Theorem 2, which replace a false step, come from that reader. The text of these sections was then read in full by a blind AI referee, who rebuilt every proof, including the case of odd lengths in Theorem 1, the elements y_k in Theorem 2 and the remark after Theorem 5 on lengths, compared the cited statements with their sources, and tested some formulas with a separate program. No false step was found. The referee's repairs concern what the results say about a possible proof, one added choice in Section 9.8, and wording. The same referee then read these repairs and cuts, and found them as asked. *Section 10:* a second AI reader checked Theorem 9, with a separate program written from the statement alone, and rebuilt the proof of Proposition 10. The referee then read the whole section, rebuilt the proofs of Theorem 9 and of Propositions 10 and 11, and checked the table for Theorem 9 with another program, also written from the statement. No false step was found. The small changes of wording made after this last reading have not been read again. The numbers in `expected/check.txt` are computed; no proof depends on them.

**Disclosure.** This result was discovered with AI research tools, directed by the author.

---

## 1. Setting

**Rows.** Letters and colours are 1 and 2, and c̄ = 3 − c. For a word w let E_c(w) be the word of runs with the lengths w₁, w₂, … and with alternating letters, the first one c. For a string of colours v = v₁…v_n let W_n(w; v) be the result of n expansions of w, the j-th one with first letter v_j. Strings are read from the top. "Fair" means that all strings of length n have the same probability.

**The two maps.** Expand a row that begins with a letter i, and look at the part that comes after the expansion of this letter. Its first letters are in general not v but A_i v, where

A₁ = A, A₂ = B, A(cv) = c̄·A_c(v), B(cv) = c̄·A_c(A_c(v)).  (1)

Indeed a letter i becomes i letters c, and the next run begins with c̄. So W_n(11; v) = W_n(1; v)W_n(1; Av). The maps are automorphisms of the binary tree of strings. We compose from right to left. The *section* g|_v of an automorphism g is defined by g(vw) = g(v)·g|_v(w), and

(gh)|_v = g|_{hv}·h|_v.  (2)

We write g = (g|₁, g|₂) if g fixes the first colour, and σ for the map that changes only the first colour. Let A₀ = σA. Then (1) says

A₀ = (A, B),  B = σA₀².  (3)

These are the **two rules**. Written for sections: A|₁ = A, A|₂ = B, B|₁ = A², B|₂ = B².

**The groups.** G is the group generated by A and B, G_m the group of its actions on the strings of length m, and Ḡ the closure of G in the group of all automorphisms of the tree. G, the G_m and the rules (S1), (S2) below are due to MacAulay [Mac]. |G_m| = 2^{⌈(2^m+3m)/6⌉} by [Mac] and [MC, Theorem 1]. The letter sum extends to a continuous homomorphism χ: Ḡ → ℤ₂ into the 2-adic integers with χ(A) = 1, χ(B) = 2 [DQ, §7]. So χ(σ) = 0. Put x = A₀, y = σxσ = (B, A), and let H̄ be the set of the elements of Ḡ that fix the first colour. G is generated by σ and x, and H̄ is the closure of the group generated by x and y.

For g ∈ Ḡ and a string v we write

- p(g) = 1 if g changes the first colour, and 0 otherwise;
- s_v(g) = χ(g|_v), the *length* of g at v, and t_v(g) ∈ {0, 1} for its parity;
- a_v(g) = s_{v2}(g) − s_{v1}(g), the *difference* at v.

We omit v if it is empty. By (2),

s_v(gh) = s_{hv}(g) + s_v(h),  a(gh) = (−1)^{p(h)}a(g) + a(h).  (4)

**Real rows.** Let W = W_n(1; v). By (1) and (2), A|_v is the product of the maps of the letters of W, the first letter acting first. So s_v(A) is the letter sum of W, that is, the length of the next row W_{n+1}(1; vc). And A|_v changes the first colour if and only if |W| is odd.

**Even spreading.** Let M_n be the law of A|_v for a fair string v of length n. Even spreading is the statement

> **(E)** For every m the images of (M₁ + … + M_N)/N in G_m tend to the uniform law as N → ∞.

Equivalently: every limit of these averages is Haar measure on Ḡ. For m = 1, (E) says that |W_n(1; v)| is odd with probability 1/2 on average over n. Already this is open.

## 2. Results on the real pair

> **Theorem 1 (length trees).** For g ∈ Ḡ and every string v
>
> (S1) s_{v1} + s_{v2} = 3s_v,  (S2) a_{v1} + a_{v2} = 3t_v,
>
> and both g|_{v1} and g|_{v2} change their first colour if t_v = 1, and neither does if t_v = 0. Conversely, every family (s_v) in ℤ₂ with (S1) and (S2), together with a value p ∈ {0, 1}, belongs to exactly one g ∈ Ḡ.

MacAulay found these relations for the finite levels [Mac, §3.1, (1), (2)] and defined a limit group by them [Mac, Definition 13]. The paper says that this group is likely the inverse limit of the finite groups and that this was not verified [Mac, §3.5]. What Theorem 1 adds is that it is Ḡ. This also follows from [MC, Theorem 1] and compactness.

> **Theorem 2 (Haar measure).** Let g be Haar distributed on Ḡ and let z₁, z₂, … be fair colours independent of g. Then p(g) and the parities of the lengths of g at the strings z₁…z_j, j ≥ 0, are independent fair bits, and they are independent of the colours.

Let β₁, β₂, … be fair colours, and let Φ(β) be the infinite row with β_i as the first letter of its i-th row from below, that is, the limit of W_n(1; β_n…β₁) [AE, §1].

> **Theorem 3 (what even spreading gives).** Suppose that (E) holds. (a) Let v be fair of length n. For every k, the law of the last k colours of v and of the parities of the lengths of W_{n−1}(1; v), …, W_{n−k}(1; v), averaged over n ≤ N, tends to the law of 2k independent fair bits. (b) For almost every β the row Φ(β) contains every smooth word. In particular, for any two smooth words some smooth word contains both, in the given order.

> **Theorem 4 (at most 11/18 odd).** limsup_N (1/N)·Σ_{n≤N} Pr(|W_n(1; v)| is odd) ≤ 11/18.

There is no such bound from below in this note, and the proof cannot give one: it uses linear relations and a count that also hold if all maps are replaced by the identity (see Theorem 5).

## 3. Relations between limit laws

For a string p let F_p be the map from G to Ḡ with F_p(g) = g|_p, and let Λ_h be the law of F_p when p is fair of length h. It is a law on the compact space Ḡ^G of all maps from G to Ḡ. Its component at A is the law M_h of Section 1. So (E) says: under every limit of the averages (Λ₁ + … + Λ_N)/N, the element F(A) is Haar distributed.

By (2), and since the sections of elements of G lie in G, the real laws have three exact properties at every height. Let y be a fair colour, independent of p.

- (L1) *Moving the base point.* F_{gp}(g′) = F_p(g′g)·F_p(g)⁻¹ for g, g′ ∈ G, and gp is fair if p is. So Λ_h is invariant under the map F ↦ F(·g)F(g)⁻¹, for each g ∈ G.
- (L2) *The two rules.* F_{cx}(g) = F_x(g|_c), where g|_c is computed with the rules (3). So Λ_{h+1} is the mean over c of the image of Λ_h under F ↦ F(·|_c).
- (L3) *Descent, or stationarity.* F_{py}(g) = F_p(g)|_y. So Λ_{h+1} is the law of (F(g)|_y)_{g∈G}, with F distributed as Λ_h and y independent of F.

We call a law Λ on Ḡ^G *admissible* if it is invariant under the maps in (L1), under the mean in (L2) and under the map in (L3). The maps are continuous, and (L2) and (L3) raise h by one. So every limit of the averages of the Λ_h is admissible (as in the proof of Theorem 5(a)).

> **Theorem 5 (laws with the same relations).** Let V be an invertible map of a probability space (Ω, ν) that preserves ν, and κ: ℤ × Ω → Ḡ a measurable map with κ(m + n, ω) = κ(m, Vⁿω)·κ(n, ω). Suppose that, for a fair colour y independent of ω, the family (κ(n, ω)|_y)_{n∈ℤ} has the same law as (κ(n, ω))_{n∈ℤ}. For a string p put F_{p,ω}(g) = κ(χ(g|_p), ω), and let Λ′_h be the law of F_{p,ω} when p is fair of length h and ω is independent of p with law ν.
>
> (a) For every h, Λ′_h is invariant under the maps in (L1) and in (L3), and Λ′_{h+1} is the mean over c of the image of Λ′_h under F ↦ F(·|_c), as in (L2). So every limit of the averages of the Λ′_h is admissible.
> (b) If κ(n, ·) has the same law L for all n ≠ 0, then under each such limit F(g) has the law L, for every product g of A and B with positive exponents and at least one factor.
> (c) Examples are: κ = 1, with L the point mass δ₁ at the identity; κ(n) = Y_nY₀⁻¹, where the Y_n, n ∈ ℤ, are independent and Haar distributed and V shifts the index, with L = Haar measure; and the random choice, with probabilities λ and 1 − λ, between these two. So for every λ ∈ [0, 1] there is an admissible law under which F(A) has the law λδ₁ + (1 − λ)·Haar.

In (c) the odd share of F(A) is (1 − λ)/2. So no lower bound for the odd share, and no part of (E), follows from admissibility alone. The bound of Theorem 4 holds for the laws in (c), since (1 − λ)/2 ≤ 1/2. Its proof uses only Theorem 1, the properties (L1) to (L3) of the real laws, and the reversal J.

The laws of Theorem 5 also satisfy the identity (12) of Section 9.8, which uses both rules at one level. Indeed, with x as base point, (L2) turns the three terms into F_x(B), F_{A₀x}(A) and F_x(A), and (L1) with g = A₀ reduces (12) to F_x(σA) = F_x(A), which holds since σ|_z = 1 for non-empty z.

*Remark (what these laws do not have).* In the real laws χ(F_p(g)) = χ(g|_p). For non-empty p the value F_p(g) is determined by the lengths of g at p, at the strings below p, and at p without its last letter, by Theorem 1. This is a property at finite height; it has no meaning for the limit laws, where p is no longer visible. No law of the form of Theorem 5 has χ(F_{p,ω}(g)) = χ(g|_p) for all g. Otherwise χ(κ(n, ·)) = n for every n that occurs as a length, and by the condition on κ also χ(κ(n, ·)|₁) = χ(κ(n, ·)|₂) = n. By (S1) the two sum to 3n, so n = 0; but χ(A|_p) ≥ 1. The laws of Theorem 5 keep the real lengths only as an index and take fresh randomness for the values. So the sequence of the real laws Λ_h differs from the sequence of the Λ′_h, although their limits have the same three properties. One place where a proof of (E) could start is therefore how the limit laws arise from the single element A, for example how fast the section at p becomes a function of the lengths at the strings below p.

## 4. Results on imitations

Let J be the map that exchanges all colours. The real pair has the *reversal* property JAJ = A⁻¹, JBJ = B⁻¹ (by (1) and induction). For all strings v, s_v(A) and s_v(B) are positive integers, and s_v ≤ s_{vc} ≤ 2s_v. The imitations change the maps, not the laws: one of the two rules holds exactly at all depths, the other only down to a finite depth. We say that a pair (A′, B′) *imitates (A, B) to depth h* if it has the following properties.

- (a) A′ and B′ lie in Ḡ. So (S1), (S2) hold for them at every string.
- (b) A′ and B′ act as A and B on the strings of length h, and s_v(A′) = s_v(A), s_v(B′) = s_v(B) for |v| ≤ h.
- (c) For all products g of A′, B′ with positive exponents, and all v, s_v(g) is a positive integer and s_v ≤ s_{vc} ≤ 2s_v.
- (d) s_v(B′)/(3/2)^{|v|} lies between two positive constants.
- (e) JA′J = A′⁻¹, JB′J = B′⁻¹, and A′ and B′ generate a dense subgroup of Ḡ.

> **Theorem 6 (first imitation).** For every h there is a pair (H, K) that imitates (A, B) to depth h, satisfies the first rule σH = (H, K), and for which the share of odd numbers among the s_v(H), |v| = n, tends to 0 exponentially fast. The laws of H|_v and K|_v, v fair of length n, tend to the point mass at the identity.

> **Theorem 7 (second imitation).** For every h there is a pair (P, Q) that imitates (A, B) to depth h, satisfies the second rule Q = σ(σP)², and for which the laws of P|_v and Q|_v, v fair of length n, tend to one law M* on Ḡ. M* has no atoms, and lengths are odd under M* with a probability that is positive and at most 24/49. So M* is not Haar measure.

> **Proposition 8.** If P, Q are automorphisms of the tree with σP = (P, Q) and Q = σ(σP)², then P = A and Q = B.

**What a proof must use.** By Theorem 5, admissibility of the limit laws is not enough. Suppose next that an argument for (E) uses the real maps, but only the properties (a) to (e) for some fixed h and one of the two rules (3). Then it also applies to one of the imitations, for which (E) fails. So a proof has to use some fact about A and B that does not follow from (a) to (e), for one fixed h, and one of the two rules. By Proposition 8 the two rules together determine A and B, so every such fact is a consequence of both. For the weaker statement "odd lengths do not die out" the first imitation shows that (a) to (e) for a fixed h and the rule A₀ = (A, B) are not enough.

This list is meant literally. We do not claim that the imitations have every property of the real pair that can be stated for limit laws: the second one does not satisfy the identity (12) of Section 9.8.

## 5. Proofs of Theorems 1 to 3

**Theorem 1.** *The sum rules.* Let g = σ^p w with w = (u, u′) ∈ H̄. Then g and w have the same sections and lengths. By [DQ, Lemma 10(a), (b)], χ(u) + χ(u′) = 3χ(w), and p(u) = p(u′) = χ(w) mod 2. If χ(w) is even, then a(u) + a(u′) = 0 by the same lemma. Let χ(w) be odd. Then x⁻¹w = (A⁻¹u, B⁻¹u′) has an even value of χ. By (4), a(A⁻¹) = a(A) = 1 and a(B⁻¹) = a(B) = 2, so a(A⁻¹u) = a(u) − 1 and a(B⁻¹u′) = a(u′) − 2. These add up to 0, so a(u) + a(u′) = 3. Apply this to all sections of g.

*Gluing.* Let u, u′ ∈ Ḡ with p(u) = p(u′) = t and a(u) + a(u′) = 3t. Then (u, u′) ∈ H̄. For t = 0 this is [DQ, Lemma 10(c)]. For t = 1 the pair (A⁻¹u, B⁻¹u′) satisfies the conditions for t = 0, as just computed. So it lies in H̄, and (u, u′) = x·(A⁻¹u, B⁻¹u′).

*Existence.* Let (s_v) satisfy (S1), (S2). We show by induction on n: there is g ∈ Ḡ with p(g) = p and s_v(g) = s_v for |v| ≤ n + 1. For n = 0 take σ^p x^i y^j with i, j ∈ ℤ₂. Its lengths at 1 and 2 are i + 2j and 2i + j. The determinant is −3, a unit, so all pairs of values occur, and the length at the root is right by (S1). For the step apply the induction hypothesis to the two families below 1 and below 2, both with first bit t_∅. We get u and u′, and a(u) + a(u′) = 3t_∅ by (S2). By gluing (u, u′) ∈ H̄, and σ^p(u, u′) is as wanted. The sets of all such g are closed, nonempty and decreasing in n. As Ḡ is compact, they have a common element.

*Uniqueness.* p and the parities t_v say at which vertices g changes the colour. This determines g. ∎

The action of g on the strings of length m is given by p and the parities t_v with |v| ≤ m − 2.

**Theorem 2.** Put y₀ = x and y_{k+1} = (y_k, y_k⁻¹). Then y_k ∈ H̄: if y_k fixes the first colour then a(y_k⁻¹) = −a(y_k) by (4), and gluing applies. By induction y_k fixes all strings of length at most k + 1, its lengths at strings shorter than k are 0, and its lengths at strings of length k are ±1. For the step use s_v(y_k⁻¹) = −s_v(y_k), |v| ≤ k, which follows from (4).

By (4), t_v(y_k g) = t_{gv}(y_k) + t_v(g) mod 2. So the passage from g to y_k g changes all parities of lengths at strings of length k, and keeps p and all parities at shorter strings. It preserves Haar measure, and the colours are independent of g. So, given the colours, p and the parities at z₁…z_j, j < k, the parity at z₁…z_k is fair. In the same way g ↦ σg changes p and no length. ∎

**Theorem 3.** (a) Fix k and let n > k. Write v = uz with |z| = k + 1, and g = A|_u. For 1 ≤ i ≤ k the length of W_{n−i}(1; v) is the letter sum of the row above, so it is the length of g at the string of the first k − i colours of z. So the colours and parities in (a) are a fixed function of z and of the image of g in G_{k+1}, and z is fair and independent of g. By (E) the averaged law of the image of g tends to the uniform law. Now use Theorem 2.

(b) In the notation of [AE, §1], the parity of |W_{n−i}(1; v)| is τ_i^{(n)}, and β_i is the i-th colour of v from the end. By (a) every averaged limit law Λ is the law of independent fair bits β_i, τ_i. So H_Λ(τ₁ | β, τ₂, τ₃, …) = 1 > 2/5, and [AE, Theorem 3(a), (c)] gives (b). ∎

## 6. Proof of Theorem 4

Take a sequence of N along which the averages in Theorem 4 converge to their upper limit. All limits below are taken along a subsequence for which all the needed averages converge. Put q(g) = χ(g) mod 2 and π = (p, q): Ḡ → F₂². This is a homomorphism. For a word w = w₁…w_L let g_w be the product of the maps of its letters, w₁ acting first. Let D_n(w) be the probability that π(g_w|_v) = 0 for fair v of length n, and D(w) the limit of its averages over n ≤ N.

(i) *Reversal.* Jg_wJ is the inverse of the map of the reversed word w^R. The section of an inverse f⁻¹ at fz is the inverse of the section of f at z, and π(f⁻¹) = π(f) = π(JfJ). So D_n(w) = D_n(w^R).

(ii) *One expansion.* By (1) and (2), g_w|_c = g_{E_c(w)}. So D_n(w) = ½(D_{n−1}(E₁w) + D_{n−1}(E₂w)), and D(w) = ½(D(E₁w) + D(E₂w)).

(iii) *Two values.* Let 2t be the limit of the averages of Pr(q(A|_v) = 1), and d = 1 − 3t. By Theorem 1, p(g|_c) = q(g), and if q(g) = 1 then q(g|_c) = 1 for exactly one c. So in the limit π takes the values (1, 1) and (1, 0) with probability t each, and (0, 1) with probability 2t − t = t. Hence D(1) = d. By (ii) for w = 1, D(2) = d.

Put X = D(11) and Y = D(22). By (ii) for w = 2, X + Y = 2d. By (ii) for w = 11 and by (i), X = D(12) = D(21). By (ii) for w = 12 and by (i), D(122) + D(112) = 2X. By (ii) for w = 22 and by (i), Y = D(1122).

Now consider the word 1122 and the sections at v of the maps of its five prefixes ∅, 1, 11, 112, 1122. The values of π on them are five elements of F₂², which has four elements. So at least two coincide. For two prefixes that differ by the subword w, the values coincide if and only if π(g_w|_{v′}) = 0, where v′ is the image of v under the map of the shorter prefix. This v′ is again fair. The ten subwords are 1, 1, 2, 2, then 11, 12, 22, then 112, 122, then 1122. The mean number of coincidences gives

1 ≤ 4d + (X + X + Y) + 2X + Y = 4d + 4X + 2Y = 8d + 2X ≤ 12d,

since X = 2d − Y ≤ 2d. So d ≥ 1/12 and 2t = 2(1 − d)/3 ≤ 11/18. As the letter sum of W_n(1; v) is the length of the next row, 2t is also the limit of the averages in Theorem 4. ∎

## 7. Proof of Theorem 5

(a) *Base point.* Fix g and p, and put n = χ(g|_p). As χ is a homomorphism, (2) gives χ((g′g)|_p) = χ(g′|_{gp}) + n. With the cocycle property,

F_{p,ω}(g′g)·F_{p,ω}(g)⁻¹ = κ(χ(g′|_{gp}) + n, ω)·κ(n, ω)⁻¹ = κ(χ(g′|_{gp}), Vⁿω) = F_{gp,Vⁿω}(g′).

The map (p, ω) ↦ (gp, V^{χ(g|_p)}ω) preserves the product of the fair law and ν, since p ↦ gp preserves the fair law and each power of V preserves ν. So Λ′_h is invariant under F ↦ F(·g)F(g)⁻¹.

*The two rules.* (g|_c)|_x = g|_{cx}, so F_{cx,ω}(g) = F_{x,ω}(g|_c), with the same ω. This gives the relation in (L2).

*Descent.* Given p, the integers n_g = χ(g|_p) are fixed, and (y, ω) is independent of p. By the condition on κ, the family (κ(n_g, ω)|_y)_g has the same law as (κ(n_g, ω))_g. So the image of Λ′_h under descent is Λ′_h.

*Limits.* The averages of the Λ′_h are invariant under the maps in (L1) and (L3). If T denotes the mean in (L2), then T applied to the average of Λ′₁, …, Λ′_N differs from it by (Λ′_{N+1} − Λ′₁)/N. The maps are continuous and Ḡ^G is compact, so all limits are invariant.

(b) For such a g and every p, χ(g|_p) is a positive integer, as all letter sums are. As ω is independent of p, F_{p,ω}(g) has the law L.

(c) For κ = 1 everything is clear. For a random choice between two examples take the disjoint union of the two spaces; all conditions are linear in the law. For the Haar example the cocycle property is Y_{m+n}Y_n⁻¹·Y_nY₀⁻¹ = Y_{m+n}Y₀⁻¹, and κ(n) is Haar distributed for n ≠ 0. *Descent.* By (2), (Y_nY₀⁻¹)|_y = Y_n|_{y′}·(Y₀|_{y′})⁻¹ with y′ = Y₀⁻¹y. As y is fair and independent of all Y_n, so is y′. Given y′, the sections Y_n|_{y′} are independent. They are Haar distributed by [FA, Theorem A(i)], since Ḡ is fractal: A₀ = (A, B) and σA₀σ = (B, A). So the family (Y_n|_{y′}(Y₀|_{y′})⁻¹)_n has the law of (κ(n))_n. ∎

## 8. Proof of Theorem 6

**8.1 Rules.** We build length trees with integer values from the top. A node carries s and a, with a ≡ s mod 2 and |a| ≤ s. Its children have the lengths (3s ∓ a)/2, which lie between s and 2s. By (S2) the differences of the two children add up to 0 if s is even, and to 3 if s is odd. We put v₂(s) for the exponent of 2 in s.

*Even state:* s ≥ 2 even, a = 0. Put k = v₂(s), m = k − 1, y = 3s/2. Both children have the length y, and v₂(y) = m. Let T be the number with

T ≡ 3y + 2^{m+4} mod 2^{m+5}, |T| ≤ 15·2^m.

It exists, since (3y + 2^{m+4})/2^m is odd. If |T| > √y, replace T by 1, 2 or 0 for m = 0, m = 1, m ≥ 2; we say that the step is *capped*. The children get the differences T and −T. In all cases T ≡ y mod 2, and |T| ≤ √y or T = 2, y ≥ 6. The grandchildren have the lengths (3y ± T)/2, one of each kind below each child.

- If k ≥ 2, all four are even. They get the difference 0 and are even states.
- If k = 1, then y is odd, and below each child one of the two is even and one is odd. The even one gets the difference 0, the odd one 3. The odd one is at least 5: it is at least (3y − √y)/2 > 3, since y ≥ 3.

*Odd state:* s ≥ 5 odd, a = 3. The children 3(s ∓ 1)/2 are one even and one odd number. Again the even one gets 0, the odd one 3, and the odd one is at least 7.

From an even state each path returns to an even state: after 2 steps if k ≥ 2; if k = 1, after 2 steps with probability 1/2, and otherwise after 2 + i steps, i ≥ 1, with probability 2^{−i} each.

*Exponents.* In a step that is not capped, 3y − T has the exponent m + 4, and 3y + T ≡ 6y + 2^{m+4} has the exponent m + 1. So v₂ of the grandchildren is k + 2 or k − 1, each with probability 1/2.  (5)
In a capped step an even grandchild has an exponent at least max(1, k − 2).

*Sizes.* Each child is at least 6/5 times its parent. This is clear for the step from s to y. For the next step the ratio is at least 3/2 − 1/(2√y) ≥ 5/4 if y ≥ 4; if y = 3, then T ≡ −7 mod 32 is capped and the children of y are 4 and 5. At an odd state it is 3(s − 1)/(2s) ≥ 6/5. Moreover |a| ≤ 3√s always.

**8.2 Odd lengths die out.** Follow a fair path from an even state. Let T_j be the time of the j-th return to an even state (T₀ = 0), and K_j the exponent there. We show that the length at time n is odd with probability at most Ce^{−cn}, where C and c do not depend on the start.

Let r = 4/5 and λ = (r^{−1} + r²)/2 = 0.945. By (5), in a step that is not capped the mean of r^{K_{j+1}} is at most λr^{K_j}. For k = 1 it is at most (r³ + r)/2 < λr. In a capped step r^{K_{j+1}} ≤ r^{−2}r^{K_j}. A capped step needs 15·2^{K_j−1} > √y, and y ≥ 3(6/5)^{2j} since T_j ≥ 2j. So there r^{K_j} ≤ C₁θ^j with some θ < 1. Hence E r^{K_{j+1}} ≤ λE r^{K_j} + C₂θ^j, and E r^{K_j} tends to 0 exponentially.

The steps T_{j+1} − T_j are at most 2 plus a geometric time. For z = 6/5 the conditional mean of z^{T_{j+1}−T_j} is at most z³/(2 − z) = 2.16 < z⁶. So by Markov's inequality Pr(T_{⌊n/6⌋} > n) tends to 0 exponentially. Otherwise the last return j before or at n satisfies j ≥ ⌊n/6⌋. The length at time n can be odd only if K_j = 1, and Pr(K_j = 1) ≤ r^{−1}E r^{K_j}. Sum over j ≥ ⌊n/6⌋.

**8.3 Reversal.** For g ∈ Ḡ put R(g) = Jg⁻¹J. By (2), R(g)|_c = R(g|_{c′}) with c′ = g⁻¹(c̄). So p and χ do not change; if p(g) = 1 then c′ = c; if p(g) = 0 then c′ = c̄, the two sections are exchanged and a(R(g)) = −a(g). At each level R only permutes the lengths. So R(g) = g if and only if

- p(g) = 1 and both sections are fixed by R, or
- p(g) = 0 and g|₂ = R(g|₁). In this case a(g) = 0, and s(g) is even.

**8.4 The map K.** We keep the lengths and differences of B at all strings of length at most h′, where h′ ≥ max(h, 5), and continue below by rules. In B all lengths are at least 2, as s(B) = 2. Since R(B) = B, the sections of B are of two kinds. *Fixed* ones: B itself, and the sections of a fixed one with p = 1. If a fixed one has p = 0, its second section is the image under R of the first one. So we need to choose only the first section, and take its image under R for the second one; the first one, and what is below it, is *free*.

*Free nodes.* Let s ≥ 2, |a| ≤ s be the data of a free node at depth h′. The lengths of its children are given. If both are even, give both the difference 0. If both are odd, give 1 and −1. If one is odd, give it 3 and the even one 0; but if the odd one is 3, give it 1 and the even one 2. Continue in this way. An odd node with a = ±1 has one odd and one even child, and both are at least 4. An even node with a = 2 has the children 2 and 4, or two even children, or two odd children that are at least 5. So after at most three steps all nodes are even or odd states, and we go on with 8.1.

*Fixed nodes with p = 0.* They have a = 0 and an even length s, so they are even states. Give the first child the difference T, continue below it by 8.1, and take the image under R for the second child. Its difference is −T. By 8.3 the lengths on each level are the same as in 8.1, up to their order.

*Fixed nodes with p = 1 and even s.* At depth h′ their children are fixed with p = 0 in B, so these have even lengths, and we give them the difference 0.

*Fixed nodes with p = 1 and odd s ≥ 3.* The children are fixed with p = 1; let e be the even and o the odd length. Give e the difference 0 if 4 | e, and 2 otherwise. Then both children of e are even; they are fixed with p = 0, and we give them the difference 0. Give o the difference 3 or 1, so that the sum is 3. This is allowed, as o ≥ s ≥ 3. Continue with o. If o = 3 has the difference 3, its children are 3 and 6; then 6 gets 2, and 3 gets 1 and has the children 4 and 5. So below depth h′ + 1 it happens at most once that a child is not larger than its parent by the factor 6/5. A fair path stays on these odd nodes for i more steps with probability 2^{−i}.

By Theorem 1 this defines K ∈ Ḡ with p(K) = 1, and R(K) = K by 8.3. We have s(K) = 2 and a(K) = 2. By 8.2 the share of odd lengths of K at level n tends to 0 exponentially. Since |a| ≤ 3√s below depth h′ and the lengths grow geometrically along all paths, the ratios s_{vc}/s_v = 3/2 ± a_v/(2s_v) have deviations from 3/2 with bounded sums. So s_v(K)/(3/2)^{|v|} lies between two positive constants.

**8.5 The map H.** Let H have p = 1, the lengths and differences s = a = 1 at the strings 1…1 (and at the empty string), and the lengths of K below each string 1…12. (S1) and (S2) hold at 1…1, since 1 + 2 = 3 for the lengths and for the differences. So H ∈ Ḡ, and by uniqueness H|₁ = H and H|₂ = K, that is, σH = (H, K). R(H) satisfies the same relation, as R(K) = K, so R(H) = H. As A|₁ = A, A|₂ = B, the map H agrees with A as far as K agrees with B. For fair v the first 2 comes after a geometric time. So the share of odd lengths tends to 0 exponentially for H as well.

**8.6 The remaining claims.** *Positive products.* By (4), s_v(gf) = s_{fv}(g) + s_v(f), and f maps children of v to children of fv. So the inequalities s_v ≤ s_{vc} ≤ 2s_v pass to products. *Density.* The subgroup of the elements that act trivially on strings of length 2 is the Frattini subgroup of Ḡ [DQ, Theorem D(a)]. So two elements that act on these strings as A and B generate a dense subgroup. *Limits.* The action of H|_v on strings of length m is trivial if H|_v fixes the first colour and all lengths at strings vw with |w| ≤ m − 2 are even. For fair v the exceptions have a probability that tends to 0 exponentially. The same holds for K. ∎

We need one more consequence. For j ≥ 1 the map v ↦ Hv changes the colour at place j + 1 if and only if the length at v₁…v_{j−1} is odd. By the Borel–Cantelli lemma, v and Hv almost surely differ at finitely many places only. The same holds for K, and for all products of H, K, σ and their inverses, since each factor maps fair strings to fair strings.  (6)

## 9. Proof of Theorem 7 and of Proposition 8

**9.1 Plan.** Let (H, K) be a pair as in Theorem 6 that imitates to a depth of at least h + 5, and H₀ = σH = (H, K). We change coordinates by a map D ∈ Ḡ and put

P₀ = DH₀D⁻¹, P = σP₀, Q = σP₀².

So the second rule holds by definition. The sections of H₀ tend to the identity, so for large |v| the section of P₀ at Dv is close to D|_{H₀v}·(D|_v)⁻¹. We choose D at random such that this is a quotient of two independent elements with the same law, given the last colours. Then we fix one D.

**9.2 The map D.** Let D = (d, d), with d = (d₁, Jd₁J) and p = s = a = 0 for D, d and d₁. For g ∈ Ḡ we have s_v(JgJ) = −s_{Jv}(g) and a_v(JgJ) = a_{Jv}(g). So (S1) and (S2) hold at the top of d and of D, and D, d ∈ Ḡ as soon as d₁ satisfies the rules. D commutes with σ, and JdJ = (d₁, Jd₁J) = d, so D commutes with J.

In d₁ the lengths are built from the top. At a node with s and a let y = (3s − a)/2 and z = (3s + a)/2 be the lengths of the children, and t the parity of s. The differences of the children are

U and 3t − U, with U ≡ y mod 2.  (7)

Then (S1), (S2) hold. Below, U is chosen at random, independently at different nodes, with one exception. We put U = 0 at a node of d with address w if w is constant, and also if at most R letters have followed since the first change of colour in w. Here R is a large number. All lengths and differences are 0 there. The other nodes are called *active*, and j ≥ 0 counts the active nodes above a node on its path.

*Rule for U.* Toss a fair coin at every active node.

- *Heads:* U is uniform subject to (7).
- *Tails:* the same if s is even. If s is odd, exactly one child has an even length, say f. Let U be uniform subject to (7) and to: the difference of this child is ≡ 3f − 2 mod 4. Then both children of this child have odd lengths, since 3f − (3f − 2) ≡ 2 and 3f + (3f − 2) ≡ 2 mod 4.

"Uniform" means here: U is an integer with 0 ≤ U < 2^b, b = 3 + ⌊j/4⌋, uniform in the prescribed residue class mod 2 or 4. The *unlimited rule* is the same with U ∈ ℤ₂ uniform in this class. Under g ↦ JgJ the children are exchanged, lengths change their sign and differences do not. As 3f − 2 ≡ −3f − 2 mod 4 for even f, the unlimited rule holds in the mirrored half of d as well, and the rule with b digits agrees with it there to b digits.

**9.3 P and Q imitate A and B.** After j active nodes the differences are at most C2^{j/4} in absolute value, and |s| grows per step by a factor of at most 3/2, plus half of the difference. As 2^{1/4} < 3/2, |s| ≤ C(3/2)^j. By (2) and (4)

s_{Dv}(P₀) = s_v(H₀) + s_{H₀v}(D) − s_v(D).  (8)

Let v = 1^i 2w have length n. Then s_v(H₀) = s_w(K) ≥ c(3/2)^{n−i}. The string v and its image H₀v (it is 1 2^{i−1} 1 Kw for i ≥ 1, and 2Kw for i = 0) are, without their first letters, constant for at least i − 1 letters. So D has at most n − i − R + 1 active nodes above v and above H₀v, and the last two terms in (8) are at most C(3/2)^{n−i−R+1}. For v = 1ⁿ they are 0. So for large R the relative change by D is less than 1/20 everywhere, and it is 0 unless |w| ≥ R − 2. There the ratios s_{vc}/s_v for H₀ lie in [1.4, 1.6] if R is large, by 8.4. So for P₀ all lengths are positive integers, and s_v ≤ s_{vc} ≤ 2s_v, since [1.4·0.95/1.05, 1.6·1.05/0.95] ⊂ [1, 2]. σ has the lengths 0. So the same holds for P, for Q and for all positive products, as in 8.6.

*Growth of Q.* s_v(Q) = s_v(P₀) + s_{P₀v}(P₀). The upper bound is clear. If v begins with 2, then s_v(P₀) ≥ c′(3/2)^{|v|}. P₀ fixes the first colour and changes the second one, since H and K change their first colour and d fixes it. So if v begins with 1 and |v| ≥ 2, then v or P₀v begins with 12, and this one gives the lower bound.

*Agreement.* If R is large, D fixes long strings and has the length 0 there. So P agrees with H, and Q = σP₀² agrees with σA₀² = B, to depth h. *Reversal.* JPJ = D·JHJ·D⁻¹ = P⁻¹, as D commutes with J and σ. As JP₀J = σP⁻¹ = σP₀⁻¹σ, we get JQJ = σ(σP₀⁻¹σ)² = P₀⁻²σ = Q⁻¹. *Density* follows as in 8.6.

**9.4 Loss of memory.** Consider the unlimited rule along a path. The state of a node consists of p (the parity of its parent's length), s and a. *If the coin shows heads at three nodes in a row, the state after these three steps has a fixed law, whatever the state before and the three directions are:* after the first step a is uniform in its class mod 2; so after the second step s, which is (3s ± a)/2 for the old values, is uniform on ℤ₂, and a is uniform in the class of s; after the third step p is a fair bit, s is uniform on ℤ₂ and independent of p, and a is uniform in the class of s. So for a path with l given directions, the laws of the final state for two different starts differ by at most (7/8)^{⌊l/3⌋} in total variation. The same is true for the law of the whole section of d at the final node, since the choices below are made afresh.

Let β be an infinite past of directions …, β₋₁, β₀. By the estimate, the law of the section after the last l of these directions has a limit ν_β for l → ∞. It does not depend on the start. Let β be fair, and r_β the probability under ν_β that the length is odd. Then

- ν_β has no atoms: given the state of the parent and its coin, a is uniform in a class mod 2 or mod 4;
- 1/16 ≤ r_β ≤ 15/16, by the event of three heads at the end;
- the mean of r_β over β is 4/7.  (9)

*Proof of (9).* Let a node have the length s, and choose two fair directions. If s is even or the coin shows heads, the child has a difference that is uniform in its class mod 2, and the grandchild has an odd length with probability 1/2. If s is odd and the coin shows tails, then the first direction leads to the even child with probability 1/2, and then the grandchild is odd. Otherwise the child is odd, exactly one of its children is odd, and the second direction finds it with probability 1/2. So for odd s the grandchild is odd with probability ½·½ + ½·(½ + ¼) = 5/8. The mean r̄ satisfies r̄ = ½(1 − r̄) + ⅝r̄, so r̄ = 4/7.

**9.5 Three paths.** Let v be an infinite fair string, and consider v, H₀v, H₀²v. By (6) they agree from some place on, almost surely. Without their first letters they are three points w, gw, g²w with g = H or g = K. No two are equal, even up to place 4: g changes the first colour, and g² changes the third or the fourth colour of every string. Indeed A²|₁ = BA and A²|₂ = AB have the length 3, so all sections of A² at strings of length 2 change their first colour. B² has the sections B²A² and A²B² with length 6 and difference 0. So its lengths at strings of length 2 are 9, and all its sections at strings of length 3 change their first colour. H and K agree with A and B to depth 5.

The random choices in d at the addresses w and Jw are the same up to the mirror map. No two of the three paths are complements of each other from some place on, since they agree in the end. So for almost every v there is a k₀ such that for k ≥ k₀ the choices of D below the three prefixes of length k are independent of each other.

**9.6 One fixed D.** Fix m and a function f with values in [0, 1] of three elements of G_m. For given D let I_n(D) be the mean over fair v of f at the images of the sections of D at the prefixes of length n of v, H₀v, H₀²v. We claim that for almost every D

I_n(D) → E f(Y₀, Y₁, Y₂),  (10)

where β is fair and, given β, Y₀, Y₁, Y₂ are independent with the law ν_β.

*Conditional mean.* Let l = ⌊n/10⌋ and k = n − l. Let 𝓕 be the information on all random choices in D above depth k. Call v good if the prefixes of length k of the three strings are pairwise different and not complementary (without first letters), if the last l letters up to place n agree, and if at least n/2 active nodes lie above place k on each path. The share of the v that are not good tends to 0. For a good v the three sections at depth n are independent given 𝓕. The integers U below depth k have at least 3 + ⌊n/8⌋ random binary digits. If s and a are known modulo 2^i, i ≥ 3, and U with the available precision, then s and a of a child are known modulo 2^{i−1}. As n/8 exceeds l by more than any constant for large n, the image in G_m is the same as under the unlimited rule, with the same coins and digits. So by 9.4 the conditional mean of f, given 𝓕, differs by a quantity that tends to 0 uniformly from the value for independent elements with the law ν_β, where β ends with the last l directions. These are fair. So E(I_n | 𝓕) → E f(Y₀, Y₁, Y₂), uniformly.

*Variance.* I_n is a mean over v. For two independent fair strings v and v′ the values of f are independent given 𝓕, unless one of the three prefixes for v and one of those for v′ have the same or complementary addresses at depth k. For each of the 9 pairs both prefixes are fair and independent, so this has a probability of at most 2·2^{−(k−1)}. So the conditional variance of I_n is at most 18·2^{−(k−1)}. These numbers have a finite sum. By Chebyshev's inequality and the Borel–Cantelli lemma (10) holds almost surely. There are countably many pairs (m, f) with rational values of f; this is enough. Fix a D for which (10) holds for all of them.

**9.7 The limit.** Let v be fair of length n. Then Dv is fair, and by (2)

P₀|_{Dv} = D|_{H₀v}·H₀|_v·(D|_v)⁻¹,  P₀²|_{Dv} = D|_{H₀²v}·H₀²|_v·(D|_v)⁻¹.  (11)

The middle factors tend to the identity in probability, in every G_m, by Theorem 6. By (10) the laws of P₀|_v and P₀²|_v tend to the laws of Y₁Y₀⁻¹ and Y₂Y₀⁻¹. These are equal; call this law M*. For n ≥ 1 the sections of P are those of P₀, and the sections of Q are those of P₀².

Given β and Y₀, the law of Y₁Y₀⁻¹ is a translate of ν_β. So M* has no atoms. The length of Y₁Y₀⁻¹ is odd if exactly one of the two lengths is odd. So under M* it is odd with probability E 2r_β(1 − r_β). This is positive, and since r(1 − r) is concave it is at most 2·(4/7)·(3/7) = 24/49. ∎

**9.8 Two relations between sections.** *One that does not help.* In the limit the sections of P₀ at v and at P₀v have the joint law of Y₁Y₀⁻¹ and Y₂Y₁⁻¹. So these two and their product all have the law M*. For the real pair every limit in (E) has the same property, with A₀ in place of P₀. So this property, added to the list in Section 4, does not give (E) either.

*One that the second imitation does not satisfy.* For a non-empty string x put x′ = (A₀|₁)⁻¹(A₀|₂)x. The real pair satisfies

A₀|_{2x} = A₀|_{1x′}·A₀|_{1x}.  (12)

Indeed A⁻¹B = A₀⁻¹σσA₀² = A₀, so x′ = A₀x. The left side is B|_x = A₀²|_x = A₀|_{A₀x}·A₀|_x, and A₀|_{1z} = A|_z = A₀|_z for non-empty z.

Now take P₀ in place of A₀, and a fair x = d(w) of length n. As P₀ = (dHd⁻¹, dKd⁻¹), we have x′ = dH⁻¹Kw. Write Y(z) for the section of d at z. As in (11), the three terms of (12) become in the limit Y(Kw)Y(w)⁻¹, Y(Kw)Y(H⁻¹Kw)⁻¹ and Y(Hw)Y(w)⁻¹. So (12) holds in the limit only if Y(Hw) = Y(H⁻¹Kw). The first colours of Hw and H⁻¹Kw are different, since H and K change the first colour, and by (6) the two strings agree from some place on. So the arguments of 9.5 and 9.6 apply to them, and we choose D in 9.6 such that (10) holds for this pair as well: given β, the two elements are independent with the law ν_β, which has no atoms. So the probability that the two sides of (12) have the same image in G_m has a limit for n → ∞, and this limit tends to 0 for m → ∞.

**Proposition 8.** The rules give P = σ(P, Q) and Q = σ(P², Q²). So the actions of P and Q on strings of length n determine those on strings of length n + 1, and for n = 1 both change the colour. A and B satisfy the same rules. ∎

## 10. The parity rules below a finite top

Sums of parities are taken modulo 2.

For a function t from the strings to {0, 1} let A_t be the map that keeps the first colour of a string z and changes its colour at place j ≥ 2 if and only if t(z₁…z_{j−2}) = 1. For r ≥ 0 consider the rules

t(1z) = t(z),  t(2z) = t(z) + t(A_t z)  for all |z| ≥ r.  (13)

The values at the strings of length at most r are the *top*. They are free, and they determine all other values. Let O_n be the set of strings z of length n with t(z) = 1.

*The real lengths.* Let t(z) be the parity of s_z(A). Then A_t = A₀ by Theorem 1. By (3) and (4), s_{1z}(A) = s_z(A) and s_{2z}(A) = s_z(B) = s_{A₀z}(A) + s_z(A). So (13) holds with r = 0 and t(∅) = 1. In particular O₁ = {1} and O₂ = {11}.

> **Theorem 9 (a top below which odd values die out).** Let t satisfy (13) with r = 2 and the top t(∅) = 1, O₁ = {1, 2}, O₂ = {12, 21}. Then the share |O_n|/2ⁿ tends to 0 exponentially. For n ≥ 100 the quotient of the shares at n + 1 and at n lies between 0.988831159681 and 0.988831159682.

So the parity rules below a finite top, even with an odd root, do not exclude that odd lengths die out. The same holds for positive integers with these parities at the top, if (13) is read with sums of integers.

*Proof (computer-assisted).* The file `code/top-table.txt` is an automaton with 979 states: for each state an output bit and the next states after 1 and after 2. Let t′(z) be the output after reading z from state 0. Two independent programs check exactly:

(i) t′ has the given top.

(ii) t′ satisfies (13) for all |z| ≥ 2. Read z colour by colour, and keep the states after z, 1z, 2z and A_{t′}z, the bit that says whether A_{t′} changes the next colour, and min(|z|, 2). The next bit is the output at the present z, since A_{t′} looks back two places. So the next tuple depends only on the tuple and the next colour. By induction on |z|, every string z leads to one of the tuples that can be reached from the start. So a check of these finitely many tuples proves (13) for all lengths. The tuple shows whether (13) holds. Only 39,791 tuples can be reached; (13) holds in all with |z| ≥ 2. As the top and (13) determine all values, t′ = t.

(iii) One state has the output 0 and leads only to itself. From every state a string of length at most 10 leads to it. So |O_n|/2ⁿ ≤ (1 − 2^{−10})^{⌊n/10⌋}.

(iv) Let w_n(i) be the number of strings of length n that lead from state i to the output 1. Then w₁₀₀(0) > 0, and for every i

2·988831159681·w₁₀₀(i) ≤ 10¹²·w₁₀₁(i) ≤ 2·988831159682·w₁₀₀(i).

As w_{n+1}(i) is the sum of w_n over the two next states, these inequalities pass to all n ≥ 100. Take i = 0. ∎

> **Proposition 10 (only two tops obey the first sum rule).** Let t satisfy (13) with r = 2; the seven values at the lengths 0, 1 and 2 are free. Put f(v) = t(v1) + t(v2) + t(v). Then f(1v) = f(v) and f(2v) = f(v) + f(A_t v) for |v| ≥ 2. So f = 0 everywhere if f = 0 at the strings of length at most 2. This holds for exactly two of the 2⁷ tops: the zero top and the real one.

*Proof.* A_t maps the two children of v to the two children of A_t v. So (13), at v, v1 and v2, gives the rule for f. Now let f = 0 at the strings of length at most 2. For a colour c, (13) gives t(1c) = t(1c1) + t(1c2) = t(c1) + t(c2) = t(c). As A_t permutes c1 and c2, also t(2c) = t(2c1) + t(2c2) = 0. Then f(1) = 0 gives t(2) = 0, and f(∅) = 0 gives t(1) = t(∅). So t(1) = t(11) = t(∅), and the other four values are 0. For t(∅) = 1 this is the real top, where f = 0 by (S1). ∎

The top of Theorem 9 has f(∅) = 1. So by (S1) no element of Ḡ has lengths with these parities.

> **Proposition 11 (no subtree with only even lengths).** For every string u there is a string w of length at most 2|u| such that s_{uw}(A) is odd.

*Proof.* Let s_{uw}(g) be even for all |w| ≤ D, with g ∈ Ḡ. We show that 2^{1+⌊D/2⌋} divides s_u(g). For D ≤ 1 this is clear. For D ≥ 2, (S1) and (S2) give

s_{u11} + s_{u21} = (3s_{u1} − a_{u1} + 3s_{u2} − a_{u2})/2 = 9s_u/2,

as s_u is even. All lengths down to depth D − 2 below u11 and below u21 are even. So by induction on D, for all strings u at once, 2^{⌊D/2⌋} divides both terms on the left, and the claim follows. (Divisibility is meant in ℤ₂.) Now 1 ≤ s_u(A) ≤ 2^{|u|}. So D = 2|u| is impossible. ∎

The proof uses only (S1), (S2), s_∅ = 1 and s_v ≤ s_{vc} ≤ 2s_v. So Proposition 11 also holds for the first imitation H, whose odd lengths die out. So this property does not exclude that odd lengths die out.

**What this section does not give.** Theorem 9 is not about the real lengths, and Propositions 10 and 11 give no positive lower limit for their odd share. Whether this share tends to 0 stays open, and so does (E).

## 11. Earlier work

The groups, the character, the two sum rules and the limit group defined by them are MacAulay's [Mac]. Fariña-Asategui [FA] studies the sections of Haar-random elements of self-similar profinite groups. Here the element is fixed and the vertex is random. We did not find Theorems 2, 4, 6 and 7 in a short search on arXiv and in our own notes on 24 December 2026; no database was used. Theorem 5 is a construction of a familiar kind, a cocycle over a measure-preserving map composed with the length homomorphism χ; we did not search for it. The identity (12) is the two rules written for sections and is elementary. For Section 10 we made no search.

`check.sh` tests the statements for small depths, with exact arithmetic except where the output says "sampled". Only the proof of Theorem 9 depends on it, through `code/check_top_a.py` and `code/check_top_b.py`.

## References

- [AE] J. Paglino, *Does almost every smooth sequence contain every smooth word?*, this repository, [measures/almost-every-row](../../measures/almost-every-row/NOTE.md), version 1. §1, Theorem 3.
- [DQ] J. Paglino, *Finite 2-quotients and finite actions of the run-length decoding group: the exact level*, this repository, [structure/decoding-group-quotients](../decoding-group-quotients/NOTE.md), version 2. §7, Lemma 10, Theorem D(a).
- [FA] J. Fariña-Asategui, *Cyclicity, hypercyclicity and randomness in self-similar groups*, arXiv:2411.11806. Theorem A(i).
- [Mac] N. MacAulay, *Group theory of the Kolakoski sequence*, arXiv:2605.14234. §§3.1, 3.5, Definition 13.
- [MC] J. Paglino, *MacAulay's conjecture on the groups of iterated run-length decoding*, this repository, [structure/macaulay-conjecture](../macaulay-conjecture/NOTE.md), version 2. Theorem 1.
