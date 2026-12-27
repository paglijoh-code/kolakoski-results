# A zero-one law for opposite-parity repeats, and Dekking's conjecture

**Author:** Johnny Paglino

*Version 6.1 (22 December 2026): Remark 1.2 was false as stated and is corrected; the last sentence of abstract item 1 and the list of results that use Input (11.0) are corrected. No theorem or proof has changed. Version 6.2 (23 December 2026): the scope of one quoted conjecture is corrected. Version 6.3 (23 December 2026): the length in Theorem 28(vi) is raised from 27 to 39, by a newer note. Version 6.4 (23 December 2026): four additions, Corollary 8.1 (after Theorem 8), Proposition 10.3 (after Remark 10.2), Remark 13.2 (after Theorem 39) and Remark 11.2(d), and one improved number, 1267 in place of 25 in Theorem 26(d). No earlier proof has changed. Version 6.5 (24 December 2026): 4096 in place of 1267 in Theorem 26(d) and Remark 11.2(d), with a third proof in §11.8. No earlier proof has changed. Version 6.6 (24 December 2026): Remark 8.2 (after Corollary 8.1) is added. No earlier statement or proof has changed.*

**Abstract.** Let X be the two-sided smooth hull over {1, 2} (the full Kolakoski shift) and Δ the pointed run-length derivative. Expand a single letter 2 repeatedly, choosing at each level which colour the new runs start with, and follow a path of descendants. Score a level when the centred block of radius M around the path occurs elsewhere in the same row at a position of the opposite parity, and count adjacent pairs of scored levels. Let Γ be the best density of such pairs that can be guaranteed against every choice of colours, in the limit of large radius. It was known in unpublished form that Γ > 0 would prove Dekking's conjecture that the Kolakoski sequence K contains every smooth word. We prove:

1. **Zero-one law (Theorem 1).** Γ is 0 or 1. Γ = 1 holds exactly when the only probability measure on the space of subshifts of X that is invariant under Y ↦ ΔY is the point mass at X (alternative I); equivalently, every Δ-invariant probability on X is carried by points with dense orbit. Otherwise there is one infinite colour string, the same for all radii, along which the best density of scored pairs (limsup in the height n at fixed radius M) tends to 0 as M → ∞.
2. **Where this sits.** Alternative I is implied by Dekking's minimality conjecture for X and implies Dekking's conjecture, and also that every Δ-periodic two-sided smooth word contains every smooth word. *It is a priori stronger than Dekking's conjecture*: no reverse implication is known (Corollary 1.1).
3. **One marker per scale (Theorem 2).** An explicit sequence of smooth words U_h, with no optimisation over paths, satisfies Γ = lim_h d(U_h), where d(U) is the worst-case fraction of expansion levels containing U. So it suffices for Dekking's conjecture to show, for arbitrarily large h, that U_h occurs in at least half the rows of every long enough expansion of a 2. A version with a Parikh-type rank, and an exact finite-graph form, are also given.
4. **Small radii (Theorem 3).** For radius M ≤ 4 the guaranteed score is at least n − 84 at height n ≥ 84 (computer-assisted: two exact graph identities).
5. **A second criterion (Theorem 4).** Let F_n(R) be the largest number of visits to one n-bit phase made by a smooth word of length at most R. If liminf_n log₂F_n(2ⁿ)/n < ½, then Dekking's conjecture holds. The proof uses the same minimising histories as Theorem 1.

Version 2 adds §9, *Complexity and periodic obstructions*:

6. **A complexity gap (Theorem 5).** Under alternative II some minimal subshift of X has, together with all its derivatives, at most s^{1.9884+o(1)} factors of length s (at most s^{1.8549+o(1)} with a published letter-frequency bound), while X has at least s^{2.515}. Hence alternative I is equivalent to a finite test with no prescribed word: for arbitrarily large s, every long enough stack of derivatives has at least half of its rows with s² distinct factors of length s.
7. **A complexity criterion (Theorem 6).** Let κ_min(n) be the least number of depth-n typed keys of a point of X, and p_min(ℓ) the least number of length-ℓ factors of a point of X. If κ_min(n) > 2^{(½+δ)n} for infinitely many n, Dekking's conjecture holds. This hypothesis follows from that of Theorem 4, and from limsup log p_min(ℓ)/log ℓ > θ* = 1.85513…; and limsup log p_min(ℓ)/log ℓ > 1.85487 already implies alternative I (both thresholds use a published letter-frequency bound).
8. **Periodic obstructions (Theorem 7, Propositions 9.1–9.3).** X contains a linearly recurrent point if and only if a finite cyclic graph condition holds, if and only if X has a proper linearly recurrent Δ-periodic subshift; each would give alternative II and an unbalanced invariant measure. Δ is topologically mixing on X. If every shift-invariant probability on X has mean letter 3/2, then X has no proper minimal Δ-periodic subshift at all; and a minimal Δ-periodic cycle is linearly recurrent if and only if it has no free step, if and only if it has linear complexity.
9. **A minimality criterion (Theorem 8).** X is minimal if and only if no minimal subshift of X has a continuous eigenvalue −1. Equivalently, every minimal subshift of X is closed under the exchange of the two letters (Corollary 8.1, added in version 6.4, with a third form in terms of pairs of phases in long tiles; it is a reformulation, not progress on minimality; Remark 8.2, added in version 6.6, has a finite table for single depths, which proves nothing for all depths).

Version 3 adds §10, *Rates, palindromes and a hitting formulation*:

10. **One target (Theorems 9–10).** Two explicit maps σ (shift) and Υ act on binary rays, the ray at a cut recording the letter after it and its first-child colours. Minimality of X, alternative I, N and the existence of a linearly recurrent point of X are equivalent, respectively, to: for every d, one cost at which every ray is mapped to a ray beginning with 1^d 2; such hits at a density-one set of costs, uniformly; a hit for each ray; and a finite orbit of one ray. X is minimal if and only if every minimal subshift of X contains arbitrarily long palindromes, and a minimal subshift with arbitrarily long palindromes has third derivative equal to the orbit closure of the centred Kolakoski point.
11. **Two growth rates (Theorem 11, Proposition 10.1).** The shortest and the longest n-fold expansions of a letter 2 have lengths λ₋^{n+o(n)} and λ₊^{n+o(n)}, where λ₋ and λ₊ are the least and the largest mean letter of a law fixed by the Palm derivative. λ₋ ≤ 3/2 ≤ λ₊, both lie in [1.49992, 1.50008], and if λ₋ = λ₊ then X has no proper minimal Δ-periodic subshift (in particular no linearly recurrent point). An exact recursion reduces the summability of the ratio of the two lengths to the discrepancies of expansions near the length extremes.
12. **Reformulations of λ₋ = λ₊ (Theorems 12–15).** A closed-path test on a graph with two edges per state, whose value Θ satisfies G/2 ≤ Θ ≤ 2G with G = log(λ₊/λ₋), and its finite truncations; one-sided finite certificates for each rate; a bounded ratio of the two lengths ⟺ a solution of one eigenvalue equation that is bounded above and away from zero; an entropy formula for λ₊; and two explicit witnesses, one of which any gap must produce.
13. **A self-similar measure (Theorems 16–17).** The lengths of the expansions of a 2 are the cylinder masses of the unique stationary law ν of an iterated function system with exact overlaps. The ratio of the two lengths is bounded exactly when the density of ν with respect to the fair measure is bounded above and below, and the two rates are equal exactly when ν has uniform local dimension 1. ν is either equivalent or singular to the fair measure, with a square-sum criterion.
14. **The entropy inequality for special laws (Theorems 18–20).** The inequality equivalent to λ₊ = 3/2 holds strictly for every reflection-symmetric law (whose mean excess cost is then at least 73/102), quantitatively near symmetry, for laws with positive transitions and memory variation δ_d with Σδ_d < ∞ and liminf 2^d δ_d = 0 (including positive finite-order Markov laws), and for stationary Markov laws of order at most two. It is sharp, so a proof in general must be exact at an extremal law, which numerically lies far from symmetry.

Version 4 adds §11, *Entropy, dimension, finite orbits and the residue of N*:

15. **The reference law (Theorems 21–22).** The margin in (10.8) equals an information-dimension deficit minus a relative entropy of incoming labels. The law whose incoming labels are independent with probabilities 3^{−k} (the candidate extremal law of version 3) has margin −(3/2)(log 2 − d(ν)), where d(ν) is the dimension of the length measure ν; it is the unique maximiser of the entropy ratio among laws whose state law is absolutely continuous with respect to ν, and every other ergodic law that ties or beats it has state law singular to ν. λ₊ = 3/2 holds if and only if the left end of the multifractal spectrum of ν is log 2, which forces d(ν) = log 2.
16. **A dimension bound (Theorem 23).** With a published computer-assisted passage bound as input, 0 ≤ log 2 − d(ν) ≤ 3.48·10⁻¹⁰; the margin of every ergodic law is bounded below by an explicit sibling charge.
17. **Tilts, an explicit law and a renewal identity (Theorems 24–25).** Tilting by powers of the tower length gives ergodic laws each of which is either the reference law or a strict violator of (10.8); (10.8) holds exactly when ν has full dimension and every tilt collapses to the reference law. With the same passage bound as input, an explicit law of full dimension misses a violation by 4·10⁻¹⁰ per unit cost. Full dimension of ν is equivalent to an exact renewal sum of sibling misalignments.
18. **Finite orbits (Theorem 26).** A finite (σ, Υ)-orbit, equivalently a linearly recurrent point of X, forces eventually periodic parities of the lengths of the expansions of a 2 along a periodic colour path; every finite orbit has at least 4096 rays (exact computation; 1267 in version 6.4, 25 before).
19. **N and its residue (Theorems 27–29).** N holds if and only if every Palm-fixed law has full support. If λ₋ = λ₊, N fails exactly when there is a proper subshift Y₀ = ΔY₀, minimal among closed shift- and Δ-invariant sets, not spatially minimal and with no continuous colour selector (W_N). Such a Y₀ has no Δ-fixed point and bounded palindromes, its colour-forcing radius has infinite moments of every order under every Palm-fixed law, its complexity is between (log n)-increments and n^{1+α} with α < log 2/log(3/2), colour prediction on it has an explicit error floor, and, if the summability condition (Σ) holds and Y₀ is spatially transitive, no Palm-fixed law on it predicts colours at a power rate.

Version 5 adds §12, *Addendum: the residue, version 5*, and Theorem 7′ in §9, with a correction in §9.7 (see the status paragraph of version 5):

20. **Key counts without LR points (Theorem 7′).** If X has no linearly recurrent point (true if λ₋ = λ₊), then for every point of X fewer than 2^{9C₀+1} heights have at most C₀ keys, so the key counts exceed (1/9 − o(1))·log₂ h outside a set of heights of density zero. This replaces the bound c·log n/log log n of earlier versions; the graphs are counted by an encoding through compressed prefix trees.
21. **Mass escape (Theorem 30, Propositions 12.1–12.2).** If the residue W_N has no Δ-periodic point and a Palm-fixed law on it predicts colours at a power rate R^{−β}, then almost all of the ancestor-tilted mass sits on types whose expansions are longer than the average by a factor n^c, for every c below β/α (sampling: ancestor-tilted type laws, averaged over ages). Two weaker obstructions hold for every Palm-fixed law on such a residue.
22. **Periodic points of the residue (Theorems 31–32).** W_N has no point of least Δ-period 1 or 2, its towers have no long alternating strings of first-child colours, and a reflection filter restricts the possible periodic histories. For any Δ-periodic point of X, a step between consecutive orbit closures has a continuous colour selector exactly when it has no fork, exactly when its input carries a continuous eigenvalue −1; in a cycle of the residue at most p − 2 of the p members carry one.
23. **Slow guessing (Theorems 33–35).** If a Palm-fixed law on W_N predicts colours slowly, its error survives revealing the exact ancestor key, the position in its tile and the answers on the best c·log₂k phase strings at most heights k (sampling: the Palm experiment). The cause is a finite obstruction: the graphs of the phases along one tile are pairwise non-isomorphic. It also forces at least (1/27 − o(1))·k log₂k legal phase strings at a 2 at height k (a count, no measure).

Version 6 adds §13, *Addendum: the central point and transitivity of residues* (see the status paragraph of version 6 in §13):

24. **The central point (Theorem 36, Corollary 13.1).** The orbit closure A_K of the centred Kolakoski point z_K is the whole hull X if and only if Dekking's conjecture holds; equivalently, for every d some image of the ray 1^∞ under the two ray maps begins with 1^d 2. So condition (c) of Theorem 27 at z_K is equivalent to Dekking's conjecture, which closes the caveat left after Theorem 27; no closure of L(K) under reversal is assumed.
25. **N as reachability (Theorem 37).** N holds if and only if every letter 2, with any infinite phase string, has among its descendants a letter 2 whose phase begins with any prescribed finite string; under N the number of generations needed is bounded uniformly.
26. **Transitivity of residues (Theorems 38–40).** A residue (a proper subshift Y = ΔY, minimal among closed shift- and Δ-invariant sets) is spatially transitive if and only if Y and its derivative share arbitrarily long words, if and only if they share markers of phases of unbounded depth; if not, Y is a disjoint union of clopen transitive pieces permuted in one cycle by the derivative, for every lag at which long words are shared. Every residue is spatially transitive if and only if, for each n, every long enough expansion of a 2 has two adjacent stages sharing a word of length n (a worst-case test on single towers).

Version 6.4 adds two computer-assisted statements in a finite range:

27. **Weakley's order for the first generations (Proposition 10.3).** Weakley's conjecture says that no bispecial smooth word of generation k is longer than one of generation k + 1. We prove this, with strict inequality, for all k ≤ 4229. The proof uses an exact enumeration of 22 generations and two computer-assisted results of companion notes: the bound for the discrepancy of smooth words in [DB] and the table for expansions of one letter in [TT].
28. **The test of Theorem 39 up to length 300 (Remark 13.2).** Every 26-fold expansion of a 2 has two adjacent stages with a common word of length 300. So for every point x of X, some two consecutive members of x, Δx, …, Δ²⁶x have a common word of length 300. This excludes no residue; it says that a residue which is not spatially transitive shares words of length 300 with its derivative.

None of these settles Dekking's conjecture, and we do not know whether Γ is 0 or 1.

**Status.** Every theorem is proved here. Theorems 1–3, Corollary 1.1 and Proposition 6.1 were refereed blind by one independent referee, and Propositions 2.1–2.2 by two; the minimising-history lemma (§3) and Theorem 4 were refereed blind twice (once in an earlier form, once in the form used here); no step was found wrong and no gap was found. All referee repairs are applied, in particular: the passage from positive mass to full mass by ergodicity (§4.1, §4.4); the scope of the uniform forcing statement (§3, (v)); the up-front statement that alternative I is stronger than Dekking's conjecture (abstract and Corollary 1.1); Dekking's exact convention for finite derivatives (§0.1); the trimming loss and margins in §7. The tile-embedding lemma (Lemma 0.3), which earlier versions of this argument used as an unproved input, is proved here; the proof was written and checked by the second referee of Theorem 4. The two descriptions of the minimising history (for X in Theorem 1, for K's hull in Theorem 4) come from two refereed write-ups of one argument; joining text is marked. Text added for readability that no referee saw is marked *[Not in the refereed version]*. `check.sh` reruns the computations.

**Status of version 2 (§9).** Theorem 5, Theorem 7, Propositions 9.1–9.3 and the proof of Theorem 8 given here come from one write-up, refereed blind once; Theorem 6, its computation (Appendix C) and a second proof of Theorem 8 come from an independent write-up, refereed blind once. No step was found wrong and no gap was found in a stated result. Repairs applied: the order of quantifiers, the single fixed history and the backward genericity in Lemma 9.5; the margin induction for the markers in §9.7; the output bits included in the graph count J(C₀); the order of the hypotheses in Theorem 6 (Theorem 4's hypothesis ⟹ (P) ⟸ (C), not "(C) is weaker"); the inputs of the second proof of Theorem 8 named exactly; and, on a referee's recommendation, the band form of Theorem 5(b), which upgrades the conclusion of Theorem 6 to alternative I. The two write-ups overlap in Theorem 8 and in Theorem 5(b) ⊇ Theorem 6; both are credited.

**Status of version 3 (§10).** Theorems 9–11, Proposition 10.1 and Lemma 10.4 come from one write-up (Lemma 10.4 from the write-up behind §9), Theorems 12–15 from a second, Theorems 16–17 and Proposition 10.2 from a third, and Theorems 18–20 from a fourth; each was refereed blind once. No step was found wrong. The referee of the third write-up found two gaps in stated proofs and closed both (Theorem 17(a) and (b) below), and one gap in a converse, which is omitted; no gap was found in the other three write-ups' results stated here. Repairs applied: the ray at a cut includes the letter after the cut, the convention under which (10.1) holds (the referee checked (10.1) numerically; §10.0, Lemma 10.1); the invariant and the bounded start of the growing double (Lemma 10.2); the interior-ancestor estimate in Theorem 9(iv) and the use of T-invariance of spatial minimality in Theorem 9(i); the exact scope of the exclusion in Theorem 11(c), and the remark that finite tables cannot decide whether λ₋ = λ₊; the lower bound G/2 ≤ Θ in Theorem 12(a); the closing argument through prefix agreement after l labels, the one-term truncation error and the repetition argument (§10.7); the one-sided certificates of Theorem 12(c), added on the referee's recommendation with the referee's proof; regular conditional laws and the use of Kac's formula in Theorem 14; the embedding of smooth words and the conditional fairness of colours in Theorem 15; the monotonicity of the extreme cylinder densities in Theorem 17(a), without which the proof gives only the square of the ratio; the referee's proof that ν ≪ 𝔪 implies 𝔪 ≪ ν, replacing an invalid symmetric argument (Theorem 17(b)); the injectivity of the maps χ_{k,i}; the exceptions to the exact two-fold overlap; the citations for Weakley's conjecture and for the {1, 3} substitution; in Theorems 18–20, the quantified size of the excluded neighbourhood of symmetry and the sharpness of (10.8) (Remark 10.3), the reason some section of ρ changes a letter, the choice of a starting prefix of positive mass, and the general forms of the cylinder identities in Theorem 20. Omitted: the converse of the discrepancy criterion in the third write-up (a gap; §10.9), its heuristic remarks on quasi-compactness and finite-type presentations, the fourth write-up's information-dimension identity and its consequences (correct, but not needed here) and its reformulation of the remaining case, results of the first write-up proved only at sketch level or not needed here, and the numerical tables of the write-ups.

**Status of version 4 (§11).** Theorems 21–29, Lemmas 11.1–11.2 and the new Remark 10.2 come from six further write-ups and from the fourth write-up of §10.10, each refereed blind once: Theorem 21 is the information-dimension identity of the fourth write-up of §10.10 (omitted in version 3), with its referee's added part (c); Theorem 22(a)–(c), Theorem 23 and Theorem 24 come from a fifth write-up and Theorem 22(b), (d), (e), Theorem 25 and Lemma 11.2 from a sixth (the two overlap in Theorem 22, with different proofs; we give the exact identity (11.7) of the sixth and the common-part argument of the fifth); Lemma 11.1 and Theorem 26 from a seventh; Theorems 27–28 from an eighth; Theorem 29 from a ninth; and Remark 10.2 from a tenth, with the fixes of its separate blind referee report applied (an unproved claim that the converse fails was withdrawn). No step of a stated result was found wrong. Gaps found by the referees: a least-period argument in a finite construction of the ninth write-up (kept only as a remark, marked; nothing depends on it), and several side claims, which are omitted. Repairs applied: the exact form and status of Input (11.0) (all row colours, j ≥ 28, the constant 3589, two programs at 50 ppm and a refereed rerun at 80 ppm); the reflection encoding of the chosen child in Theorem 24(b); the Markovisation and the fresh tail bits in Theorem 24(d); the wording "attained at (0, 0, 1) among other vertices" and the explicit domain in (11.23); the referee's strengthening of the tilts to a maximising family, with the resulting dichotomy (Theorem 24(a), (c), with the referee's proof); the boundary masses in the proof of (R); the extension of the uniqueness statement to every ergodic law whose state law is not singular to ν, and "not ≪ ν; an ergodic violator is ⊥ ν" in place of "singular" (Theorem 22(d), (e)); the statements about finite certificates and the chain of sufficient conditions (Remark 11.1(b), (c)); the cyclic index in Theorem 26(c); the remark that integrality alone excludes nothing (Remark 11.2(b)); the {1, 3} conclusion stated as depending on an underived description of the {1, 3} map (Remark 11.2(a)); the relation between Dekking's conjecture and (c) at z_K (Theorem 27); property (vii) of Theorem 28, added on the referee's recommendation; the length bound 27 in (vi), from Appendix B (39 since version 6.3, from word-frequencies); the incomparability of the members of a periodic cycle and a short route to z_K ∉ Y₀ (Theorem 29(b), (c)); the non-effectiveness of b_Y and α_Y; the operator-norm step in (11.17); and the citation of the existence of Palm-fixed laws. *New argument in this version, refereed separately and marked as such: Lemma 11.3, which replaces a closing argument of another write-up in the proof of Theorem 28(vii) and in Theorem 29(c), (g).* Omitted: the growth estimate of the fifth write-up for a hypothetical positive dimension deficit (correct, but long and not needed here) and its construction of the reference law in physical time; a first-order remark of the sixth write-up (its stated error term was wrong; the remark follows from (11.7)) and its numerical tables; a heuristic scan of the seventh write-up; a proposition of the eighth that only restates Theorem 28, and two incorrect side remarks about another write-up; and a bound of the tenth write-up's source on records of the length ratio.

**Status of version 5 (§12, Theorem 7′).** *[Added in version 5.]* Theorem 7′, Lemma 9.9 and Lemma 12.3(c) come from one write-up; Theorem 30, Remark 12.1, Propositions 12.1–12.2 and Theorem 31(a), (b) from a review of the residue; Theorem 31(c) and Theorem 32 from a second write-up; and Theorems 33–35, Lemma 12.3(a), (b) and Remarks 12.2–12.3 from a third. Each was refereed blind once. No step of a stated result was found wrong. Repairs applied: the hypothesis of Theorem 7′ stated as "X has no LR point" rather than as unconditional, the conclusion stated as a dichotomy for X as a whole and not point by point, and the implication from equal data to isomorphic graphs stated in Lemma 9.9(b); the wording "input member" and the absence of sub-selectors in Theorem 32; the case of offset 1 in Theorem 31(a), through the reflected residue RY; in Theorem 33, the equivalence of legal keys with positive type mass and the padded markers whose pads are actual letters; in Lemma 12.3(b), the vertex map t ↦ tail(t) and the edge of label 2 at every height, and the observation that the lemma needs only "no LR point"; the graph count of Lemma 12.3(c) through Lemma 9.9; the calibration of Theorem 35 (with an empty list it follows from Theorem 33; its content is the list budget) and the wording "a fraction tending to 1 of the heights", not natural density one; and the least-period argument of the finite model of Remark 12.3, proved for that variant. *Correction:* §9.7 said that the labels along any path of the key graphs have no three equal in a row; this is false, and only images σⁿ(v), which are tile words, are used (corrected in place, marked). The count J(C₀) and the bound c·log n/log log n in the last sentence of Theorem 7 are replaced by Lemma 9.9 and Theorem 7′ (marked). Omitted: further results of the review (spectral and selector statements beyond Theorem 32, and side estimates), a lemma of the second write-up on minimal chains, which is known, and two of its other statements (on all periodic points of X and on the rays of a periodic tower), which are not kept here, the losses of a periodic cycle, its computation beyond Appendix F, and from the third write-up a bound on the depth of disputes, a gap-mass estimate and a spatial consequence (the referee's remarks on the block indexing and the gap tail concern these omitted parts). Every probabilistic statement in §12 names its sampling law.

**Status of version 6.4.** *[Added in version 6.4.]*
- *Corollary 8.1.* An AI reader who had not written it proved the corollary first and then read its proof line by line. The reader found no error in the mathematics; the repairs of wording that the reader asked for are applied. The least N for h ≤ 8 were confirmed by programs that share no code with `code/collisions.cpp`: for h ≤ 7 by one program, for h = 8 by one program at the heights 21 and 22 and by another at the heights 23, 24 and 25.
- *Proposition 10.3.* An earlier write-up proved the order for k ≤ 2763, with other estimates for the added letters. An AI referee read it, found it correct and pointed out that exact lists for more generations extend the range. The proof given here is shorter and was written anew. The strips of step 2 and the whole of steps 3 and 4 follow the earlier write-up; the simpler bound (10.27) and the numbers are new. A second AI referee, who had not written it, rebuilt this proof, read it line by line and found no error. The lists for k ≤ 22 agree with those of separately written programs of both referees, and the second referee repeated the arithmetic. The certificates it imports are not rerun here.
- *Theorem 26(d) with 1267, and Remark 11.2(d).* The method and the number for the maps σ and R come from an unpublished write-up; a second AI reader rebuilt the argument, and two programs without common code gave 1267. The same search for σ and Υ, which is what Theorem 26(d) needs, is new here. An AI referee who had not written them read the second proof of Theorem 26(d) and Remark 11.2(d) and found no error in the mathematics; the one repair of wording is applied. The referee's own program gave the same numbers of words for both searches at M = 400. For σ and Υ the bound 1267 itself rests on one program, `code/closed_ray_sets.cpp`.
- *Remark 13.2.* The deduction and the first program were read by an AI referee, who confirmed H(n) for n = 22, 45, 63 and 94 with a program of their own. Two programs without common code gave the same count at every height for n = 300. The text as it stands here was read by a second AI referee, who found no error and confirmed H(n) for n = 63, 94, 136 and 137 with another program.

**Status of version 6.5.** *[Added in version 6.5.]*
- *Theorem 26(d) with 4096.* The third proof uses Lemma 2(c) of [parity-columns], which is computer-assisted (two programs, one author). The proof was read by one AI reader who had not written it, who found no error and did not repeat the complete computations.

**Status of version 6.6.** *[Added in version 6.6.]*
- *Remark 8.2, reading.* An AI reader proved part (i) by hand. A second AI reader, who had written neither the remark nor the programs, then rebuilt the whole remark by hand: both inequalities, the equivalence, the recursion, the stopping rule and the arithmetic. This reader found no error in the mathematics and asked for repairs of wording and of this status, which are applied. The reader also read both programs and rebuilt the proof of the reversal lemma (Lemma G.1), but ran no program. The text after the repairs, with Lemma G.1 in its present wording, was read once more before release by the AI tool that coordinates this repository, not by an independent reader.
- *Remark 8.2(ii).* The recursion and the first program, `code/exact_forks.cpp`, come from one AI tool. An AI reader checked the recursion by hand and read the program line by line. Another AI tool wrote a second program, `code/exact_forks_reversal.cpp`. It uses the same crossing maps and decides each candidate by a scan of the whole tile, as the first does. But it keeps no lists for tiles over 1 and stores no exit columns. Before the scan it makes only one lookup, for the leading 2 of the first or second row, and it uses a reversal symmetry, proved in Appendix G. Its counts agree with those of the first program in every row for t = 5, …, 13, and its lists of last survivors agree for t = 12 and 13. **The two programs share the crossing maps and the principle of the scan, so they are not two independent methods.** For t ≤ 3 all rows, and for t = 4 the rows up to depth 9, were also counted by a direct expansion of all tiles, without the crossing maps; the same direct expansion confirmed one string of the last nonempty row for every t ≤ 15. For t ≤ 7, `code/collisions.cpp` gives the upper bounds D(t) ≤ N(t + 1) − t − 1, a separate check of the upper bounds only. The empty rows for t = 14 and 15 rest on the second program alone.

**Disclosure.** Developed with the assistance of AI research tools; all proofs were checked by independent blind review and all computations rerun, except as stated in the status of versions 6.4, 6.5 and 6.6.

**Prior art.**
- *Dekking's conjectures.* Dekking conjectured that every smooth (C^∞) word occurs in K [De95], and, for the full Kolakoski shift X, that it is minimal and uniquely ergodic: "Dekking conjectured that the spaces X and Σ are strictly ergodic; namely, minimal and uniquely ergodic" [MWW, p. 1]. Mitchell, Walton and Whittaker call minimality "a crucial barrier" and note that even topological transitivity of X is open; they prove that X is chain mixing [MWW, p. 1–2, Theorem A]. Cassaigne and Henry conjecture that over mixed alphabets every smooth sequence contains every smooth word [CH, Conjecture 1.16]; for {1, 2} this implies minimality of X. Over {1, b} with b divisible by 8 the conjecture is false ([relatives/mixed-alphabets](../../relatives/mixed-alphabets/NOTE.md)); for {1, 2} it is open. Henry's thesis states the same conjecture and says of it: "Nothing is known about this conjecture" [He, p. 89, Conjecture 7.0.1]; the thesis does not consider the two-sided hull or its minimality. Cassaigne and Henry also show that if K is uniformly recurrent and omits a smooth word then K is linearly recurrent and morphic [CH, Theorem 1.40(ii)].
- *Same-parity alphabets.* There the analogue of alternative II holds, so the zero-one law is decided by the parity of the alphabet. Over {1, 3}, the smooth sequence E((13)^ω) is fixed by D² [He, Prop. 6.1.12], uniformly recurrent [He, Cor. 8.1.4] and misses the smooth word 33 [He, Ex. 7.1.7], so its orbit closure is a proper minimal subshift Y with Δ²Y ⊆ Y; every smooth sequence over a same-parity alphabet is uniformly recurrent [He, Theorem 8.1.5]. Jamet, Marcovici, Poirier and de la Rue split the {1, 3} smooth hull into subshifts X_τ indexed by the type sequence of the derivatives [JMPR, Definition 2.11, Proposition 2.14]; a constant τ gives a proper subshift mapped into itself by the derivative.
- *Lifting both parities.* The step "a word that occurs at both parities in the derivative gives both the word and its complement upstairs" (used in §4.3 and §4.4) is, for one-sided smooth sequences, Henry's Lemma 8.2.2(iii), with a bounded-gap version in Lemma 8.2.2(v) [He, p. 111].
- *Minimality of S-adic systems.* X carries an S-adic-type structure: the derivative is conjugate to a shift on codings by staggered substitutions [MWW, Prop. 3.1]. For S-adic words, minimality is equivalent to a weak primitivity of the directive sequence [BD, Theorem 5.2]. Alternative I is a density version of such a primitivity condition, required against every directive sequence (Remark 1.2); we know no S-adic result of this measure-theoretic kind.
- *Smooth words and their factors.* L(X) is the set of smooth words [MWW, Lemma 2.3], [CH, Theorem 1.30] (one-sided). The proof of the tile-embedding lemma (Lemma 0.3) is the usual induction on height used there; we found the tile form (a factor of an expansion of one letter, for prescribed colours) stated nowhere.
- *Own earlier work.* The rank and the key-forcing lemma are from our note [OM]. The opposite-parity score, Γ and its finite-height form (§2) are from the author's unpublished work and are proved here in full.
- *Complexity and recurrence (§9).* The factor complexity of smooth words is Ω(n^{2.7095}) and O(n^{2.7095+0.00023}) [CH, Thm 1.31, Cor. 1.38]; Theorem 5(a) is a weaker self-contained bound. The band (9.0) is from the letter-frequency bound [CH, Prop. 5.1]. Cassaigne and Henry prove that if K is uniformly recurrent and omits a smooth word, then K is linearly recurrent and morphic [CH, Thm 1.40(ii)]; Theorem 7 and Proposition 9.3 are statements of this kind for arbitrary points and minimal subshifts of X. Over same-parity alphabets the Δ-periodic smooth sequences are linearly recurrent and every smooth sequence has linear complexity [He, Cor. 8.1.4, Thm 8.1.6]; the {1, 3} contrast in Remark 9.1 is from Henry's thesis. The proof of Theorem 8 is the two-sided form of Henry's induction on word length with the both-parity lifting [He, Lemma 8.2.2, proof of Thm 8.1.5]. Mitchell, Walton and Whittaker prove chain mixing of (X, S) [MWW, Theorem A]; we found no statement about mixing of Δ.
- *Rates, palindromes and the length measure (§10).* The inequalities λ₋ ≤ 3/2 ≤ λ₊ and the fair mean 2(3/2)^{n−1} of the lengths of expansions of a 2 are elementary (complementary last colours). Weakley's conjecture on bispecial lengths [We], [CH, Theorem 1.23, Conjecture 1.24], which we read only through [CH], implies a bounded ratio of these lengths, and a bounded ratio is equivalent to a bounded ratio of the extreme bispecial lengths of one generation (Remark 10.2; we found no statement linking the generations of [CH, Definitions 3.1, 3.9, 3.11] to expansions of a 2); the normalisation of (10.9) is the fair-average identity behind [CH, Theorem 1.31], so Theorem 16(b) is its measure-theoretic form. The point z_K is the classical two-sided fixed point built from K. The {1, 3} substitution of §10.11 and its Perron root are Baake and Sing's [BS]; the same-parity comparison is from Henry's thesis [He]. Uniqueness of the stationary law uses the backward-iteration principle [Le], [Hu]; singularity of distinct Bernoulli measures is Kakutani's theorem [Ka]; the martingale facts are standard [Du].
- *Entropy, dimension, orbits and the residue of N (§11).* Input (11.0) is the computer-assisted passage bound of our note [DB, Lemma 2, Theorem A], in interval form [BK, (10)]. For finite conformal iterated function systems, Feng and Hu prove exact dimensionality of projections of ergodic measures and the formula dim = h/χ with a projection entropy [FH]; Theorem 22(b) is the same statement for the countable symbolic system of Theorem 16, proved directly, and the equality of pointwise and entropy dimension follows the standard argument [FLR]. Cube-freeness of smooth words, used in Theorem 29, is Carpi's theorem [Ca] (cited, not re-checked here). Remark 11.3(b) uses Shen's strongly connected phase graph and its Euler circuits [Sh, Definition 2.2, Theorem 2.3, Proposition 3.5]. That a failure of N gives a proper T-fixed subshift, the forms (c) and (d) of Theorem 27, the growing-radius voting bound (11.30) and the use of atoms of type laws for biased laws are from the author's unpublished work; the referee of Theorems 27–28 found no treatment of proper Δ-invariant subshifts, or of Palm-fixed laws on them, in the literature notes we keep.
- *The residue, version 5 (§12).* *[Added in version 5.]* Palm-fixed laws on proper Δ-invariant subshifts, the decorated identity (12.1) and the types are those of §11.10. The encoding of maps of the binary tree through compressed prefix trees (Lemma 9.9) is standard in kind; we found the count 2^{9r} for the phase graphs stated nowhere. The integrality argument in Lemma 12.3(b) is the mechanism of §9.7 and Theorem 11(c) (spectral radius a non-integral rational). Continuous eigenvalue −1 and continuous selectors are those of Lemma 9.4 and Theorem 8.
- **New, to our knowledge:** Theorem 1 and Corollary 1.1, Theorem 2, Theorem 3, Theorem 4 and Proposition 6.1; in version 2, Theorems 5–8 and Propositions 9.1–9.3 (for version 2 we rechecked our reading notes on [CH], [He], [MWW] and [JMPR]; no new search was run); in version 3, Theorems 9–20 and Propositions 10.1–10.2, except as stated in the previous items (for version 3 no systematic search was run; the referee of Theorems 16–17 knew of no such statement in [CH], [BS], Dekking's papers or the literature on random substitutions); in version 4, Theorems 21–29, Lemmas 11.1–11.3 and the link between Weakley's conjecture and the length ratio in Remark 10.2, except as stated in the previous items (Theorem 27(b) is new but elementary; for version 4 no systematic external search was run beyond the referees' checks against [CH] and our reading notes); in version 5, Theorem 7′, Lemma 9.9 and Theorems 30–35 with Propositions 12.1–12.2 and Lemma 12.3, except as stated in the previous items (for version 5 no systematic external search was run; a lemma of the second write-up behind §12 on minimal chains is known and is omitted); in version 6.4, Proposition 10.3, Remark 13.2 and the number in Theorem 26(d). We found no finite range for Weakley's conjecture in [CH], which says that computations suggest the conjecture; we have not read [We], and no systematic external search was run for version 6.4. Searches: arXiv API (all fields "kolakoski", newest 60; "smooth words"; S-adic minimality), the full texts of [MWW] v2, [CH] v6, [JMPR], [He], [BD], and our reading notes on the sources in the references.

---

## 0. Setting

### 0.1 Words, smooth words, the hull

Words are over {1, 2}; C is the complement 1 ↔ 2. For a finite word w with run lengths r₁, …, r_m (all at most 2) the **finite derivative** D(w) is defined by Dekking's convention: D(ε) = ε; if m = 1 then D(w) = 2 when r₁ = 2 and D(w) = ε when r₁ = 1; if m ≥ 2 then D(w) = (r₁, …, r_m) with r₁ deleted if r₁ = 1 and r_m deleted if r_m = 1. A word is **smooth** if D^k(w) is defined (all runs of length at most 2) for every k. (Deleting both boundary runs regardless of their length gives a strictly larger class, 20 words of length 6 instead of 18, for which Dekking's conjecture is false.) Factors of K are smooth [De95]. **Dekking's conjecture** is that every smooth word is a factor of K.

X is the set of x ∈ {1, 2}^ℤ all of whose finite factors are smooth (the two-sided smooth hull, or full Kolakoski shift); L(X) is the set of smooth words [MWW, Lemma 2.3]. S is the left shift. Every point of X has runs of length 1 or 2 and contains both letters. X_K ⊆ X is the set of points all of whose factors occur in K; L(X_K) ⊆ L(K) [OM, §0].

The **pointed derivative** Δx is the sequence of run lengths of x, with the run containing position 0 given index 0. Δ maps X into X and X_K into X_K, is uniformly continuous (Δx on [−r, r] depends on x on [−2r−3, 2r+3)), and maps the S-orbit of x onto the S-orbit of Δx.

**Expansions.** For z ∈ X and b ∈ {0, 1}, E_b z places runs of lengths z_k (k ∈ ℤ) consecutively with alternating colours, the run for z₀ starting at 0 with colour 1 + b. For finite words, E_a(v) (a ∈ {1, 2}) is the word with runs of lengths v₁, v₂, … and letters a, 3 − a, a, ….

**Lemma 0.1 (lifts).** For z, z′ ∈ X: Δz′ = z if and only if z′ = S^s E_b z for some b ∈ {0, 1} and 0 ≤ s < z₀. If CY = Y for a subshift Y, both E₀z and E₁z = C E₀z lie in Y whenever one does. Also E_b z ∈ X for z ∈ X, so ΔX = X.

*Proof.* The origin of S^s E_b z lies in the run for z₀, at offset s. Conversely shift z′ to the start of the run containing 0. The finite derivative of a factor of E_b z is a factor of z, so it is smooth. ∎

### 0.2 Tile words and the tile-embedding lemma

For a letter c and bits b = b₁…b_h put W₀(c) = c and W_h(c; b₁…b_h) = E_{1+b_h}(W_{h−1}(c; b₁…b_{h−1})) (the **tile word**). If the run of K with index i + 1 has length c = K_{i+1}, then K[P^h(i), P^h(i+1)) = W_h(c; i, P(i), …, P^{h−1}(i) mod 2), where P(i) = K₁ + … + K_i; the pair (c; b) is the **typed key** of depth h at cut i [OM, §0].

*Concatenation rule.* E_a(xvy) = E_a(x)·E_{a′}(v)·E_{a″}(y), where a′ is a flipped |x| times and a″ is a′ flipped |v| times. If x ≠ ε the last letter of E_a(x) is 3 − a′; if v ≠ ε the first letter of E_{a″}(y) is opposite to the last letter of E_{a′}(v).

**Lemma 0.2 (interior re-embedding).** If v is a factor of a tile word W_h(c; b), then for some a ∈ {0,1}^h the tile word W_{h+4}(2; 0000a) can be written x·W_h(c; b)·y with x, y nonempty.

*Proof.* W₄(2; 0000) = 12211 =: U. Let q = 1 if c = 2 and q = 3 if c = 1, so U[q] = c with 0 < q < 4. Put V₀ = U, I₀ = [q, q+1). Given V_{j−1}[s, e) = W_{j−1}(c; b₁…b_{j−1}) with s ≥ 1 and e < |V_{j−1}|, choose a_j ≡ b_j + s (mod 2) and V_j = E_{1+a_j}(V_{j−1}). By the concatenation rule the block expands starting with colour 1 + b_j, so to W_j(c; b₁…b_j), and the expansions of the nonempty words on either side are nonempty. After h steps V_h = W_{h+4}(2; 0000a₁…a_h). ∎

**Lemma 0.3 (tile embedding).** Every smooth word w is a factor of a tile word W_h(c; b) with h ≥ 4.

*Proof.* Induction on |w|; w = ε is trivial. If D(w) = ε and w ≠ ε, then w ∈ {1, 2, 12, 21}, each a factor of 12211 = W₄(2; 0000). Otherwise v := D(w) is smooth and |v| < |w| (|D(w)| ≤ m ≤ |w|, and m = |w| forces r₁ = 1 to be deleted). By induction and Lemma 0.2 there is a tile word T = W_h(c; b) = xvy with x, y nonempty. Let α be the first run of w if m ≥ 2 and it has length 1, and α = ε otherwise; β likewise at the end. The runs of w between α and β have lengths v and alternate; let γ be the letter of the first. So w = α·E_γ(v)·β, where α, if present, is the letter 3 − γ and β, if present, is opposite to the last letter of E_γ(v). Choose b′ with 1 + b′ flipped |x| times equal to γ. Then E_{1+b′}(T) = E(x)·E_γ(v)·E(y) = W_{h+1}(c; b, b′), with E(x) nonempty ending in 3 − γ and E(y) nonempty beginning with the letter opposite to the end of E_γ(v). So w is a factor of W_{h+1}(c; b, b′). ∎

**Corollary 0.4.** (a) *If K contains every typed key of every depth, then Dekking's conjecture holds.* (b) For every smooth w there is h₀ such that for every h ≥ h₀, w is a factor of W_h(2; b) for some b.

*Proof.* (a) If some smooth w is not in L(K), take W_h(c; b) ∋ w by Lemma 0.3; if (c; b) occurred at a cut i of K, the tile K[P^h(i), P^h(i+1)) would contain w. (b) By Lemma 0.3 and Lemma 0.2, w is a factor of some W_{h₀}(2; b). W_k(2; 1^k) begins with the letter 2 for every k (2 → 22 → 2211 → …), so W_{h₀}(2; b) is a prefix of W_{k+h₀}(2; 1^k b). ∎

### 0.3 Phases, rank and key forcing

For an h-bit string (β, t) (first bit β) and a letter c put g_c(β, t) = (1 − β, g_{1+β}^c t), with the empty string fixed, and g_W = g_{W_{l−1}} ∘ … ∘ g_{W₀} for a word W [OM, §1]. On two bits,

  g_W(β, τ) = (β + d₁ + d₂, τ + d₁) mod 2, where (d₁, d₂) = (#1, #2 in W) mod 2, (0.1)

and (d₁, d₂) ↦ (d₁ + d₂, d₁) is invertible on F₂².

*Phases along lifts.* A **first-child path** is a sequence z_j ∈ X with z_{j+1} = E_{b_{j+1}} z_j; its **phase string** at cut 0 is (b₁, …, b_n). Recentring at a cut m (following the start of the run expanding the letter after the cut) gives a first-child path from S^m z₀; its phase string is the **phase at cut m**. Then the phase at cut m is g_{z₀[0,m)} applied to the phase at cut 0. (By recentring it suffices to take m = 1, and induct on n: if c = z₀[0] and b = b₁, the run expanding z₀[0] is [0, c) with colour 1 + b, so the next run starts at c with colour 2 − b, the first bit becomes 1 − b, and the remaining bits are the phase at cut c of (z₁, …, z_n), which by induction is g_{1+b}^c(b₂, …, b_n); this is g_c(b, (b₂, …, b_n)).) The letter c = z₀[m] with phase b at cut m expands after h levels to the tile word W_h(c; b). For an arbitrary chain of lifts the same holds after shifting the lifts to run starts (Lemma 0.1).

**Rank** [OM, §2]. B₀ is the set of words containing both letters; V ∈ B_{s+1} if V contains two pairs of occurrences of equal factors, each repeated factor in B_s, whose return vectors (#1, #2 between the two starts) mod 2 are linearly independent. The two pairs may repeat different factors. r(V) is the largest s with V ∈ B_s (−1 if V is unmixed); it is monotone under containment. For a subshift Y put r(Y) = sup{r(V) : V ∈ L(Y)} ∈ {0, 1, …, ∞}.

**Lemma 0.5 (key forcing)** [OM, proof of Lemma 2.1]. If r(V) ≥ 2^h − 1, then for every entering phase t ∈ {0,1}^h and every key (c; s) of depth h there is a position p of V with V[p] = c and g_{V[0,p)} t = s. In particular (§0.3, phases along lifts) if V occurs in a point y and y has h levels of lifts, every tile word W_h(c; s) occurs in the h-th lift. Consequently, if K misses a typed key of depth h, every factor of K has rank at most 2^h − 2 [OM, Lemma 2.1].

(The proof in [OM] shows D(V) = ∅ for V ∈ B_{2^h−1}, where D(V) is the set of initial strings t, arbitrary, for which the key occurs nowhere in V.)

### 0.4 The space of subshifts

For a closed set Z ⊆ X with ΔZ ⊆ Z (we use Z = X and Z = X_K) let 𝒮_Z be the set of subshifts (nonempty closed S-invariant sets) Y ⊆ Z, with the Hausdorff metric: d_H(Y, Y′) < 2^{−l} iff L_{2l+1}(Y) = L_{2l+1}(Y′). 𝒮_Z is compact. **T(Y) = ΔY** maps 𝒮_Z continuously into itself (L_{2r+1}(ΔY) is a function of L_{4r+7}(Y)), and so does Ψ(Y, z) = (ΔY, Δz) on the closed set 𝒮*_Z = {(Y, z) : z ∈ Y}. TX = X by Lemma 0.1. A **stationary subshift law** is a T-invariant Borel probability on 𝒮_Z. Membership of a fixed word in L(Y) is clopen in Y. O(z), the orbit closure of z, is a Borel map with O(Δz) = T O(z). The function

  f(Y) = Σ_{s≥1} 4^{−s} p_Y(s), p_Y(s) = number of factors of length s,

is continuous and strictly increasing under strict inclusion. *Free steps.* In a sequence with ΔY_{i+1} = Y_i, step i is **free** if C Y_{i+1} = Y_{i+1}; by Lemma 0.1, step i is free if and only if both E₀z, E₁z lie in Y_{i+1} for every z ∈ Y_i.

(Proofs. Compactness: for each l there are finitely many possible L_l(Y); a diagonal subsequence has eventually constant L_l for every l, and the limit language is factorial and extendable, hence the language of a subshift of Z (König). Continuity of T and Ψ follows from the collar bound for Δ. O is Borel because "u occurs in z" is open, and O(Δz) = T O(z) because Δ is continuous and maps orbits onto orbits. p_Y(s) is locally constant and p_Y(s) ≤ 2^s, so f is continuous; subshifts are determined by their languages, so f is strictly monotone.)

---

## 1. Statements

### 1.1 The score and Γ

Fix a binary string t = t₀t₁… . Put W₀ = 2 and W_{j+1} = E_{1+t_j}(W_j), so W_j = W_j(2; t₀…t_{j−1}); number positions from 0, and let P_j(i) = Σ_{a<i} W_j[a]. The children of position i of W_j fill [P_j(i), P_j(i+1)) in W_{j+1}. A **path** starts at i₀ = 0 and takes any child: P_j(i_j) ≤ i_{j+1} < P_j(i_j + 1). At radius M ≥ 1, e_j = 1 if the block W_j[i_j − M, i_j + M] fits in W_j and equals W_j[p − M, p + M] for some p of the opposite parity (also fitting); otherwise e_j = 0. Put

  S_M = Σ_{j=0}^{n−2} e_j e_{j+1},
  C_M(n) = min_t max_{paths} S_M,  A_M(n) = min_t max_{paths ending at a 2 in W_n} S_M (n ≥ 2),
  Γ = lim_{M→∞} limsup_{n} C_M(n)/n.

The maximising player sees all of t[0, n) before choosing the path. By Proposition 2.1, Γ = inf_M sup_{H≥2} A_M(H)/H, so Γ > 0 holds if and only if

  **(F)** there is δ > 0 such that for every M there is H ≥ 2 for which every H-bit string has a path ending at a 2 with S_M ≥ δH.

### 1.2 Results

**Theorem 1 (zero-one law).** Exactly one of the following holds.

- **I.** δ_X is the only stationary subshift law on 𝒮_X. Then for every M, uniformly over all strings t, every path through position 3 of W₇ has S_M = n − o_M(n); a terminal 2 can be ensured by starting the path at an interior 2 of W_d for a fixed large d. In particular Γ = 1.
- **II.** Some stationary subshift law gives positive mass to proper subshifts. Then there is one infinite string t with

  lim_{M→∞} limsup_n max_{paths in t[0, n)} S_M/n = 0. (1.1)

  In particular Γ = 0. The string comes from a generic history of an ergodic minimising law (§3) and does not depend on M or n.

Hence Γ ∈ {0, 1}, (F) is equivalent to alternative I, and (F) with δ fixed to any value in (0, 1) is equivalent to (F).

**Corollary 1.1 (where alternative I sits).** Write N for "no proper subshift Y ⊊ X has ΔY ⊆ Y". Then

  X minimal ⟹ I ⟺ I′ ⟺ Γ = 1 ⟺ (F) ⟹ N ⟹ Dekking's conjecture,

where **I′** says that every Δ-invariant Borel probability on X is carried by points with dense S-orbit. Moreover I implies that every two-sided smooth word x with Δ^p x = x for some p ≥ 1 has dense orbit (contains every smooth word), and that X is topologically transitive. No reverse implication of the last two arrows, or of the first, is known. So the route through Γ cannot prove Dekking's conjecture without proving the stronger statement I. Over {1, 3} the analogue of II holds (Prior art).

**Remark 1.2.** *[Not in the refereed version.]* For comparison, X is minimal if and only if for every smooth U there is h₀ such that U is a factor of W_h(2; b) for every h ≥ h₀ and every b ∈ {0,1}^h. (Only the tiles of a 2 can be used: W_h(1; 0^h) = 1 for every h. If W_h(2; b) omits U for some b at infinitely many h, centred limits of these tiles, whose lengths grow uniformly in b (§4.2), give a point of X omitting U. Conversely, the h-th derivative of any point of X contains a 2, since 111 does not occur, and the point contains the tile W_h(2; b) of that 2, hence U.) Alternative I asks only that U occur in a fraction 1 − o(1) of the rows W_j(t), for every t (Theorem 2, (4.2)). Another form of minimality, with pairs of phases in the place of U, is Corollary 8.1.

**Theorem 2 (one marker per scale).** For a finite word U let

  d(U) = lim_n min_t n^{−1}·#{0 ≤ j < n : U is a factor of W_j(t)}.

(a) There is an explicit sequence of smooth words U_h (§5.2) with Γ = lim_h d(U_h). Consequently (F), and so alternative I, is equivalent to: for arbitrarily large h there is a finite H = H(h) ≥ 2 such that every H-bit string t gives

  #{0 ≤ j < H : U_h is a factor of W_j(t)} ≥ H/2. (1.2)

The fraction ½ can be replaced by any fixed number in (0, 1).
(b) With D_s(n) = min_t n^{−1}·#{0 ≤ j < n : r(W_j(t)) ≥ s}, Γ = lim_{s→∞} lim_n D_s(n).

**Theorem 3 (radius at most four).** For 1 ≤ M ≤ 4 and n ≥ 84, n − 84 ≤ A_M(n) ≤ n − 1. The path can be taken on letters 2 from level 82 on.

So (F) holds with H = 168 and δ = ½ simultaneously for M ≤ 4; the proof (§7) is computer-assisted and independent of Theorems 1 and 2.

**Theorem 4 (a second criterion).** For n, R ≥ 1 let

  F_n(R) = max #{p ∈ {0, …, |W|} : g_{W[0,p)} y = t},

over smooth words W with |W| ≤ R and y, t ∈ {0,1}^n (visits to the phase t, both ends counted). If

  liminf_{n→∞} log₂ F_n(2ⁿ)/n < ½,

then Dekking's conjecture holds. More precisely, if the ranks of factors of K are bounded, then F_n(R) ≥ (⌊R⌋ + 1)·2^{−qn−o(n)} for all n, R, with q ≤ ½ and o(n) independent of R.

F_n(R) is a quantity of the finite smooth language alone. The o(n) term is ineffective, so no finite computation of F_n can verify the hypothesis, and we do not know whether the hypothesis can ever hold.

**Remark 1.3 (not proved here).** Unpublished work of the author indicates that the hypothesis of Theorem 4 would also imply that Dekking's measure ν_sym on X (see [SH, §0]) is ergodic: if ν_sym were not ergodic, a smooth word of length at most 2ⁿ would visit some n-bit phase more than 2^{0.59n} times for all large n. The argument uses results that are not published, and we do not rely on it. It indicates that Theorem 4's hypothesis is at least as hard as ergodicity of ν_sym.

---

## 2. The finite-height form

### 2.1 Endpoints, concatenation, limits

**Proposition 2.1.** (a) For n ≥ 2, C_{M+2}(n) ≤ A_M(n) ≤ C_M(n). (b) For n, m ≥ 2, A_M(n + m) ≥ A_M(n) + A_M(m). (c) a_M := lim_n A_M(n)/n = sup_{H≥2} A_M(H)/H exists, and

  Γ = lim_M limsup_n C_M(n)/n = lim_M liminf_n C_M(n)/n = inf_M sup_{H≥2} A_M(H)/H. (2.1)

*Proof.* At n ≥ 2, W_n contains a 2 (|W₁| = 2, lengths never decrease, and adjacent parents emit opposite colours), so the maximum defining A_M(n) is not empty.
(a) Take a path of maximal score at radius M + 2. Within distance 2 of its endpoint there is a 2 (no 111). Move there and trace ancestors: the parent map is 1-Lipschitz, so the central site moves by d_j with |d_j| ≤ 2 on each row. Move each witness p to p + d_j; the new radius-M blocks are sub-blocks of the old matching blocks, both fit, and the parity difference is unchanged. All scored pairs survive. The right inequality is restriction.
(b) Fix t. Take a path through the first n levels ending at a 2 with score ≥ A_M(n). Its descendants form an m-level expansion of one 2 with some m-bit string (the global bit flipped by the parity of the left boundary). Append a path for that string ending at a 2 with score ≥ A_M(m). Witnesses translate, and the uncounted pair (n−1, n) is nonnegative.
(c) Fix H ≥ 2, write n = kH + r with 2 ≤ r ≤ H + 1; (b) gives A_M(n) ≥ kA_M(H) for large n, hence (Fekete) the limit equals the supremum. For M ≥ 3, (a) gives a_M ≤ liminf C_M(n)/n ≤ limsup C_M(n)/n ≤ a_{M−2}; a_M is nonincreasing in M (larger radii remove witnesses), and squeezing gives (2.1). ∎

So (F) is the statement Γ > 0: given 0 < δ < Γ use (c) for each M; conversely (F) gives a_M ≥ δ for unbounded M and monotonicity extends it to all M.

### 2.2 Two return vectors in one row

For a row W, a centre i and R ≥ 1, let T_R(W, i) be the set of vectors (p − i mod 2, P(p) − P(i) mod 2) over all p (allowing p = i) with W[p−R, p+R] = W[i−R, i+R], both fitting. Put b_R(W, i) = 1 if T_R contains (0, 1) and at least one of (1, 0), (1, 1), else 0.

**Proposition 2.2.** Along every path, for 0 ≤ j ≤ n − 2 and M ≥ 5,

  b_{M+1}(W_j, i_j) ≤ e_j(M)·e_{j+1}(M) ≤ b_{⌊(M−3)/2⌋}(W_j, i_j),

and Γ = inf_R sup_{H≥2} A^b_R(H)/H, where A^b_R is the terminal-2 minimax of Σ_{j≤H−2} b_R(W_j, i_j).

*Proof.* Left: the odd-displacement witness gives e_j(M) = 1. A (0, 1) witness p has the same run colour as i_j (equal parity), so the two parent neighbourhoods expand to identical words; copy the child offset u = i_{j+1} − P_j(i_j) to P_j(p) + u. Its parity is opposite (odd P-difference), and each of the M + 1 parent letters on either side gives at least one matching child letter, so e_{j+1}(M) = 1. Right: the equal child blocks at radius M determine the central run, its offset, and r = ⌊(M−3)/2⌋ complete runs on each side (radius 1 + 2r + 1 suffices); so the parents carry equal radius-r blocks. Their runs have equal colour, so p − i_j is even, and equal offsets with opposite child parity make P_j(p) − P_j(i_j) odd: a (0, 1) witness. The parent hit gives the odd-displacement witness. The minimax statement follows by monotonicity of max and min. ∎

The integers 1 and 2 enter through (0.1): the return vector between two starts is (d₁ + d₂, d₁), an invertible image of the letter counts.

### 2.3 A certificate checker

`code/single_double_verify.py` checks a finite assertion A_M(H)/H ≥ a/b from a JSON certificate: integer fields `radius`, `height`, `numerator`, `denominator`, and a list `witnesses` of records with `bits` (a prefix of length s, 2 ≤ s ≤ H, H − s ≠ 1), `end` (index of a terminal 2 in W_s) and `matches` (s integers; −1 makes no claim, p ≥ 0 proposes a matching centre at that level). For each record it rebuilds the rows and parent indices, traces the path from the endpoint, checks every claimed match (opposite parity, both blocks fit, equal blocks), and requires b·score ≥ a·H. If H − s ≥ 2 the terminal 2 has a descendant 2 at every later level (2 → aa, then both colours), so the path extends without losing hits; s = H − 1 is excluded since 2 can lift to 11. The sorted prefixes must be prefix-free and their classes must have total mass 2^H, so every H-bit string is covered. Acceptance therefore proves the assertion; conversely every true assertion has a certificate (full strings and optimal paths).

*Convention.* The checker scores only the pairs (j, j+1) with j ≤ s − 2 inside each record and ignores the pair (s − 1, s), which A_M(H) would also count when s ≤ H − 2. This makes it sound but conservative; certificate producers must not rely on that pair.

`check.sh` runs the checker on the example certificate `code/example_certificate_M2_H16.json`, which proves A₂(16) ≥ 5 (12,100 records). This example is weaker than Theorem 3 and is included to show the format.

---

## 3. Minimising histories

This section gives the construction shared by Theorems 1, 2 and 4. Let Z = X or Z = X_K, and let π be an ergodic T-invariant probability on 𝒮_Z that minimises ∫f dμ over all T-invariant μ on 𝒮_Z (one exists: the invariant laws form a nonempty compact convex set, the minimisers form a closed face, and an extreme point of it is ergodic). Assume

  **(R)** r(Y) < ∞ for π-almost every Y.

*[Not in the refereed version: the two refereed write-ups treat Z = X_K under bounded rank of K's factors, and Z = X with (R) from (4.1) below; the steps are the same and are given once here.]*

**Lemma 3.1.** There is q ∈ [0, ½] such that for π̂-almost every two-sided history (Y_i)_{i∈ℤ} (ΔY_{i+1} = Y_i, each Y_i distributed as π; π̂ the natural extension) the following hold.

- (i) *Dense orbits.* For every Ψ-invariant probability λ on 𝒮*_Z with first marginal π, z has dense orbit in Y for λ-a.e. (Y, z); such λ exist. Every Y_i is language-transitive and r(Y_i) < ∞.
- (ii) *Free density.* #{0 ≤ i < n : i free} = qn + o(n), and the same for −h ≤ i < 0.
- (iii) *No two consecutive free steps*; hence q ≤ ½.
- (iv) *Lifting.* At a free step both E₀z and E₁z of every z ∈ Y_i lie in Y_{i+1}; at every step at least one does.
- (v) *Uniform local forcing.* A **path** of length n is (z₀, …, z_n) with z_j ∈ Y_j and Δz_{j+1} = z_j (second children allowed). For every ε > 0 there are M, n₀ such that for every n ≥ n₀ and every path of length n starting in Y₀,

  #{0 ≤ j < n : j not free and C·B_M(z_{j+1}) ∈ L(Y_{j+1})} ≤ εn,

  where B_M(z) = z[−M, M]. Such j are **violations at radius M**. (The statement concerns levels 0, …, n from Y₀; uniformity over other windows of levels is not claimed.)
- (vi) *Counting.* Let Φ_n be the set of phase strings of first-child paths of length n starting in Y₀. Then 2^{f_n} ≤ |Φ_n| ≤ 2^{qn+o(n)}, where f_n counts free steps in [0, n). The phase at every cut of z₀, for a first-child path from z₀, lies in Φ_n.

*Proof.* **(i).** Choose s(Y) ∈ Y continuously (fix coordinates 0, 1, −1, 2, … in turn, taking the least letter that keeps the fixed word in L(Y)); average Ψ^k_* of (id, s)_*π and take a weak-* limit to get some λ. For any such λ, Θ(Y, z) = (O(z), z) commutes with Ψ, so the law of O(z) is T-invariant; since O(z) ⊆ Y and f is strictly monotone, ∫f(O(z)) dλ ≤ ∫f dπ with strict inequality if λ{O(z) ≠ Y} > 0, which minimality excludes. Language-transitive subshifts form a G_δ set of full π-measure, and (R) is a π-full event; impose both at every index (countably many conditions).
**(ii).** N = {Y : CY ≠ Y} is open. Fix a countable dense family {φ_r} ⊆ C(𝒮_Z) and take the history generic for all φ_r and for 1_N in both time directions (Birkhoff for the ergodic natural extension and its inverse). Put q = π(CY = Y). In particular n^{−1}Σ_{j=1}^n δ_{Y_j} → π weak-*.
**(iv)** is Lemma 0.1 with ΔY_{i+1} = Y_i.
**(iii).** Suppose i and i+1 are free. By (i) s := r(Y_i) is finite and ≥ 0 (words of length ≥ 3 in L(Y_i) are mixed); fix U ∈ L(Y_i) of rank s in a point y at position a ≥ 0. The four first-child lifts x_e = E_{e₂}E_{e₁}y, e ∈ {0,1}², lie in Y_{i+2} by (iv), and the 2-bit phase at cut a is g_{y[0,a)}e, so the four phases are distinct. Choose L so that x_e[−L, L] determines Δ²x_e on [a − 2, a + |U| + 2) and the run colours fixing the phase at cut a (L = 4(a + |U|) + 20 suffices). By language-transitivity of Y_{i+2}, one point ξ ∈ Y_{i+2} contains all four blocks. Then η = Δ²ξ ∈ Y_i contains four occurrences of U whose 2-bit phases along the lifts (η, Δξ, ξ) are the four distinct values (shifting the lifts to run starts makes this a first-child path, so the phase update holds at every cut). By (0.1) the phase differences are invertible images of the return vectors; three distinct nonzero differences give two independent return vectors, so a factor of η has rank s + 1, a contradiction. Hence f_{n+2} − f_n ≤ 1 and q ≤ ½.
**(v).** Suppose not: for some ε and M_k = k there are paths (z^k_j) of lengths n_k ≥ k with more than εn_k violations at radius M_k. Put λ_k = n_k^{−1}Σ_{j=1}^{n_k} δ_{(Y_j, z^k_j)} and E_m = {(Y, z) : C·B_m(z) ∈ L(Y)} (clopen). Then λ_k(N ∩ E_{M_k}) > ε. Pass to a weak-* limit λ. Since Δz^k_{j} = z^k_{j−1}, Ψ_*λ_k − λ_k has mass ≤ 2/n_k, so λ is Ψ-invariant; its first marginal is lim n_k^{−1}Σδ_{Y_j} = π, so by (i) z is dense in Y λ-a.s. Since E_m^c ⊆ N (if CY = Y then C·B_m(z) ∈ L(Y)) and E_{M_k} ⊆ E_m for M_k ≥ m, λ_k(E_m^c) ≤ λ_k(N) − ε → 1 − q − ε, where λ_k(N) → π(N) by genericity (N is open, so this is not a weak-* statement). E_m^c is clopen, so λ(E_m^c) ≤ 1 − q − ε for every fixed m, and λ(⋃_m E_m^c) ≤ 1 − q − ε. But if z is dense and CY ≠ Y, some u ∈ L(Y) has Cu ∉ L(Y), and u lies in some B_m(z); so N ⊆ ⋃_m E_m^c λ-a.s., and λ(⋃_m E_m^c) = 1 − q. Contradiction. (The radius is fixed before the limit in k, then sent to infinity.)
**(vi).** B_M(E_b z) is a function of (B_M(z), b), and B_M(E_1 z) = C·B_M(E_0 z); so a first-child path is determined by B_M(z₀) and its bits, and the prefixes of block sequences form a forest in which each node has one or two children (a **fork**). A fork at a non-free step i is a violation at i on every path through the node, whichever branch it takes (both children are realised blocks of Y_{i+1}). Give each root mass 1 and split mass equally at each fork: leaves have mass ≥ 2^{−f_n−εn} by (v), so |Φ_n| ≤ 2^{2M+1}·2^{f_n+εn}, and letting ε → 0 gives |Φ_n| ≤ 2^{qn+o(n)}. Taking both children at free steps gives 2^{f_n} leaves with distinct phase strings. Recentring at cut m gives a first-child path from S^m z₀ ∈ Y₀, whose phase string is the phase at cut m. ∎

---

## 4. Proof of Theorem 1 and Corollary 1.1

### 4.1 Ranks are finite off the full hull

**Lemma 4.1.** Let π be an ergodic stationary subshift law on 𝒮_X with π ≠ δ_X. Then π(Y = X) = 0 and r(Y) < ∞ for π-a.e. Y. (4.1)

*Proof.* A = {Y = X} satisfies A ⊆ T^{−1}A (TX = X), and π(T^{−1}A) = π(A), so A is invariant mod π and π(A) ∈ {0, 1}; π ≠ δ_X gives π(A) = 0. Suppose r(Y) = ∞ with positive probability. By recurrence in the natural extension, almost every history with r(Y₀) = ∞ has r(Y_{−h}) = ∞ for infinitely many h. For such h, Y_{−h} contains a word V of rank ≥ 2^h − 1 in some point; lift that point h times inside the history (surjectivity of Δ: Y₀ → Y_{−h}); by Lemma 0.5 every tile word W_h(2; b) occurs in Y₀. By Corollary 0.4(b) every smooth word occurs in Y₀, so Y₀ = X, which has probability zero. ∎

### 4.2 A variational formula

For a word U let b_U(n) = min_t #{0 ≤ j < n : U is a factor of W_j(t)}. Then

  d(U) = lim_n b_U(n)/n = sup_{n≥2} b_U(n)/n = min_{π stationary on 𝒮_X} π{Y : U ∈ L(Y)}. (4.2)

*Proof.* Restarting at a 2 of W_n gives b_U(n + m) ≥ b_U(n) + b_U(m) for n, m ≥ 2, so the limit exists and equals the supremum (as in Proposition 2.1(c)). *(≤)* For a stationary history, choose a 2 in a point of Y₀ and lift it n times inside the history: each W_j is a factor of Y_j, so b_U(n) ≤ Σ_{j<n} 1[U ∈ L(Y_j)]; take expectations. *(≥)* Take strings t^{(n)} attaining b_U(n). Embed the starting 2 in a two-sided smooth point, lift the whole point with the chosen colours at the tile, and recentre along a descendant path through site 3 of W₇. Margins diverge uniformly: |W₃| ≥ 3, |W_{j+1}| ≥ |W_j| + ⌊|W_j|/3⌋ for j ≥ 3, so |W₇| ≥ 8, and a margin of length v grows to at least v + ⌊v/3⌋. The centred points satisfy Δx_{j+1} = x_j. A weak-* limit μ of n^{−1}Σ_{j<n}δ_{x_j} is Δ-invariant, and O_*μ is stationary. "U occurs in x[−L, L]" is clopen and, except for boundedly many rows, implies U ∈ W_j; so (O_*μ){U ∈ L(Y)} ≤ d(U). The minimum is attained since π ↦ π{U ∈ L(Y)} is continuous. ∎

### 4.3 Alternative I

Under I, (4.2) gives d(U) = 1 for every smooth U, uniformly in t; a finite list of words occurs simultaneously on all but o(n) levels, and also on long translated windows of levels (restart at a 2). Fix M. For each smooth block U of length 2M + 1, embed U in a two-sided smooth point, form both expansions E₀ and E₁, and keep a finite collar containing at least one full run on each side of the expanded U: finitely many smooth test words. If all of them occur in W_{j+1}, reading the runs back exhibits U in W_j twice, through runs of opposite colours; since W_{j+1} is the alternating expansion of W_j, opposite colours mean opposite index parity in W_j (compare [He, Lemma 8.2.2(iii)]). So every centre with a fitting block in W_j is a hit. Only o_M(n) levels fail, each failure removes at most two scored pairs, and a path through site 3 of W₇ has fitting blocks after a bounded number of levels. So S_M = n − o_M(n) for every such path and every t. For a terminal 2: start at an interior 2 of W_d for d large (every three adjacent letters contain a 2); each such 2 has a descendant 2 at every depth at least two later. Hence Γ = 1.

### 4.4 Alternative II

Suppose a stationary law gives mass to proper subshifts. Then min ∫f < f(X); let π be an ergodic minimiser (§3, Z = X). π ≠ δ_X, so (R) holds by Lemma 4.1, and Lemma 3.1 applies. Take a history as in Lemma 3.1, mark a 2 in a point z₀ ∈ Y₀, and choose an infinite sequence of lifts (iv) of the whole point, centred at the first child of the marked tile; this fixes one infinite string t, and the descendants of the marked 2 are the rows W_j(t). Every path in W_j(t) is realised by recentring, as a path (z_j) with Δz_{j+1} = z_j from Y₀.

If e_j = 1 at radius M, the centred block B of z_j occurs again in W_j at opposite parity, so the two copies expand with opposite colours in z_{j+1}: ψ(B, 0) and ψ(B, 1) = C·ψ(B, 0) both lie in L(Y_{j+1}), where ψ(B, b) is the expansion of B starting with colour 1 + b. B_{M−1}(z_{j+1}) is a sub-block of one of them (also for a second child), so its complement lies in L(Y_{j+1}). If j is not free, this is a violation at radius M − 1. By (iii) every scored pair (j, j+1) has a non-free member, and each violation lies in at most two pairs, so S_M ≤ 2·#violations at radius M − 1 ≤ 2εn for M − 1 ≥ M(ε) and n ≥ n₀, on every path. This proves (1.1).

### 4.5 Proof of Corollary 1.1

*Minimality ⇒ I:* a minimal X has no proper subshift. *I ⟺ Γ = 1 ⟺ (F)* is Theorem 1 with Proposition 2.1. *I ⇒ I′:* if μ is Δ-invariant on X then O_*μ is stationary, so O_*μ = δ_X. *I′ ⇒ I:* under II, project a Ψ-invariant pair law with first marginal π (§3 (i)) to z; it is Δ-invariant and carried by points with O(z) = Y ≠ X. *I ⇒ N:* if Y ⊊ X with ΔY ⊆ Y, Cesàro averages of δ_{T^kY} have a stationary limit carried by the closed set of subshifts of Y. *N ⇒ Dekking:* X_K satisfies ΔX_K ⊆ X_K; if X_K = X then every smooth word lies in L(X_K) ⊆ L(K). *Δ-periodic points:* if Δ^p x = x and Y = O(x) were proper, then T^pY = Y and every T^iY is proper, and the average of δ_{T^iY}, 0 ≤ i < p, is a stationary law on proper subshifts. *Transitivity:* under I′, any Δ-invariant probability on X (one exists) gives a point with dense orbit.

Every step of §4.4 uses only ergodicity and minimality of π; failure of Dekking's conjecture gives II directly through X_K, which also re-proves the implication "Γ > 0 ⇒ Dekking" without passing through the bounded rank of K.

---

## 5. Proof of Theorem 2

### 5.1 Few allowed phase strings

Work under II with π and a random history from π̂. Let B_h be the set Φ_h of Lemma 3.1(vi): the length-h phase strings of first-child paths from points of Y₀. By (vi),

  |B_h| ≤ 2^{qh+o(h)} almost surely, (5.1)

and, by stationarity of π̂, the same holds in distribution for B_h^{(i)}, the set for the window of levels starting at i.

### 5.2 The markers U_h

Let τ be the concatenation, for lengths 1, 2, 3, …, of all binary strings of that length in lexicographic order (0, 1, 00, 01, 10, 11, 000, …). Put U₀ = 2 with that letter marked. Given U_j with mark at position i, expand the whole of U_j starting with colour 1 + (τ_j ⊕ (i mod 2)), so that the run of the mark has colour 1 + τ_j; pad each end with one letter opposite to the adjacent run; mark the first child of the old mark. Lengths: 1, 4, 8, 14, 23, 36, 55, 84, 129, ….

The U_j are smooth: the pads are exterior singletons, so the finite derivative of U_{j+1} is exactly U_j, and every internal run is complete in any occurrence. So an occurrence of U_{j+1} reads back through all levels with its first-child offsets intact, and d(U_{j+1}) ≤ d(U_j). If U_k ∈ L(Y_k) in a stationary history, decoding forces τ[i, i+h) ∈ B_h^{(i)} for every 0 ≤ i ≤ k − h (the bits are the colours on the chain of first children of the marked letter; the ambient starting colour of the padded word may differ).

*Proof of Theorem 2(a).* Under I, d(U_k) = 1 for all k by (4.2). Under II put p_k = π{U_k ∈ L(Y)}, fix q < β < 1, let G_h = {|B_h| ≤ 2^{βh}} and η_h = Pr(G_h^c) → 0 by (5.1). For k ≥ Σ_{i=1}^h i·2^i every h-string v occurs in τ[0, k) at some position i(v); by decoding and stationarity Pr(v ∈ B_h) ≥ p_k, so Pr(v ∈ B_h, G_h) ≥ p_k − η_h. Summing over v,

  2^h(p_k − η_h) ≤ E[1_{G_h}|B_h|] ≤ 2^{βh}, so d(U_k) ≤ p_k ≤ η_h + 2^{−(1−β)h}.

(Only probabilities after translation are compared; the events need not hold on one realisation.) Hence lim d(U_k) is 1 under I and 0 under II, which is Γ by Theorem 1. For (1.2): if (1.2) holds then d(U_h) ≥ ½ by (4.2) (d is a supremum), so lim d(U_h) ≥ ½ by monotonicity and Γ = 1; conversely Γ = 1 gives d(U_h) = 1. More generally any fixed τ with limsup_h h^{−1}log₂(number of distinct h-blocks) > ½ works. ∎

### 5.3 The rank form

*Proof of Theorem 2(b).* For fixed s, nD_s(n) is superadditive (restart and monotonicity of rank), so lim_n D_s(n) exists. Under II it is at most π{r(Y) ≥ s} (restrict a history to one marked 2), which tends to 0 by (4.1). Under I, X has a point of dense orbit (Corollary 1.1); if the ranks of smooth words were bounded, the four collared lifts of a word of maximal rank would occur in that point (every step from X is free), contradicting maximality as in §3 (iii). So for every s there is a smooth V_s with r(V_s) ≥ s, and d(V_s) = 1 gives lim_n D_s(n) = 1. ∎

---

## 6. A finite-graph formulation

For a word U and m ≥ 1 consider stacks of bi-infinite rows x₀, …, x_{m−1} with Δx_{i+1} = x_i (x₀ arbitrary in {1,2}^ℤ, each higher row a full expansion of the one below with some colour and offset). Let L_U(m) be the largest number of rows of such a stack omitting U.

**Proposition 6.1.** 1 − d(U) = lim_m L_U(m)/m = inf_m L_U(m)/m.

*Proof.* Cutting a stack gives subadditivity. For a stationary law choose a point in the last row of a history and take derivatives; omission by the subshift implies omission by the point, so L_U(m)/m ≥ 1 − d(U) by (4.2). Conversely take maximising stacks and empirical measures of their pointed rows. All but r initial rows admit r derivatives with runs at most 2 (a closed condition), so limits live on X; Δ is continuous there and telescoping gives Δ-invariance; omission of U is closed, so the limit gives it at least the limiting fraction; push forward by O and use (4.2). ∎

"L_U(m) ≤ b" is a graph-emptiness statement: start from a one-state full graph or from the automaton of words omitting U, pull back through one expansion (§7.1), intersect with the avoidance automaton at each row constrained to omit U, and trim; a nonempty trimmed finite graph has a bi-infinite walk. So it suffices for Dekking's conjecture to find, for arbitrarily large k, one m with L_{U_k}(m) ≤ m/2. If Γ = 0, then for every ε, all large k and every m some stack omits U_k on at least (1 − ε)m rows; no single finite stack settles that alternative. The certificate of §7 concerns two short words only and does not propagate to the sequence U_k by this argument.

---

## 7. Proof of Theorem 3

### 7.1 Two graph identities

In a finite row V, give the cut i the tag (i, P(i)) mod 2, where P(i) is the sum of the first i letters; crossing a letter a changes the tag by (1, a mod 2).

  Every smooth word V of length ≥ 2²⁰ contains 1122 and 2122 starting at each of the four tags; the same holds for 2211 and 2212. (7.1)

Fix u ∈ {1122, 2122}. G₀ has vertices (tag, k), k the length of the longest suffix read that is a proper prefix of u (0 ≤ k < 4); letters update both, and the completion of u whose tag increment equals that across u (that is, an occurrence starting at tag 0) is forbidden. A word omitting u at a given tag labels a path in G₀ after translating that tag to 0. The **pullback** B(G) has vertices (v, b), b ∈ {0, 1}, and an edge labelled a ∈ {1, 2} from (v, b) to (δ^a_{1+b}(v), 1 − b) when the a transitions on the letter 1 + b exist: it reads a whole run of length a. **Trimming** repeatedly deletes a vertex with no incoming or no outgoing edge. G_{r+1} = trim B(G_r). `code/prove_parity.py` computes the vertex counts:

| r | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|---|---|
| 1122 | 16 | 16 | 20 | 30 | 54 | 92 | 122 | 128 | 78 | 0 |
| 2122 | 16 | 16 | 19 | 26 | 39 | 45 | 8 | 0 | 0 | 0 |

It recomputes every transition and deletion and checks the whole vectors, including emptiness. It enumerates no strings or rows.

### 7.2 Why the identities apply to finite rows

If a smooth word of length L_r labels a path in G_r, its finite derivative (length ≥ (L_r − 2)/2) labels a path in B(G_r), reading only complete runs. Each trimming deletion is a source or a sink, which cannot be an interior vertex of the surviving central subpath; discarding one edge at an end per deletion, at most N edges are lost in total for a graph of N vertices (at most N at each end is a safe over-estimate). The table bounds N ≤ 256 before each trim, so a surviving smooth subword has length L_{r+1} ≥ L_r/2 − 513. From L₀ ≥ 2²⁰, L_r ≥ 2^{20−r} − 1026 through r = 9, and the paths are long enough before every trim (before the last, length ≥ 1534 > 512). A positive length contradicts G₉ = ∅. This proves (7.1) for 1122 and 2122. Reversal preserves smoothness and maps the tag of an occurrence by an affine bijection ((|V| − i − |u|, P(|V|) − P(i) − Σu) mod 2), so the reversed patterns follow.

### 7.3 Transport through a 22

Let i be the left 2 of an interior 22 in a parent row V; the four letters ending there are a122 with a ∈ {1, 2} (no 222). Take another copy of a122 whose start has the same index parity and opposite P-parity. Then the two runs expanding the selected 2 have identical colours and opposite start parities. Margins: to the left, a = 1 forces a preceding 2 (no 111), giving four matching child letters; a = 2 gives three plus one letter of forced colour. To the right: a 2, a forced 1 (no 222), then a letter of forced colour. So there are four matching child letters on each side of the selected run, and either child offset gives a radius-4 hit. For a right 2 use 221a. Six letters of exterior margin in the parent suffice.

For j ≥ 3, L = |W_j| ≥ 3 and |W_{j+1}| ≥ L + ⌊L/3⌋ ≥ 6L/5; |W₆| ≥ 6 and (6/5)⁴ > 2, so |W₈₂| ≥ 3·2²⁰. For j ≥ 82 remove six letters at each end of W_j and apply (7.1) to the rest (a common translation of tags is harmless): every required twin exists, with the six-letter margin needed for the twin to fit. In W₈₂ choose a 22 with at least twelve letters of margin on each side (possible by (7.1) after deleting twelve letters at each end); this margin is kept by the path. Exactly one member of a 22 emits a 22 at the next expansion; choose it, trace its ancestors to the seed, and at each later level choose the member of the new 22 that emits a 22 next (either member at the last level). At every level from 82 on the twin with flipped P-bit exists, so e_j = 1 at radius 4 (and every smaller radius) for j = 83, …, n − 1, and the path ends on a 2. That is n − 84 scored pairs. The upper bound n − 1 counts all pairs. ∎

The constant 84 comes from the crude length bound 2²⁰ and is not optimal.

---

## 8. Proof of Theorem 4

Suppose the ranks of factors of K are bounded. Then every subshift Y ⊆ X_K has r(Y) bounded by the same constant, so (R) holds for every law on 𝒮_{X_K}. Take an ergodic minimiser π on 𝒮_{X_K} (§3, Z = X_K; X_K ∈ 𝒮_{X_K} and TX_K ⊆ X_K, so invariant laws exist) and a history as in Lemma 3.1. Fix n, R and pick z₀ ∈ Y₀ and a first-child path of length n from it. W = z₀[0, ⌊R⌋) lies in L(Y₀) ⊆ L(K), so it is smooth, and by Lemma 3.1(vi) its ⌊R⌋ + 1 cut phases lie in Φ_n. By pigeonhole some phase is visited at least (⌊R⌋ + 1)/|Φ_n| ≥ (⌊R⌋ + 1)·2^{−qn−o(n)} times, with o(n) independent of R. At R = 2ⁿ, log₂F_n(2ⁿ) ≥ (1 − q)n − o(n) ≥ n/2 − o(n).

So if liminf_n log₂F_n(2ⁿ)/n < ½, the ranks of factors of K are unbounded. By Lemma 0.5, K then contains every typed key of every depth, and by Corollary 0.4(a) Dekking's conjecture holds. ∎

The proof uses only the upper bound in Lemma 3.1(vi) and q ≤ ½. In words: if, for infinitely many n and a fixed δ > 0, every smooth word of length 2ⁿ visits every n-bit phase fewer than 2^{(½−δ)n} times, then K contains every smooth word.

---

## 9. Complexity and periodic obstructions

*[New in version 2.]* This section adds three kinds of information about alternative II and about minimality of X: a gap in factor complexity (Theorems 5 and 6), constraints on linearly recurrent and Δ-periodic subshifts (Theorem 7, Propositions 9.1–9.3), and an exact criterion for minimality of X (Theorem 8). The results come from two independent write-ups, each refereed blind once. Where they overlap, both are credited: Theorem 5(b) contains the main step of Theorem 6, and Theorem 8 was proved in both, by different arguments; the shorter proof is given.

### 9.0 Notation

- For a subshift Y, p_Y(s) is the number of factors of length s, and p_x(s) = p_{O(x)}(s) for a point x. The **upper** and **lower complexity exponents** are ē(Y) = limsup_s log p_Y(s)/log s and e̲(Y) = liminf_s log p_Y(s)/log s.
- A subshift is **spatially minimal** if it is minimal for S. If Y is spatially minimal, so is TY: every point of TY is Δx with x ∈ Y, and O(Δx) = T O(x) = TY (§0.4).
- A point or subshift is **linearly recurrent (LR)** if there is an integer C ≥ 1 such that for every ℓ ≥ 1, every factor of length Cℓ contains every factor of length ℓ. An LR subshift is minimal and has p(s) ≤ (C + 1)s.
- A subshift Z is **T-periodic** if T^pZ = Z for some p ≥ 1. Its **cycle** is Y_i = T^{p−i}Z (indices mod p), so that ΔY_{i+1} = Y_i; step i is **free** if CY_{i+1} = Y_{i+1}, as in §0.4.
- **Keys of a point.** For x ∈ X and n ≥ 0, K_n(x) is the set of typed keys (c; t) where c is the letter at a cut m of Δⁿx and t ∈ {0,1}ⁿ is the phase at cut m along the chain Δⁿx, …, Δx, x, shifted to run starts (§0.3). The tile W_n(c; t) occurs in x at the image of the cut, which we call an **n-start** of x. Shifting x does not change K_n(x). Put κ_min(n) = min_{x∈X} |K_n(x)| and p_min(ℓ) = min_{x∈X} p_x(ℓ).
- For a spatially invariant probability μ on X, b(μ) = ∫ x₀ dμ is its **mean letter**; μ is **balanced** if b(μ) = 3/2. **Uniform balance** means that every spatially invariant probability on X is balanced.
- **Input (9.0) (band).** There are constants c, C > 0 such that |W_n(c′; t)| ≤ C·1.50008ⁿ for every letter c′ and t ∈ {0,1}ⁿ, and |W_n(2; t)| ≥ c·1.49992ⁿ. This follows from Cassaigne and Henry's bound on the letter frequencies of long smooth words [CH, Prop. 5.1] (preprint; it quotes two machine computations), as in §9.2 below, since the alternating expansion of v has length |v| + #₂(v). It is used only in Theorem 6 and in the second bound of Theorem 5(b).

### 9.1 Statements

**Theorem 5 (a quadratic complexity gap).**
(a) e̲(X) ≥ 1 + log 2/log(79/50) > 2.515.
(b) If alternative II holds, there is a spatially minimal subshift Z ⊆ X such that for every j ≥ 0

  ē(T^jZ) ≤ 1 + log 2/(2 log(71/50)) < 1.98836. (9.1)

With Input (9.0) the bound becomes 1 + log 2/(2 log 1.49992) < 1.85487.
(c) Call an **m-stack** any sequence of bi-infinite binary rows x₀, …, x_{m−1} with Δx_{i+1} = x_i (the row x_{m−1} is otherwise arbitrary), and say that a row **passes at size s** if it has at least s² distinct factors of length s. Let B_s(m) be the least number of passing rows in an m-stack. Then b_s = lim_m B_s(m)/m exists and

  b_s = min {π{Y : p_Y(s) ≥ s²} : π a stationary subshift law on 𝒮_X}. (9.2)

Under I, b_s = 1 for all large s; under II, b_s → 0. Hence alternative I is equivalent to

  for arbitrarily large s there is m such that every m-stack has at least m/2 rows passing at size s, (9.3)

and ½ may be replaced by any fixed number in (0, 1).

So (9.3) decides between I and II with no prescribed word, no parity test and no choice of path. Its failure at fixed (s, m) is a finite question: it says that for some choice of more than m/2 levels, and of at most s² − 1 allowed words of length s at each, the corresponding finite-memory constraints, pulled back through the stack and trimmed as in §6 and §7.1, leave a nonempty system. We do not propose an efficient way to decide it. By (b), excluding even one spatially minimal subshift of X with upper exponent at most 1.98836 (or 1.85487, given Input (9.0)) would prove I; we do not claim this sufficient condition is necessary. Part (a) is a self-contained bound; Cassaigne and Henry prove the sharper p_X(s) = Ω(s^{2.7095}) [CH, Thm 1.31, Cor. 1.38].

**Theorem 6 (a complexity criterion).** Put θ* = (½ + log₂ 1.50008)/log₂ 1.49992 = 1.85513…, and consider

  (P) limsup_n log₂ κ_min(n)/n > ½;  (C) limsup_ℓ log p_min(ℓ)/log ℓ > θ*.

Assume Input (9.0). Then the hypothesis of Theorem 4 implies (P), (C) implies (P), and (P) implies Dekking's conjecture. Moreover, by Theorem 5(b), limsup_ℓ log p_min(ℓ)/log ℓ > 1.85487 implies alternative I; in particular (C) implies I.

The order of the hypotheses is: Theorem 4's hypothesis ⟹ (P) ⟸ (C). We do not know whether Theorem 4's hypothesis implies (C): the comparison through key counts loses the width of the band (9.0). (P) and (C) bound the number of distinct objects (keys, factors), not multiplicities, and need no window. We know of no unconditional lower bound beyond p_min(ℓ) ≥ ℓ + 1, which holds because X has no periodic point (Lemma 9.3(a)).


**Theorem 7 (linearly recurrent smooth sequences).** Consider the finite condition:

  there is a cycle of p ≥ 1 nonempty finite directed graphs G₀, …, G_{p−1} (G_p = G₀) in which every vertex lies on a two-sided infinite path, every vertex v carries a label a(v) ∈ {1, 2} and a bit e(v) ∈ {0, 1}, bits alternate along every edge, every vertex v of G_i is assigned a path of a(v) consecutive vertices of G_{i+1} (its **children**), all with label 1 + e(v), and for every edge u → v of G_i the last child of u and the first child of v form an edge of G_{i+1}. (9.4)

The following are equivalent.
(i) X contains an LR point.
(ii) For some C₀ and arbitrarily large n there is x ∈ X with |K_h(x)| ≤ C₀ for all 0 ≤ h ≤ n.
(iii) A cycle (9.4) exists.
(iv) There is a spatially minimal LR subshift Z ⊊ X with T^pZ = Z for some p ≥ 1.

Each implies alternative II, the failure of N (there is a proper subshift Y ⊊ X with ΔY ⊆ Y), and the existence of a spatially invariant probability on X that is not balanced. Moreover, if X contains no LR point, then the key counts of every point of X grow at least logarithmically, as stated in Theorem 7′.

Condition (9.4) involves finite integer data and local checks only. No assertion that every proper T-periodic subshift is LR is needed; see Proposition 9.3.

**Theorem 7′ (key counts without LR points).** *[Added in version 5 and refereed separately.]* Suppose that X contains no LR point. This is the hypothesis of the last sentence of Theorem 7, and nothing else is assumed; it is open, and it holds if λ₋ = λ₊ (§10), by Theorem 11(c). Then for every x ∈ X and every integer C₀ ≥ 1,

  #{h ≥ 1 : |K_h(x)| ≤ C₀} < 2^{9C₀+1}. (9.7)

Consequently, for every x ∈ X, max_{1≤h≤n} |K_h(x)| > (log₂ n − 1)/9 for every n ≥ 1; and for every ε > 0, at most 2n^{1−9ε} heights h ≤ n have |K_h(x)| < (1/9 − ε)·log₂ h, so these heights have natural density zero.

This replaces the bound c·log n/log log n of earlier versions, whose log log n came only from the count of graphs in §9.7. Together with (i) ⟺ (ii) of Theorem 7 it gives a dichotomy for X as a whole: either some x ∈ X has sup_h |K_h(x)| < ∞, and then X has an LR point; or every x ∈ X has |K_h(x)| ≥ (1/9 − o(1))·log₂ h at all heights h outside a set of natural density zero. It is not a dichotomy point by point: when X has an LR point, other points of X may have any growth. No probability enters; "density" is the natural density of a set of heights for one fixed x. We know no x ∈ X, under the hypothesis, with |K_h(x)| = O(log h); whether the order of growth in Theorem 7′ is attained is open. The proof (end of §9.7) counts the key graphs by an encoding through compressed prefix trees (Lemma 9.9), the encoding used for the interval graphs of §12.3.

**Proposition 9.1 (Δ is topologically mixing on X).** For nonempty open sets U, V ⊆ X there is n₀ such that U ∩ Δ^{−n}V ≠ ∅ for all n ≥ n₀. Consequently a closed set F ≠ X with Δ^pF ⊆ F for some p ≥ 1 has empty interior, and a finite union of such sets is not X.

Mitchell, Walton and Whittaker prove that (X, S) is chain mixing [MWW, Theorem A]; Proposition 9.1 concerns the derivative, not the shift.

**Proposition 9.2 (integer transfer).** Let Z ⊊ X be spatially minimal and T-periodic, with cycle Y₀, …, Y_{p−1} and f free steps. Then f < p, and there are spatially invariant probabilities μ_i on Y_i such that

  2^f·∏_{i=0}^{p−1} b(μ_i) (9.5)

is an eigenvalue of a product of p nonnegative integer matrices. Hence some μ_i is not balanced; the output of a free step is balanced, so the bias sits after a step that is not free. In particular, **uniform balance excludes every proper spatially minimal T-periodic subshift of X**, with or without free steps.

**Proposition 9.3 (minimal periodic cycles).** Let Z ⊊ X be spatially minimal and T-periodic, with cycle Y₀, …, Y_{p−1} and f free steps. Then for every i

  p_{Y_i}(s) ≥ c·s^{1 + (f/p)·log 2/log(79/50)}, (9.6)

and the following are equivalent: there are no free steps; one (equivalently every) Y_i is LR; one (equivalently every) Y_i has p(s) = O(s). A proper spatially minimal subshift with TZ = Z is LR.

So a minimal periodic obstruction is either LR (then Theorem 7 and Proposition 9.2 apply) or has a free step and superlinear complexity. We do not exclude cycles mixing free and determined steps.

**Theorem 8 (a criterion for minimality).** X is minimal if and only if no spatially minimal subshift Z ⊆ X carries a continuous function β: Z → {0, 1} with β∘S = 1 − β (equivalently, a continuous eigenfunction for the eigenvalue −1).

**Corollary 8.1 (minimality and collisions of phases).** *[Added in version 6.4.]* For 1 ≤ h ≤ H and b ∈ {0,1}^H the tile word W_H(2; b) is the concatenation of tile words W_h(c; t): here c runs through the letters of the row W_{H−h}(2; b₁…b_{H−h}), and t is the phase of depth h at the cut before c (§0.3). We call these (c; t) the *keys of depth h* of the tile. A *collision of depth h* is a pair of such keys (c; t), (c; t′) with the same letter whose phases t, t′ differ in the last bit and nowhere else. The following are equivalent.
1. X is minimal.
2. CY = Y for every spatially minimal Y ⊆ X.
3. For every h ≥ 1 there is an N such that every tile word W_H(2; b) with H ≥ N has a collision of depth h.
4. The statement in (3) holds for infinitely many h.

*This is a reformulation. It brings minimality no closer.* (1) ⟺ (2) is in substance Theorem 8. (3) looks much weaker than the condition that every high tile has *all* keys of depth h, but it is equivalent to it: the proof of (1) ⟹ (3) gives all keys. All statements are worst case, for every tile; nothing is probabilistic.

*One depth.* For a single h the statement in (3), if it is true, can be proved by a finite computation. As far as we know it implies none of (1)–(4). If all tiles W_H(2; b) of two consecutive heights H = N, N + 1 have a collision of depth h, then all higher ones have. For the first row below the letter 2 is 22 or 11. If it is 22, W_{H+2}(2; b) contains a tile W_{H+1}(2; b′). If it is 11, the phases at the two letters have different first bits, and the letter with first bit 1 expands to a single 2, so W_{H+2}(2; b) contains a tile W_H(2; b′). With this, `code/collisions.cpp` shows that the statement in (3) holds for h = 1, …, 8, with the least N = 4, 7, 10, 13, 16, 18, 20, 22 (computer-assisted, exact).

*Other alphabets.* Phases, tiles over the larger letter and collisions are defined in the same way over {1, 3} and {1, 8k}. Over {1, 3} the statement in (3) fails for every h ≥ 2: all run lengths are odd, so crossing any letter changes all bits of the phase, and one row has only the phases t and its complement. Over {1, 8k} it fails for every h ≥ 6. Take the two sequences of [relatives/mixed-alphabets](../../relatives/mixed-alphabets/NOTE.md), Theorem 1, which are derivatives of each other. In each of them there are 24 types of places. Places of the same type have the same phases, and two places of different type with the same letter have phases that differ already in one of the first five bits (`code/collisions_18k.py`, exact). So the tiles of all heights over 8k cut from these rows have no collision of depth h ≥ 6. This agrees with the fact that X is not minimal over these alphabets.

**Remark 8.2 (one depth of agreement at a time; computer-assisted for t ≤ 15).** *[Added in version 6.6.]* Let t ≥ 1. A *fork at t* in row j of the tile W_{j+t+1}(2; b) is a pair of cuts of the row W_j(2; b₁…b_j), the two end cuts included, whose phases of depth t + 1 agree in the first t bits and differ in the last one. Let D(t) be the least D such that for every j ≥ D and every b ∈ {0,1}^{j+t+1} there is a fork at t in row j, and D(t) = ∞ if there is no such D. So all first letters of the expansions and all phases at the left end are allowed. Let N(h) be the least N in statement (3) of Corollary 8.1 for the depth h, or ∞.

(i) D(h − 1) ≤ N(h) − h for h ≥ 2, and N(t) ≤ D(t) + t + 4 for t ≥ 1. Hence the following are equivalent: D(t) < ∞ for infinitely many t; D(t) < ∞ for every t; X is minimal.

(ii) *(Computer-assisted.)* The first values are

| t | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| D(t) | 2 | 5 | 6 | 9 | 11 | 12 | 13 | 15 | 16 | 16 | 17 | 18 | 19 | 20 | 21 |

The values for t ≤ 13 were computed by two programs that share the crossing maps, those for t = 14 and 15 by the second one only (Appendix G).

*Proof of (i).* The first inequality: the cuts before the two keys of a collision of depth h form a fork at h − 1 in row H − h, and H − h takes every value j ≥ N(h) − h. The second: row 2 or row 3 of every tile over 2 has a letter 2 that is not the last letter of its row, since 2 → 11 → 21, or 2 → 11 → 12 → 122 or 211, or 2 → 22 → 1122 or 2211. Let H ≥ D(t) + t + 4, let this 2 stand in row r ∈ {2, 3}, and put j = H − r − t − 1 ≥ D(t). If s is the phase of depth H − r at the cut before this 2, its image in row r + j is row j of W_{j+t+1}(2; s) (§0.3), so it has a fork at t, with phases of depth t + 1 = H − (r + j). Go to the images of the two cuts in row r + j + 1. Their phases lose the common first bit β, so they agree in the first t − 1 bits and differ in the last. Both cuts of row r + j are followed by a letter: the left end cut by the first letter of the image, the right end cut by the image of the next letter of row r, which exists because the 2 was not the last letter of its row. So the two image cuts in row r + j + 1 = H − t are followed by runs that both start with the letter 1 + β (§0.3). These two keys of depth t form a collision of depth t. The equivalence follows from (1) ⟺ (3) ⟺ (4) in Corollary 8.1. ∎

*The computation in (ii).* Let A_j be the set of all b ∈ {0,1}^{j+t+1} with no fork at t in row j, and B_j the same set for tiles over the letter 1. A string iz belongs to B_{j+1} if and only if z ∈ B_j (i = 0) or z ∈ A_j (i = 1), because 1 expands to one letter 1 + i. The letter 2 expands to two letters 1 + i. So iz belongs to A_{j+1} if and only if z and g_{1+i}(z) both belong to B_j (i = 0) or to A_j (i = 1), and no two cuts in the two different parts form a fork; the last condition is tested by a scan of all cuts of the tile. The search stops when A_D and A_{D+1} are both empty. Then all later A_j are empty: the second row below a 2 contains a 2, and its image after j further rows is row j of a tile over 2, so A_j = ∅ implies A_{j+2} = ∅. In each case A_{D−1} is not empty, so the value is exact. The number of strings in A_{D(t)−1} is 8, 16, 32, 48, 16, 112, 672, 32, 16, 1760, 2512, 3488, 5216 for t = 1, …, 13, and 5744 and 6064 for t = 14 and 15.

*What it gives, and what not.* By (i), statement (3) of Corollary 8.1 holds for every single depth h ≤ 13, and for h = 14 and 15 if one accepts one program. For h = 9, …, 15 it holds with N = 29, 30, 32, 34, 36, 38, 40; the least N is not determined by this, only N(h) ≥ D(h − 1) + h. This extends the range h ≤ 8 above and agrees with it: for h = 2, …, 8 the numbers N(h) − h are 5, 7, 9, 11, 12, 13, 14, and D(h − 1) is 2, 5, 6, 9, 11, 12, 13. **A finite table proves nothing for all t, and it brings minimality no closer:** by (i) even D(t) < ∞ for infinitely many t is the full minimality of X. In K the table applies at every letter 2: its image after j ≥ D(t) expansions contains two cuts whose phases of depth t + 1 agree in the first t bits and differ in the last. Over {1, 3} there is no fork at any t ≥ 1, by the remark on other alphabets, so there D(t) = ∞ for every t.

*Remark 9.1 (the alphabet {1, 3}).* Over {1, 3} the analogue of Proposition 9.2 is false. The smooth sequence E((13)^ω) is fixed by the square of the derivative [He, Prop. 6.1.12], is linearly recurrent [He, Cor. 8.1.4] and misses the smooth word 33 [He, Ex. 7.1.7], so its orbit closure is a proper LR Δ²-periodic subshift; every smooth sequence over {a, a + 2} has linear complexity [He, Thm 8.1.6(ii)]. The integer obstruction (9.5), and the bias argument of Theorem 7, disappear there because the mean letter of a balanced law is the integer 2 rather than the non-integer 3/2. Henry also shows that over same-parity alphabets every smooth sequence whose derivatives are eventually periodic is linearly recurrent [He, Cor. 8.1.4], the analogue of the LR conclusion of Proposition 9.3, and his parity lemma [He, Lemma 8.2.7] pins the words x₀x̄₀ of a smooth sequence to one parity, consistent with the analogue of Theorem 8, both of whose sides fail over {1, 3}. These are consistency checks only: the arguments above use that the run values are 1 and 2 (Appendix A). (Credit for the {1, 3} facts: R. Henry's thesis [He].)

### 9.2 Lengths of expansions

**Lemma 9.2 (growth).** Let r₀ = 2/3 and r_{k+1} = ½ + r_k/(4(2 − r_k)²). For each k there is C_k such that every smooth word u has #₁(u), #₂(u) ≤ r_k|u| + C_k. In particular r₁ = 19/32 and r₂ = 0.57506… < 29/50. With a = 71/50 and b = 79/50 there is C such that a|v| − C ≤ |E_γ(v)| ≤ b|v| + C for every smooth v and letter γ; every tile word W_n(2; t) has length at least c·aⁿ; and every n-fold expansion of a word of bounded length, with a bounded number of letters added at each step, has length O(bⁿ).

*Proof.* r₀ works because smooth words have no 111 or 222. Suppose r works. Let u be smooth, v = D(u) and w = D(v) (§0.1); both are smooth. Since |u| ≥ Σv = |v| + #₂(v) ≥ (2 − r)|v| − O(1), we get |v| ≤ |u|/(2 − r) + O(1), and likewise |w| ≤ |v|/(2 − r) + O(1). Runs of u alternate in colour, so #₂(u) − #₁(u) = ±Σ_i (−1)^i v_i + O(1). Write v_i = 1 + 1[v_i = 2]: the alternating sum of the constant part is O(1), and two adjacent 2s of v (a run of length 2 of v) cancel, so |Σ(−1)^i v_i| ≤ s₂ + O(1), where s₂ is the number of runs of length 1 of the letter 2 in v. Writing v_i = 2 − 1[v_i = 1] gives |Σ(−1)^i v_i| ≤ s₁ + O(1) in the same way. So |#₂(u) − #₁(u)| ≤ ½(s₁ + s₂) + O(1) = ½·#₁(w) + O(1) ≤ ½·r|w| + O(1) ≤ ½·r|u|/(2 − r)² + O(1), and #_c(u) ≤ |u|/2 + r|u|/(4(2 − r)²) + O(1). The constants grow at each step, but only finitely many steps are used. The numbers are exact arithmetic.

With r = 29/50, |E_γ(v)| = |v| + #₂(v) lies between (2 − r)|v| − C and (1 + r)|v| + C. For tiles of a 2: |W₃(2; t)| ≥ 3 and |W_{j+1}| ≥ |W_j| + ⌊|W_j|/3⌋ for j ≥ 3 (every three adjacent letters contain a 2), so the length passes 2C/(a − 1) after boundedly many steps, after which L′ ≥ aL − C iterates to L ≥ c·aⁿ. The upper bound iterates L′ ≤ bL + C′. ∎

Input (9.0) is the same computation with the frequency bound of [CH, Prop. 5.1] in place of r = 29/50.

### 9.3 Branching pasts and selectors

A **past** of a subshift Y is a left-infinite word y(−∞, −1] of a point y ∈ Y; it is **branching** if it is the past of points y, y′ ∈ Y with y₀ = 1 and y′₀ = 2.

**Lemma 9.3.** (a) Every nonempty subshift Y ⊆ X has a branching past, and X has no periodic point.
(b) If P is a branching past of X and γ ∈ {1, 2}, let P^γ be the expansion of P into alternating runs in which the run after P has colour γ, followed by one letter γ. Then P^γ is a branching past of X, and (P, γ) ↦ P^γ is injective. If the suffixes of length l distinguish two pasts, the suffixes of length bl + C distinguish their lifts.
(c) e̲(X) ≥ 1 + log 2/log b, which is Theorem 5(a).

*Proof.* (a) A periodic x ∈ X would have a periodic derivative with a smaller period (the number of runs in a period; not every run has length 1, since …111… ∉ X), which is impossible by descent. If Y had no branching past, then by compactness some L would make the last L letters of a past determine the next letter (otherwise limits of pasts agreeing on longer and longer suffixes, with different next letters, give a branching past, since Y is closed). Then the right half of every point is determined by a finite deterministic rule on L-blocks, so it is eventually periodic, and a limit of its shifts is a periodic point of Y ⊆ X.
(b) If the next letter of P is 1, the run after P is γ and the next letter of P^γ is 3 − γ; if it is 2, the next letter is γ. Both continuations of P occur in X, and the lifts of points of X lie in X (Lemma 0.1), so both continuations of P^γ occur. From P^γ one reads γ at its end and decodes the complete runs before it, which gives back P. The distinguishing length grows as stated by Lemma 9.2, with one extra letter to certify the last boundary.
(c) From one branching past of X, h lifts with both colours give 2ʰ branching pasts pairwise distinguished by suffixes of length C₁bʰ. For binary words p(s + 1) − p(s) is the number of right-special words of length s, so p_X(s + 1) − p_X(s) ≥ 2ʰ for s ≥ C₁bʰ. Summing over [s/2, s), with h as large as permitted there, gives p_X(s) ≥ c·s^{1 + log 2/log b}. ∎

**Lemma 9.4 (selectors).** Let Y, Y′ ⊆ X be spatially minimal with ΔY′ = Y and CY′ ≠ Y′. Then there is a continuous β: Y → {0, 1} with β∘S = 1 − β such that, for z ∈ Y and e ∈ {0, 1}, E_e z ∈ Y′ if and only if e = β(z). Points of Y with the same past have the same value of β.

*Proof.* Every z ∈ Y has a lift in Y′ (Lemma 0.1). If both E₀z and E₁z = CE₀z lay in Y′, then Y′ ∩ CY′ would be a nonempty closed invariant subset of the minimal sets Y′ and CY′, so Y′ = CY′. Hence the closed sets {z : E₀z ∈ Y′} and {z : E₁z ∈ Y′} partition Y, and β is continuous. Since S^{z₀}E_e z = E_{1−e}(Sz), β(Sz) = 1 − β(z). If z, z′ have the same past, S^{−N}z and S^{−N}z′ agree on a window around 0 that grows with N, so β(S^{−N}z) = β(S^{−N}z′) for large N, and β(z) = β(z′). ∎

Consequently, in a sequence of spatially minimal subshifts with ΔY_{i+1} = Y_i, a branching past P of Y_i has the branching lift P^γ in Y_{i+1} for γ = 1 + β_i(P) at a step that is not free, and for both γ at a free step. This proves (9.6): around a cycle with f free steps, kp lifts give 2^{kf} branching pasts of Y_i distinguished at length C·b^{kp}, and the summation of Lemma 9.3(c) applies.

### 9.4 Counting from the past to the present

Assume II, and let (Y_i)_{i∈ℤ} be a history as in Lemma 3.1 for the ergodic minimiser on 𝒮_X (§4.4), with free density q ≤ ½; it is typical for π̂, generic in both time directions. Lemmas 9.5 and 9.6 are statements about this one fixed history. Let Φ⁻_h be the set of phase strings (b_{−h+1}, …, b₀) of first-child paths z_{−h}, …, z₀ with z_j ∈ Y_j and z_{j+1} = E_{b_{j+1}} z_j, started at an arbitrary point of Y_{−h} and using arbitrary allowed colours.

**Lemma 9.5.** |Φ⁻_h| = 2^{qh + o(h)} as h → ∞.

*Proof.* The lower bound: at a free step both colours are allowed along every path. For the upper bound, first the analogue of Lemma 3.1(v) with a moving bottom row: *for every ε > 0 there are R and h₀ such that for every h ≥ h₀ and every path (z_{−h}, …, z₀) with z_j ∈ Y_j and Δz_{j+1} = z_j, at most εh indices −h ≤ j < 0 are violations at radius R.* The quantifiers are in this order (ε, then R, then all large h), and the statement concerns the one fixed history. The proof is that of Lemma 3.1(v), with the averages λ_k = n_k^{−1}Σ_{j=−n_k}^{−1} δ_{(Y_j, z^k_j)} taken over [−n_k, 0): their first marginals converge to π, and λ_k(N) → π(N), by genericity in the backward direction (Lemma 3.1(ii); this uses the two-sided natural extension). Ψ-invariance of the limit follows by telescoping, z is dense in Y almost surely by Lemma 3.1(i), and the contradiction is the same.

Then count as in Lemma 3.1(vi): the radius-R window of z_j and the bit determine the radius-R window of z_{j+1}, so the window sequences form a forest with at most 2^{2R+1} roots, which forks only at free steps or at violations. The number of free steps in [−h, 0) is qh + o(h) by Lemma 3.1(ii). Splitting mass at forks gives |Φ⁻_h| ≤ 2^{2R+1}·2^{qh + εh + o(h)}; let ε → 0. ∎

**Lemma 9.6.** p_{Y₀}(s) ≤ 128·s·Σ_{j=1}^{h(s)} |Φ⁻_j| ≤ s^{1 + q·log 2/log a + o(1)}, where h(s) = log_a s + O(1) and a = 71/50.

*Proof.* Take an occurrence of a factor of length s > 6 in a point y ∈ Y₀, and project its interval back along Δy ∈ Y_{−1}, Δ²y ∈ Y_{−2}, …: at depth j it meets the sites of Δ^jy whose j-tiles meet the interval. Let j be the first depth at which it meets at most six sites; j ≥ 1. If the interval meets at least seven sites at depth j′, it contains the j′-tiles of a complete triple of consecutive sites, which contains a 2; so c·a^{j′} ≤ s, and j ≤ h(s). At depth j − 1 the interval met at least seven sites, and a site has at most two children, so at depth j it meets at least four, hence has at least three internal j-boundaries. Record the 4–6 letters at depth j (at most 112 < 128 words), the phase string at the first of them, which lies in Φ⁻_j (recentre, §0.3), and the position in the occurrence of the first internal j-boundary (at most s values, however long the first tile is). The letters and the phase determine the concatenated j-tiles, and the position then determines the factor. The second inequality is Lemma 9.5. ∎

*Proof of Theorem 5(b).* π̂-almost every history is typical in the sense above, and so are its shifts by every integer (countably many conditions, by stationarity). So Lemmas 9.5–9.6 hold with Y₀ replaced by any Y_k, so ē(Y_{−j}) ≤ 1 + q·log 2/log a for every j. Take any spatially minimal Z ⊆ Y₀. Then T^jZ ⊆ T^jY₀ = Y_{−j} is spatially minimal, and q ≤ ½ gives (9.1): 1 + log 2/(2 log 1.42) = 1.988355… For the minimising history itself the exponent is at most 1 + q·log 2/log a. With Input (9.0), Lemma 9.6 holds with a = 1.49992 (for every a′ < 1.49992, which suffices), giving 1 + log 2/(2 log 1.49992) = 1.854868… ∎

### 9.5 Finite stacks: proof of Theorem 5(c)

*Superadditivity.* Cutting an (m + m′)-stack into its first m rows and its last m′ rows gives an m-stack and an m′-stack, since the last row of a stack is arbitrary. So B_s(m + m′) ≥ B_s(m) + B_s(m′), and b_s = lim B_s(m)/m = sup_m B_s(m)/m.

*(9.2), ≤.* Let π be stationary with natural extension (Y_i). Take x_{m−1} ∈ Y_{m−1} and x_i = Δ^{m−1−i}x_{m−1} ∈ Y_i. Factors of x_i lie in L(Y_i), so B_s(m) ≤ #{i < m : p_{Y_i}(s) ≥ s²}; take expectations.

*(9.2), ≥.* Take stacks of heights m_k → ∞ attaining B_s(m_k), pointed so that Δx_{i+1} = x_i, and let λ_k be their empirical row laws. A factor of length ℓ of x_i is smooth once i ≥ ℓ (its iterated derivatives are factors of the rows below, and |D(w)| < |w|), so every limit μ of λ_k is carried by X. It is Δ-invariant by telescoping (Δ is continuous on rows with runs at most 2). Passing is an open property of a point, so μ{pass} ≤ liminf λ_k{pass} = b_s. Then O_*μ is stationary (§4.5) and p_{O(x)} = p_x, so (O_*μ){p_Y(s) ≥ s²} ≤ b_s. The minimum is attained because {Y : p_Y(s) ≥ s²} is clopen.

*Under I,* b_s = 1[p_X(s) ≥ s²] = 1 for large s, by Theorem 5(a). *Under II,* take the ergodic minimiser π: b_s ≤ π{p_Y(s) ≥ s²} → 0 by Lemma 9.6 (p_{Y₀}(s) ≤ s^{1.99} for large s, for π̂-almost every history) and dominated convergence. So (9.3) with any fixed threshold θ ∈ (0, 1), which says b_s ≥ θ for arbitrarily large s, holds under I and fails under II. ∎

### 9.6 Keys and factors: proof of Theorem 6

**Lemma 9.7.** Assume Input (9.0), with constants c, C. For x ∈ X, n ≥ 1 and ℓ ≤ c·1.49992ⁿ,

  p_x(ℓ) ≤ 8·Σ_{κ∈K_n(x)} |W_n(κ)| ≤ 8C·1.50008ⁿ·|K_n(x)|.

*Proof.* An occurrence of a factor of length ℓ starts inside the n-tile of some cut m of Δⁿx. Record the key at m, the offset in its tile, and the letters at the cuts m + 1, m + 2, m + 3 (eight possibilities). The keys at those cuts follow from the phase update g (§0.3), and one of the three letters is a 2, so their tiles cover at least c·1.49992ⁿ ≥ ℓ letters after the tile of m. So the record determines the factor. ∎

*Proof of Theorem 6.* *Theorem 4's hypothesis ⟹ (P).* For any x ∈ X, a window of 2ⁿ cuts of Δⁿx is a smooth word W of length 2ⁿ, and its 2ⁿ + 1 cut phases visit each phase at most F_n(2ⁿ) times, so x has at least 2ⁿ/F_n(2ⁿ) distinct n-keys. If F_n(2ⁿ) ≤ 2^{(½−δ)n} for infinitely many n, then κ_min(n) ≥ 2^{(½+δ)n} for those n.

*(C) ⟹ (P).* Choose n with c·1.49992^{n−1} < ℓ ≤ c·1.49992ⁿ. Lemma 9.7 at a point attaining κ_min(n) gives κ_min(n) ≥ p_min(ℓ)/(8C·1.50008ⁿ). If p_min(ℓ) ≥ ℓ^{θ*+δ}, then since ℓ^{θ*} ≥ c′·2^{n/2}·1.50008ⁿ, κ_min(n) ≥ 2^{(½ + δ·log₂1.49992)n − O(1)}.

*(P) ⟹ Dekking.* Suppose Dekking's conjecture fails. Then K misses a typed key (Corollary 0.4(a)), the ranks of factors of K are bounded (Lemma 0.5), and §8 gives a history (Y_i) in 𝒮_{X_K} as in Lemma 3.1, with q ≤ ½. For x ∈ Y_n the chain Δⁿx, …, x, shifted to run starts, is a first-child path of length n from a point of Y₀ inside the history, so by Lemma 3.1(vi) every phase at a cut of Δⁿx lies in Φ_n. Keys are (letter, phase), so κ_min(n) ≤ |K_n(x)| ≤ 2|Φ_n| ≤ 2^{n/2 + o(n)} for every n, and (P) fails.

*The exponent 1.85487.* Under II, Theorem 5(b) with Input (9.0) gives a spatially minimal Z with p_Z(ℓ) ≤ ℓ^{1.85487 + o(1)}, and p_min(ℓ) ≤ p_Z(ℓ). Since 1.85487 < θ*, (C) implies I. ∎

(The refereed version of Theorem 6 obtained "(C) ⟹ Dekking" through (P); the observation that Theorem 5(b) with the band gives the stronger conclusion I, at a lower threshold, is the referee's.)

### 9.7 Proof of Theorem 7 and Proposition 9.1

*(i) ⟹ (ii): padded markers.* Let x be LR with constant C. Fix h. For an h-start of x with source letter at cut m of Δ^hx, build markers μ₀, …, μ_h: μ₀ is the letter at m; μ_{k+1} is the expansion of μ_k in the next row, with one more letter of the actual row appended at each end. The appended letters are singleton exterior runs, so D(μ_{k+1}) = μ_k and every run of μ_{k+1} other than the end letters is complete. By induction, any occurrence of μ_h in any point y ∈ X certifies an h-start of y at the marked offset, with the same key (the colours are read from the letters of the markers).

*Margins.* Claim: μ_k lies inside the k-tiles of the seven letters of Δ^hx at cuts m − 3, …, m + 3, with at least three letters of the current row to spare on each side. For k = 0 the margins are the three neighbours. If a margin has at least three letters, its expansion has at least four (three adjacent letters of a smooth word contain a 2), and the appended pad uses one, leaving at least three. So each marker lies in seven consecutive h-tiles.

*Count.* Let l be the shortest marker length among h-starts of x. Every interval of length Cl contains a shortest marker, hence an h-start, so every h-tile has length at most Cl + 1 and every marker at most 7(Cl + 1). One interval I of length 7C(Cl + 1) contains every factor of x of that length, hence every marker, so every key of x is certified at an h-start in I. Seven consecutive h-tiles span at least l letters (they contain the marker of the middle one), so I contains at most 7(7C(Cl + 1)/l + 2) ≤ 7(7C(C + 1) + 2) h-starts. So |K_h(x)| is bounded independently of h.

*(ii) ⟹ (iii): graphs.* Take a witness x for n. For 1 ≤ k ≤ n let Γ_k have vertex set K_k(x) (the decorations "letter and remaining phase string down to x" of the sites of Δ^kx), with the letter as label, the first phase bit as output bit, and an edge κ → κ′ when κ, κ′ are the keys at two adjacent cuts. A site with key (c; β t) has c children in Δ^{k−1}x, with letter 1 + β and keys (1 + β; t) and, if c = 2, (1 + β; g_{1+β}t), by the phase update g_c(β t) = (1 − β, g_{1+β}^c t). So the children are determined by the key, bits alternate along edges, every edge is realised by an adjacent pair whose children are adjacent, and every vertex lies on a two-sided path (the rows are bi-infinite).

*[Changed in version 5: the rest of this step uses the graphs Γ̃_k and the count of Lemma 9.9 below in place of the earlier count J(C₀) = Σ_{r≤C₀}[4(r + 1)²]^r.]* Let Γ̃_k have the same vertices, labels and bits as Γ_k, and an edge (c; t) → (c′; g_c t) whenever both keys lie in K_k(x); so Γ_k ⊆ Γ̃_k. Γ̃_k satisfies every clause of (9.4). Every vertex lies on a two-sided path, already in Γ_k. Bits alternate along every edge, since the first bit of g_c(βt) is 1 − β. The children of (c; βt) are (1 + β; g_{1+β}^i t), 0 ≤ i < c; they lie in K_{k−1}(x), because every key is realised at a site whose children are realised, and consecutive children are Γ̃_{k−1}-adjacent, since g_{1+β} maps the phase of each child to that of the next. For an edge u = (c; βt) → v = (c′; g_c(βt)) = (c′; (1 − β)g_{1+β}^c t), realised or not, the last child of u is (1 + β; g_{1+β}^{c−1}t), the first child of v is (2 − β; g_{1+β}^c t), which lies in K_{k−1}(x) because v ∈ K_k(x), and the phase of the second is g_{1+β} of the phase of the first; so the two children form an edge of Γ̃_{k−1}. By Lemma 9.9, the graphs Γ̃_h with at most C₀ vertices fall into fewer than 2^{9C₀+1} isomorphism types (isomorphisms preserving labels, bits and edges). If n ≥ 2^{9C₀+1}, two of Γ̃_n, …, Γ̃₁ are isomorphic, say Γ̃_k ≅ Γ̃_{k′} with k > k′. Then G_i = Γ̃_{k−i} (0 ≤ i < k − k′), with the children map from Γ̃_{k′+1} composed with the isomorphism Γ̃_{k′} → Γ̃_k, is a cycle (9.4). The graphs between heights k′ and k need only be finite, which they are.

*(iii) ⟹ (iv): a substitution.* Composing the children maps around the cycle gives a nonerasing substitution σ on the vertices of G₀ that maps paths to paths. The labels along σⁿ(v) spell a tile word W_{pn}(a(v); t), so they are smooth. Some vertex has label 2: along a two-sided path of G_{p−1} the bits alternate, so the children (vertices of G₀) carry both labels. The labels along each image σⁿ(v) form a tile word, so they have no three equal in a row *[corrected in version 5: earlier versions said "the labels along any path", which is false for these graphs; only images σⁿ(v) are used below]*. Hence a vertex whose image ever has length at least 2 grows without bound (a tile word of length 2 reaches length 3 within two steps, and then |W_{j+1}| ≥ |W_j| + ⌊|W_j|/3⌋); a vertex with bounded images stays a single vertex of label 1 at every step. Call such vertices B; σ maps B into B letter by letter, and at most two B's are adjacent in any image. Every growing vertex has a growing vertex in its image. Take a terminal strongly connected class of growing vertices for the relation "occurs in the image", pass to a power τ = σ^r and to one cyclic class A, so that the incidence matrix of τ on A is primitive, τ maps A into words over A ∪ B, and |τⁿ(a)| → ∞ for a ∈ A. Let l_n and L_n be the least and largest |τⁿ(a)|, a ∈ A. Primitivity gives j with l_{n+j} ≥ L_n, and l_{n+j} ≤ D·l_n with D the largest length of a τ^j-image, so L_n ≤ D·l_n.

Let W be the set of factors of the words τⁿ(a), a ∈ A. For a length s choose n least with l_n ≥ s; then L_n = O(s). A word u ∈ W of length s lies in τⁿ(v) for a word v ∈ W of length at most 8 (a shortest covering interval meets at most two A-letters, since a complete interior A-image is already longer than s, and at most two B's lie in each gap or end), and by primitivity all such v occur in τ^t(a) for one fixed t and every a ∈ A. So u occurs in every τ^{n+t}(a), which has length O(s), and these images cover every interval of length C′·s in high iterates (between them lie at most two B's). Hence the subshift defined by W is minimal and LR. Its letter projection Z is minimal, LR, and contained in X (its words are factors of tile words). Since τ is pr lifts with marked first children, every z ∈ Z is Δ^{pr} of a point of Z, so Z ⊆ T^{pr}Z, and T^{pr}Z = Z by minimality of T^{pr}Z. Z ≠ X because p_Z(s) = O(s) while p_X is superlinear (Theorem 5(a)). (iv) ⟹ (i) is immediate.

*Consequences.* Let Z be as in (iv), with T^{p′}Z = Z. Each T^iZ is proper (T^iZ = X would give Z = T^{p′−i}X = X), so the uniform law on T^iZ, 0 ≤ i < p′, is a stationary subshift law on proper subshifts: alternative II. The union of the T^iZ is a subshift Y with ΔY ⊆ Y, and Y ≠ X by Proposition 9.1, since each T^iZ is closed with Δ^{p′}T^iZ = T^iZ. For the bias: if every spatially invariant probability on X were balanced, then by the usual empirical-measure argument |#₂(u) − #₁(u)| = o(|u|) uniformly over smooth u, so each of the pr lifts that make up τ would multiply long lengths by 3/2 + o(1), and |τⁿ(a)|^{1/n} → (3/2)^{pr}. But |τⁿ(a)| is comparable to the number of A-letters in τⁿ(a) (at most 2·#A + 2 letters of B), whose growth rate is the Perron root of a primitive integer matrix, an algebraic integer; (3/2)^{pr} is rational and not an integer. So some spatially invariant probability on X is not balanced. (Proposition 9.2 gives the same conclusion.) ∎

*Proof of Proposition 9.1.* Let U, V be nonempty open; we may take U = {x : x[−r, r] = u} for a smooth u and V a neighbourhood of a point y. Let y′ = E₁y, so Δy′ = y and the run of y′ at 0 is a 2. By Corollary 0.4(b) there is h₀ such that for every h ≥ h₀, u is a factor of some W_h(2; t). Lift y′ h times with the colours t at the tile of its letter at 0 (Lemma 0.1), and recentre at the centre of an occurrence of u inside that tile. The resulting point x lies in U, and since the origin lies in the h-tile of the letter at 0 of y′, Δ^hx = y′ and Δ^{h+1}x = y ∈ V. So U ∩ Δ^{−n}V ≠ ∅ for every n ≥ h₀ + 1. If F is closed, Δ^pF ⊆ F and F contains a nonempty open U, then for every nonempty open V and every large multiple n of p some x ∈ U has Δⁿx ∈ F ∩ V; so F is dense and F = X. A finite union of closed sets with empty interior has empty interior. ∎

*[Added in version 5 and refereed separately: Lemma 9.9 and the proof of Theorem 7′.]*

**Lemma 9.9 (counting phase graphs).** (a) For c ∈ {1, 2} and k ≥ 0, g_c is a bijection of {0,1}^k that preserves the length of common prefixes. (b) Let Ph ⊆ {0,1}^k have r ≥ 1 elements, numbered 1, …, r in lexicographic order, and let D₁, D₂ ⊆ Ph with g_c(D_c) ⊆ Ph. Then the data
  (first bits of the elements of Ph; D₁, D₂; the maps f_c = g_c restricted to D_c), (9.8)
read in this numbering, take at most 2^{9r} values as Ph, D₁, D₂ and k vary. Any graph built from these data alone, with labels, bits and edges (in particular Γ̃_k of §9.7 and the interval graphs of §12.3), is therefore determined up to isomorphism by them: equal data give isomorphic graphs. Graphs with at most C₀ vertices built this way fall into at most Σ_{r≤C₀} 2^{9r} < 2^{9C₀+1} isomorphism types.

*Proof.* (a) g_c(βu) = (1 − β, g_{1+β}^c u). By induction on k, g_c is a bijection; two strings with different first bits keep different first bits, and two strings with the same first bit β have their tails moved by the same bijection g_{1+β}^c, which preserves common-prefix lengths by induction.
(b) Let T be the compressed binary prefix tree of Ph (the binary tree of prefixes, with unary nodes suppressed), a plane tree whose leaves, read from left to right, are the elements of Ph in lexicographic order. Its shape is a full binary tree with r leaves: fewer than 4^r possibilities (Catalan(r − 1)). The first bits take at most 2^r values, and the pair (D₁, D₂) at most 4^r. For each c, the range R_c = f_c(D_c) takes at most 2^r values. By (a), f_c: D_c → R_c is a bijection with lcp(f_c s, f_c s′) = lcp(s, s′). Let T_D and T_R be the subtrees of T induced by D_c and R_c, with unary nodes suppressed again; their shapes, with leaves numbered, are read off the shape of T, because their branching nodes are the lowest common ancestors of pairs of their leaves. The two child subtrees of the root of T_D are the two classes of D_c under "common prefix longer than the least common prefix of D_c"; f_c preserves common-prefix lengths, so it maps them onto the two child subtrees of the root of T_R, in one of two ways. Recording one bit per branching node of T_D (at most |D_c| − 1 ≤ r bits) and recursing determines f_c. So the data (9.8) take at most 4^r·2^r·4^r·(2^r·2^r)² = 2^{9r} values. A graph built from them is fixed once they are, after renaming each element by its number; and Σ_{r≤C₀}2^{9r} = 512(2^{9C₀} − 1)/511 < 2^{9C₀+1}. ∎

For Γ̃_k(x) take Ph the set of phases t with (c; t) ∈ K_k(x) for some c, and D_c = {t : (c; t) ∈ K_k(x)}; g_c t is the phase at the next cut of a site with key (c; t), so g_c(D_c) ⊆ Ph. The vertices are {1} × D₁ ∪ {2} × D₂, the bit of a vertex is the first bit of its phase, and the edges are (c; t) → (c′; f_c t) whenever (c′; f_c t) is a vertex; so Γ̃_k(x) is built from the data (9.8), with r = |Ph| ≤ |K_k(x)|. (Using Γ_k instead would require the realised edges as extra data.)

*Proof of Theorem 7′.* Suppose that X has no LR point, so that no cycle (9.4) exists, by (iii) ⟹ (iv) ⟹ (i) of Theorem 7. If 2^{9C₀+1} or more heights h had |K_h(x)| ≤ C₀, then by Lemma 9.9 two of their graphs Γ̃_h would be isomorphic, and the argument of (ii) ⟹ (iii) above, which needs only two isomorphic graphs at any two heights, would give a cycle (9.4). This proves (9.7). If M = max_{h≤n}|K_h(x)|, all n heights h ≤ n have at most M keys, so n < 2^{9M+1}, that is, M > (log₂ n − 1)/9. For the density bound put C = ⌊(1/9 − ε)log₂ n⌋. A height h ≤ n with |K_h(x)| < (1/9 − ε)log₂ h has |K_h(x)| ≤ C (key counts are integers); if C ≥ 1 there are fewer than 2^{9C+1} ≤ 2n^{1−9ε} such heights by (9.7), and if C ≤ 0 there are none. ∎

### 9.8 Proofs of Propositions 9.2 and 9.3

*Lifting laws.* Let Y_i, Y_{i+1} be consecutive members of the cycle and μ a spatially invariant probability on Y_i. Put w(z, e) = 1[e = β_i(z)] at a step that is not free (Lemma 9.4) and w(z, e) = ½ at a free step, and define

  (L_iμ)(φ) = b(μ)^{−1} ∫ Σ_{e∈{0,1}} w(z, e) Σ_{s=0}^{z₀−1} φ(S^s E_e z) dμ(z).

This is a probability on Y_{i+1} (the inner sums have total weight z₀). It is spatially invariant: since S^{z₀}E_e z = E_{1−e}(Sz) and w(Sz, 1 − e) = w(z, e), the difference (L_iμ)(φ∘S) − (L_iμ)(φ) equals b(μ)^{−1}∫(ψ∘S − ψ) dμ = 0 with ψ(z) = Σ_e w(z, e)φ(E_e z). At a free step L_iμ is C-invariant, hence balanced.

*Window matrices.* Fix R at least the radius of every selector β_i (they are continuous, so each depends on a finite window). Let 𝒲_i be the set of words of length 2R + 1 in L(Y_i). For w ∈ 𝒲_i and an allowed bit e (the value of β_i on w, or both bits at a free step), expand w with the central run coloured 1 + e; each of the w₀ children of the centre has a window of radius R inside this expansion, because the R letters on each side expand to at least R letters. Let M_i[w, w′] count the pairs (e, child) whose window is w′. For μ on Y_i let v(μ)_w = μ{z[−R, R] = w}; then

  v(L_iμ) = v(μ)·M_i/(2^{free_i}·b(μ)), with b(μ) = Σ_w v(μ)_w·w₀,

where free_i ∈ {0, 1} marks a free step. The sets K_i of vectors v(μ), μ spatially invariant on Y_i, are nonempty compact convex, and v ↦ vM_i/(2^{free_i}⟨v, w₀⟩) maps K_i continuously into K_{i+1}. By Brouwer's theorem the composition around the cycle has a fixed point v₀ ∈ K₀. With v_{i+1} the successive images and b_i = ⟨v_i, w₀⟩ = b(μ_i) for laws μ_i realising them,

  v₀·M₀M₁⋯M_{p−1} = 2^f·∏ b_i·v₀,

so 2^f∏b_i is an eigenvalue of a nonnegative integer matrix, hence an algebraic integer.

*Proof of Proposition 9.2.* If every step were free, every lift would be allowed, so Y₀ would contain every tile word W_h(2; t) with h ≡ 0 (mod p), hence every smooth word (Corollary 0.4(b)), and Y₀ = X; so f < p. If every b_i were 3/2, then 2^f∏b_i = 3^p/2^{p−f} would be a rational non-integer algebraic integer, which is impossible. The outputs of free steps are balanced (above). Each μ_i is a spatially invariant probability on X. ∎

*Proof of Proposition 9.3.* (9.6) was proved in §9.3, so a free step gives superlinear complexity in every member. If there are no free steps, take one radius R exceeding every selector radius by at least one. Let the vertices of G_i be the words of length 2R + 1 in L(Y_i) with their central letter as label, the selector value as bit, and the words of length 2R + 2 as edges; send each vertex to the windows of radius R centred on its children, which the parent window and the bit determine. Bits alternate along edges (β_i∘S = 1 − β_i), edges concatenate because each is realised by an adjacent pair in a point of Y_i and its lift in Y_{i+1}, and every vertex lies on a two-sided path. This is a cycle (9.4). Every iterated image of a vertex occurs in the language of the target member (realise the vertex in a point and lift it through the cycle), so the minimal LR subshift built from it in §9.7 is contained in Y₀, and equals Y₀ by minimality. So Y₀ (and likewise each member) is LR, hence p(s) = O(s), which in turn forces f = 0 by (9.6). If TZ = Z (p = 1) and the step were free, Z would contain every lift of every point, hence every tile word, and Z = X; so a proper spatially minimal Z with TZ = Z has no free step and is LR. ∎

This is the analogue, for an arbitrary minimal subshift of X, of the statement of Cassaigne and Henry that a uniformly recurrent K omitting a smooth word is linearly recurrent [CH, Thm 1.40(ii)].

### 9.9 Proof of Theorem 8

Call a smooth word **avoidable** if some point of X omits it. X is minimal if and only if no smooth word is avoidable, because L(X) is the set of smooth words.

**Lemma 9.8.** Let u be smooth with v = D(u) ≠ ε (§0.1), and let γ be the colour of the first run of u that D keeps. For x ∈ X with x = S^sE_b(Δx), u occurs in x if and only if v occurs in Δx at some position j with 1 + (b + j mod 2) = γ. Consequently, if v is unavoidable, then u is avoidable if and only if some spatially minimal Z ⊆ X has the property that in every point of Z all occurrences of v lie at positions of one parity.

*Proof.* In an occurrence of u, every run that D keeps is a complete run of x: interior runs are bounded by other letters, and a kept exterior run has length 2. So the kept runs are consecutive runs of x with lengths v, the first of colour γ. Conversely, if v occurs in Δx at position j and run j of x has colour γ, the runs j, …, j + |v| − 1 of x spell the kept part of u, and a deleted exterior singleton of u is the adjacent letter of the neighbouring run, which has the opposite colour. Run j of E_b(Δx) has colour 1 + (b + j mod 2).
If x omits u, let Z be a spatially minimal subset of O(Δx) = T O(x). Every z ∈ Z is Δx′ for some x′ ∈ O(x), and x′ omits u; if v occurred in z at positions of both parities, one of them would have the colour γ in x′. Conversely, given such a Z, take z ∈ Z: v occurs in z (it is unavoidable), all at one parity, and for the bit b that gives those positions the colour other than γ, E_bz ∈ X omits u. ∎

The same lifting of both-parity occurrences is, for one-sided smooth sequences, Henry's Lemma 8.2.2 [He], and the induction below is the two-sided form of his induction on word length in the proof of Theorem 8.1.5 [He].

*Proof of Theorem 8.* Suppose X is minimal and β: X → {0, 1} is continuous with β∘S = 1 − β; then β depends on a window of radius r. For any word w of length 2r + 1, all occurrences of w in a point x have positions of one parity (β(S^jx) = β(x) + j mod 2 takes the value fixed by w). Take a point z containing w, the two lifts E₀z and E₁z = CE₀z, and in E₀z a factor U covering the expansion of that occurrence of w with one complete run on each side; then CU covers the corresponding part of E₁z. By minimality U and CU occur in one point x. Reading complete runs back, w occurs in Δx at two run indices whose runs in x have opposite colours, that is, at positions of opposite parity, which contradicts the parity of w in Δx ∈ X.

Conversely, suppose X is not minimal and let u be a shortest avoidable word. The words with D(u) = ε are 1, 2, 12 and 21, which every point of X contains; so v = D(u) ≠ ε, and |v| < |u| (§0.2, proof of Lemma 0.3), so v is unavoidable. Lemma 9.8 gives a spatially minimal Z in which v occurs in every point at positions of one parity. As Z is minimal, v occurs in each point of Z with gaps bounded by some G, so the parity β(z) of the positions of v in z is determined by z[0, G + |v|) and is continuous, and β∘S = 1 − β. ∎

*Proof of Corollary 8.1.* *[Added in version 6.4.]* Two facts are used. (α) If t′ arises from t by changing the last bit, then W_h(c; t′) = C W_h(c; t), since only the colour of the last expansion changes; and g_c(t′) arises from g_c(t) by changing the last bit, by the recursion for g_c. (β) The least length of W_H(2; b), b ∈ {0,1}^H, tends to infinity with H (§4.2).

*(1) ⟹ (3).* Fix h and a key (c; t). Let V be the set of all x = E_{t_h}…E_{t₁}z with z ∈ X and z₀ = c. It is not empty. A point x ∈ X lies in V if and only if, for 0 ≤ j < h, a run of Δʲx with colour 1 + t_{h−j} starts at 0, and (Δʰx)₀ = c. So V is open in X (and closed). If X is minimal, there is an L such that for every x ∈ X one of x, Sx, …, S^{L−1}x lies in V. By (β) choose N ≥ h such that |W_H(2; b)| ≥ L for all H ≥ N and all b. Take z ∈ X with z₀ = 2 and x = E_{b_H}…E_{b₁}z. Then x[0, |W_H(2; b)|) = W_H(2; b), and some place i of this tile has S^ix ∈ V. This place is the image of a cut of the row W_{H−h}(2; b₁…b_{H−h}) with key (c; t). So every tile of height H ≥ N has every key of depth h. In particular it has collisions.

*(3) ⟹ (4)* is clear.

*(4) ⟹ (2).* Let Y be spatially minimal, let h ≥ 2 be one of the depths in (4), with its N, and let x ∈ Y. The point Δᴺx contains a 2, so x contains a tile word W_N(2; b), and hence W_h(c; t) and W_h(c; t′) for a collision (c; t), (c; t′). If c = 2, then w = W_h(2; t) and Cw = W_h(2; t′) are factors of x. If c = 1, look at the row below: the letter 1 gives a run of one letter 1 + t₁, with the phase t₂…t_h, and the next run starts with the other letter 2 − t₁, with the phase g_{1+t₁}(t₂…t_h). One of the two letters is a 2, the same one at both cuts of the collision, and by (α) the two phases of depth h − 1 at it differ in the last bit only. So with some s, w = W_{h−1}(2; s) and Cw are factors of x. By (β) these words w get arbitrarily long as h grows. By compactness Y ∩ CY is not empty. As Y and CY are minimal, CY = Y.

*(2) ⟹ (1).* Suppose that X is not minimal. By Theorem 8 there are a spatially minimal Z ⊆ X and a continuous β: Z → {0, 1} with β∘S = 1 − β. Let Y₁ be the set of all S^sE_{β(z)}z with z ∈ Z and 0 ≤ s < z₀. It is closed and lies in X (Lemma 0.1), and it is S-invariant, because S^{z₀}E_{β(z)}z = E_{1−β(z)}(Sz) = E_{β(Sz)}(Sz). A point S^sE_ez determines z, s and e, so Y₁ and CY₁ = {S^sE_{1−β(z)}z} are disjoint. A spatially minimal Y ⊆ Y₁ therefore has CY ≠ Y, against (2). ∎

The second write-up proves the equivalence of Theorem 8 differently: through the rank, using the step D(V) = ∅ of the proof of [OM, Lemma 2.1] for arbitrary words, Steps 1, 2 and 4 of the proof of [OM, Theorem C] for spatially minimal Y ⊆ X with bounded rank on L(ΔY), and the tile-embedding Lemma 0.3. Neither proof bounds the length at which parity pins must disappear. A shortest avoidable word u = a′Wb′ of length at least 3 has a bispecial interior W, since a′W and Wb′ occur in the avoiding minimal system together with their other extensions; this reduces the induction to the first parity pin, which is the open step.

---

## 10. Rates, palindromes and a hitting formulation

*[New in version 3.]* This section adds results from four further write-ups, each refereed blind once. First, minimality of X, alternative I, N and the cycle condition (9.4) all reduce to one hitting problem for two explicit maps on binary rays, and long palindromes force the orbit closure of the centred Kolakoski point (Theorems 9–10). Second, the extreme lengths of the n-fold expansions of a 2 grow at two rates λ₋ ≤ 3/2 ≤ λ₊, which are the extreme mean letters of laws fixed by the Palm derivative; if the rates are equal, X has no proper minimal Δ-periodic subshift (Theorem 11, Proposition 10.1). Several exact reformulations of λ₋ = λ₊ follow (Theorems 12–15). Third, the tower lengths are the cylinder masses of the stationary law of an iterated function system with exact overlaps (Theorems 16–17, Proposition 10.2). Fourth, the entropy inequality equivalent to λ₊ = 3/2 holds for laws near symmetry and for regular laws (Theorems 18–20). None of these results proves λ₋ = λ₊, alternative I or minimality of X.

### 10.0 Notation

- **Rays.** A ray is r = r₀r₁r₂… ∈ {1, 2}^ℕ; σ deletes the first letter and C exchanges the letters. For a letter c put g_c(iu) = (3 − i)·g_i^c(u) (i ∈ {1, 2}). Each g_c maps prefixes of length n to prefixes of length n bijectively and is a homeomorphism of rays. Under r_j = 1 + β_j this is the phase update of §0.3: crossing a letter c maps the string of first-child colours at the cut before c to the string at the cut after c.
- **The ray at a cut.** Let x₀, x₁, … be a chain of lifts in X (Δx_{j+1} = x_j, shifted to run starts as in §0.3). The ray at a cut of x_t **includes the letter after the cut**: r₀ is that letter, and r_j (j ≥ 1) is the colour of the run that expands its first-child descendant in x_{t+j}. So r is the infinite typed key (r₀; r₁ − 1, r₂ − 1, …) of §0.3 at that cut. The cut persists in x_{t+1}, as the boundary between the runs that expand the two letters next to it, and its ray there is σr. (The pasts of Lemma 9.3 and the strings g_W act on strings that exclude the letter; we keep the two conventions apart.)
- **Transitions.** A cut between two unequal letters is a **transition**. Exactly one of the two letters is a 2 (the **double** of the transition). It is on the right if and only if r₀ = 2. In the next row the double has two equal children, so the cut between them is not a transition; one row later it is one.
- **Expansions of a 2.** An **orientation ray** v ∈ {1, 2}^ℕ at a letter 2 lists the colour v_j of the first run of row j + 1 of its expansions. Write W_n(v) = W_n(2; v₀ − 1, …, v_{n−1} − 1) (§0.2) and L_n(v) = |W_n(v)|, which depends only on v₀, …, v_{n−2}. So L₀ = 1 and L₁ = 2. If the double of a transition with ray r is on the right, its orientation ray is σr. Put
  ℓ₋(n) = min_v L_n(v),  ℓ₊(n) = max_v L_n(v),
  so ℓ₋(1) = ℓ₊(1) = 2. For a word W put ω(W) = #₂(W) − #₁(W). Then |E_γ(W)| = |W| + #₂(W) = (3|W| + ω(W))/2, and replacing the last colour of an expansion by the other one replaces W_n(v) by C·W_n(v), which has the same length and the opposite ω.
- **Palm derivative.** For a spatially invariant probability μ on X put Λμ(φ) = ∫ 1[x₋₁ ≠ x₀]·φ(Δx) dμ(x), and Δ̂μ = Λμ/‖Λμ‖. Then Δ̂μ is a spatially invariant probability on X, and ‖Λμ‖ = 1/b(Δ̂μ) (the density of run starts is the reciprocal of the mean run length at a run start, which is the mean of (Δx)₀). Λ is linear, and Δ̂ is continuous. [Standard facts about Palm measures and induced systems.] μ is **Palm-fixed** if Δ̂μ = μ. b(μ) is the mean letter, as in §9.0.
- **The centred Kolakoski point** z_K and its orbit closure A_K = O(z_K) are defined in §10.3. (We avoid "J", which is used in §9.7.)
- Spatially minimal, T-periodic, cycles, free and determined steps, alternatives I and II, and N are as in §§1, 9.0 and Corollary 1.1.

### 10.1 Statements

**Two maps on rays.** Define

  Υ(r) = g_{r₁}(σ²r) if r₀ = 2,  Υ(r) = g_{3−r₁}^{−1}(σ²r) if r₀ = 1. (10.1)

Give σ cost 1 and Υ cost 2. For t ≥ 0 let 𝒪_t(r) be the set of images of r under compositions of σ and Υ of total cost exactly t (𝒪₀(r) = {r}); the (σ, Υ)-orbit of r is the union of the 𝒪_t(r). For d ≥ 1, say that **t hits d for r** if some member of 𝒪_t(r) begins with 1^d 2. By §10.2, σr is the ray of the same cut one row later and Υ(r) is the ray of the cut between the two children of the double, two rows later, which is then a transition. So every member of 𝒪_t(r) is the ray of a transition in row t of any chain of lifts that realises r at a transition of row 0. The first d + 1 letters of a member of 𝒪_t(r) depend only on r₀ … r_{t+d}.

**Theorem 9 (one target).** The following are equivalences.
- (i) X is minimal ⟺ for every d there is t such that t hits d for every r.
- (ii) Alternative I ⟺ for every d, sup_r n^{−1}·#{0 ≤ t < n : t does not hit d for r} → 0 as n → ∞.
- (iii) N ⟺ for every d and every r there is t such that t hits d for r.
- (iv) A cycle (9.4) exists (equivalently, by Theorem 7, X contains an LR point) ⟺ some ray has a finite (σ, Υ)-orbit.

In (i), if t works then so does every larger cost, since 𝒪_{t+1}(r) ⊇ 𝒪_t(σr). So, for given (d, t), the condition in (i) is a finite test on the words of length t + d + 1. In (ii) the converse holds even with the limit taken for each r separately. In (iii) t can be bounded by a function of d alone, by compactness of the space of rays.

*Remark 10.1.* (a) *One-sequence form.* (i) fails if and only if, for some d, there is one left-infinite sequence … a₋₂a₋₁a₀a₁ … a_d such that, for every t, no ray with prefix a[−t, d] is hit at cost t. (A word that misses at cost t, with its first letter deleted, misses at cost t − 1, since one may shift first; the lists of missing words are finite and nonempty, and König's lemma applies.) In this form the target row is fixed; in (iii) the starting row is fixed.
(b) *Prefix counts.* A cycle (9.4) exists if and only if, for some ray r and some k ≥ 1, at most k distinct words of length k occur as prefixes of members of the (σ, Υ)-orbit of r. (The orbit is closed under σ and contains rays beginning with each letter, since Υ(1^∞) begins with 21 and Υ(2^∞) with 1. If the count fails to increase from some length k to k + 1, each prefix of length k has a unique continuation in the orbit, so the orbit is finite. Conversely a finite orbit has bounded prefix counts.)

**Theorem 10 (palindromes).** Let Z ⊆ X be spatially minimal, and suppose that Z contains arbitrarily long palindromes, or arbitrarily long words w equal to the complement of their reversal. Then T³Z = A_K. Consequently:
- (a) A spatially minimal T-periodic Z with this property equals A_K. A_K is T-fixed, and if it is proper it has no free step and is LR (Proposition 9.3). In every spatially minimal T-periodic cycle other than A_K, and in particular in every cycle with both free and determined steps, both kinds of palindromes have bounded length, with one bound for all members of the cycle.
- (b) X is minimal if and only if every spatially minimal subshift of X contains arbitrarily long palindromes (equivalently, arbitrarily long words of one of the two kinds).
- (c) In a spatially minimal T-periodic cycle other than A_K, the strings of equal consecutive first-child colours (along chains of lifts inside the cycle) have bounded length. Hence there is c′ > 0 such that, within the cycle, every h-fold expansion of a letter, even of a 1, has length at least c′(71/50)^h.
- (d) If the ergodic minimiser π of §3 (Z = X) gives positive probability to subshifts with arbitrarily long words of one of the two kinds, then π = δ_{A_K}.

**Theorem 11 (two growth rates).** (a) The limits λ₋ = lim_n ℓ₋(n)^{1/n} and λ₊ = lim_n ℓ₊(n)^{1/n} exist, and

  λ₋ = min{b(μ) : μ Palm-fixed},  λ₊ = max{b(μ) : μ Palm-fixed}.

For every spatially invariant probability μ on X and n ≥ 1,

  ℓ₋(n)/3 ≤ ∏_{j=1}^{n} b(Δ̂^j μ) ≤ ℓ₊(n), (10.2)

and ℓ₋(n)/ℓ₊(n) ≤ 3(λ₋/λ₊)ⁿ.
(b) 71/50 ≤ λ₋ ≤ 3/2 ≤ λ₊ ≤ 79/50. With Input (9.0), 1.49992 ≤ λ₋ and λ₊ ≤ 1.50008.
(c) Let Z ⊊ X be spatially minimal and T-periodic, with cycle Y₀, …, Y_{p−1}, f free steps, and means b_i as in Proposition 9.2 (so 2^f∏b_i is an algebraic integer). Then λ₋^p ≤ ∏_{i<p} b_i ≤ λ₊^p. Consequently, **if λ₋ = λ₊, then X has no proper spatially minimal T-periodic subshift**: no cycle (9.4) and no LR point (Theorem 7), and no minimal periodic cycle with free steps.

*Scope.* The exclusion in (c) concerns spatially minimal periodic subshifts only. It does not exclude a proper T-periodic subshift that is not spatially minimal and has a determined step with no continuous selector, nor the case of alternative II without any proper periodic subshift. Lemma 11.3 narrows the first case to cycles with a singular step (neither free nor with a continuous selector). *Numerics.* By (b) the two rates differ, if at all, by a factor λ₊/λ₋ ≤ 1.000107; over 33 levels that is a factor of at most about 1.0035. So finite tables of ℓ±(n) (they are known exactly for n ≤ 33, with ℓ₊(n)/ℓ₋(n) growing slowly from 4.000 at n = 13 to about 4.109 at n = 33) cannot decide whether λ₋ = λ₊.

The rates are equal if the ratio ℓ₊(n)/ℓ₋(n) is bounded, or merely if log(ℓ₊(n)/ℓ₋(n)) = o(n). An intermediate condition is

  (Σ) Σ_{n≥1} ℓ₋(n)/ℓ₊(n) = ∞,

which follows from a bounded ratio and implies λ₋ = λ₊ (otherwise (a) makes the series converge).

**Proposition 10.1 (discrepancies near the extremes).** (a) For i ≥ 1, with W ranging over the i-fold expansions W_i(v) of a 2 and L_W = |W|, put

  u_i = max_W (|ω(W)| − 3(ℓ₊(i) − L_W))/ℓ₊(i),  v_i = max_W (|ω(W)| − 3(L_W − ℓ₋(i)))/ℓ₋(i).

Then u_i, v_i ∈ [0, 1], ℓ₊(i + 1) = ℓ₊(i)(3 + u_i)/2 and ℓ₋(i + 1) = ℓ₋(i)(3 − v_i)/2 exactly. With A_n = Σ_{1≤i<n} log((3 + u_i)/(3 − v_i)) = log(ℓ₊(n)/ℓ₋(n)),

  (Σ) ⟺ Σ_{k≥0} 2^k exp(−A_{2^k}) = ∞. (10.3)

In particular (Σ) holds if u_i + v_i ≤ 3/i + 3/(i log i) for all large i, and so if |ω(W)|/|W| ≤ 3/(2i) + 3/(2i log i) for all i-fold expansions W of a 2 and all large i. Only expansions W within |ω(W)|/3 of ℓ₊(i) or of ℓ₋(i) can make u_i or v_i positive.
(b) Expand a 2 or a 1, chosen fairly, n times with independent fair colours; let L_n be the length of the result, l_n = L_n/(3/2)ⁿ, δ_n = |ω|/L_n for the result, and α_n = E(l_n δ_n). Then α_n is nonincreasing and

  n·α_{n−1}² ≤ 18 log(ℓ₊(n)/(3/2)ⁿ). (10.4)

So λ₊ = 3/2 forces α_n → 0.

**Two edges at a double.** Reflecting the whole expansion of a 2 in space gives the expansion with orientation ray ρv, where

  ρ(iu) = i·C·g_i²(u).

ρ is an involution, fixes the first letter and changes the second, and L_n(ρv) = L_n(v). A **state** is a pair x = [v] = {v, ρv}; c₀(x) is its member with second letter 1 and c₁(x) = ρc₀(x). States carry the prefix metric of c₀. A **table** of memory d is a function of the first d letters of c₀(x); tables are taken strictly positive. For a member w of a state let k(w) be one plus the index of the first 2 in w (k(w) = ∞ if w = 1^∞), and y(w) = [σ^{k(w)}w]. The two members of [v] are the two children of the 2: following a child through singletons to its first descendant 2 takes k(w) rows and reaches a 2 whose state is y(w) (§10.7). If v₀ = 2 the two costs are 1 and 1; if v₀ = 1 they are 2 and some k ≥ 3, possibly ∞. For t > 1/2 and functions f ≥ 0 on states put

  𝒜_t f(x) = Σ_{w∈x, k(w)<∞} t^{−k(w)} f(y(w)),  𝒜 = 𝒜_{3/2},  e_f = log(𝒜f/f). (10.5)

For k ≥ 1 and i ∈ {0, 1} put χ_{k,i}(y) = [1^{k−1} 2 c_i(y)]; every edge x → y(w) with k(w) < ∞ has x = χ_{k(w),i}(y(w)) for exactly one i. A **closed path** is given by a cyclic list of labels (k_j, i_j), 0 ≤ j < r: the equations x_j = χ_{k_j,i_j}(x_{j+1}), x_r = x₀, have exactly one solution (§10.7). For a table f let Θ(f) be the supremum over closed paths of |r^{−1}Σ_{j<r} e_f(x_j)|, and Θ = inf_f Θ(f). For d ≥ 2 let Θ_d be the minimum, over tables of memory d with values in [1, (3/2)^d], of the maximum over the lists of length d³ with 1 ≤ k_j ≤ 3d of the same absolute average, where e_f is computed with only the terms of cost at most 3d in (10.5).

**Theorem 12 (a closed-path test).** Put G = log(λ₊/λ₋).
- (a) max{log(2λ₊/3), log(3/(2λ₋))} ≤ Θ ≤ 2G. Hence G/2 ≤ Θ ≤ 2G, and λ₋ = λ₊ if and only if Θ = 0.
- (b) Θ_d → Θ as d → ∞. Hence λ₋ = λ₊ ⟺ liminf_d Θ_d = 0. Exact vanishing at a finite d is impossible:
  Θ_d ≥ arsinh(((3/2)^{−d−3} − (3/2)^{−3d})/2) > 0.
- (c) (One-sided certificates.) λ₊ = inf{t > 1 : 𝒜_t f ≤ f for some table f} and λ₋ = sup{t > 1 : 𝒜_t f ≥ f for some table f}.

So the remaining step for λ₋ = λ₊ is an explicit inequality: for every ε > 0 and arbitrarily large d, one table of memory d for which the product of the local ratios 𝒜f/f along every listed closed path lies between exp(−εd³) and exp(εd³). Each certificate in (c) is a finite computation on a table of memory d (about 3d·2^d exact terms and one tail bound). *[Not a result: the referee's floating-point computation of one-sided certificates gave 1.4907 ≤ λ₋ and λ₊ ≤ 1.5083 at d = 10, much weaker than Input (9.0). By (b), a certificate of this kind can only ever give a strict band around 3/2.]*

**Theorem 13 (bounded ratio).** The following are equivalent.
- (i) sup_n ℓ₊(n)/ℓ₋(n) < ∞.
- (ii) There is a function f on states, bounded above and away from zero, with 𝒜f = f everywhere (no regularity is required).
- (iii) There are tables f_j with sup_j max f_j/min f_j < ∞ and ‖e_{f_j}‖_∞ → 0.

Moreover (Σ) holds if there are tables f_j and δ_j ↓ 0 with

  ‖e_{f_j}‖_∞ ≤ δ_j,  sup_j δ_j·(max f_j/min f_j)² < ∞. (10.6)

A solution in (ii) cannot be locally constant: if f ≥ 1, 𝒜f = f, and osc_l is the supremum of |f(x) − f(x′)| over states whose canonical members share l letters, then osc_{l+2} + (3/2)^{−2}osc_l ≥ (3/2)^{−l−3} for l ≥ 2; so osc_l is not o((3/2)^{−l}).

**Theorem 14 (an entropy formula for λ₊).** Call a Borel probability β on rays w with k(w) < ∞ **admissible** if E_β k < ∞ and the states [w] and [σ^{k(w)}w] have the same distribution. Then

  log λ₊ = max_β H_β(w₁ | [w]) / E_β k, (10.7)

where the conditional entropy uses a regular conditional law; given [w], the letter w₁ determines w. Consequently λ₊ = 3/2 if and only if every admissible β satisfies

  JS(β, ρ_*β) + log(3/2)·E_β(k − 1) ≥ log(4/3), (10.8)

where JS is the Jensen–Shannon divergence with equal weights and natural logarithms. Only β with E_β(k − 1) < log(4/3)/log(3/2) ≈ 0.7095 need to be tested. Theorems 18–20 (§10.10) prove (10.8) for laws near ρ-symmetry and for regular laws.

**Theorem 15 (two witnesses).** For a two-sided sequence (ξ_j)_{j∈ℤ} of spatially ergodic probabilities on X with Δ̂ξ_j = ξ_{j+1}, and t > 0, put w₀(t) = 1 and w_{j+1}(t) = t·w_j(t)/b(ξ_{j+1}) for all j ∈ ℤ. Then λ₋ = λ₊ if and only if neither of the following exists:
- (a) such a sequence with Σ_{j∈ℤ} w_j(t) < ∞ for some t ≠ 3/2;
- (b) a spatially ergodic ξ, a number 0 < t < 3/2 and n_i → ∞ with Δ̂^{n_i}ξ → ξ weakly and ∏_{j=1}^{n_i} b(Δ̂^jξ)/t^{n_i} → 1.

Moreover, if λ₊ > 3/2, then (a) holds for every t ∈ (3/2, λ₊), and for each such t there is a Palm-fixed law of mean t with full support on X and at most countably many spatially ergodic components; these laws can be chosen mutually absolutely continuous. So full support alone cannot exclude λ₊ > 3/2.

**The fair measure and the length measure.** Let 𝔪̃ be the uniform Bernoulli measure on rays and 𝔪 its image on states (the **fair measure**); ρ preserves 𝔪̃. Write [p] for the cylinder of rays with prefix p, and ν̃ for the ρ-symmetric lift ½Σ_i (c_i)_*ν of a law ν on states.

**Theorem 16 (the tower-length measure).** (a) *Duality.* For t > 1/2 and bounded measurable f, g ≥ 0 on states,
  ∫ g·𝒜_t f d𝔪 = ∫ f·ℒ_t g d𝔪,  ℒ_t g(y) = Σ_{k≥1, i∈{0,1}} (2t)^{−k} g(χ_{k,i}(y)).
Each χ_{k,i} is injective and 𝔪(χ_{k,i}E) = 2^{−k}𝔪(E). In particular ∫ 𝒜_t f d𝔪 = (2/(2t − 1))∫ f d𝔪, so a positive 𝔪-integrable solution of 𝒜_t f = f exists only for t = 3/2; and ℒ = ℒ_{3/2} is the transition operator of the random iterated function system that applies χ_{k,i} with probability 3^{−k}.
(b) *The length measure.* This system has exactly one stationary probability ν, and for every word p of length r ≥ 1

  ν̃[p] = L_{r+1}(p)/(2·3^r). (10.9)

The fair measure 𝔪 is the stationary probability of the same maps with probabilities 2^{−k−1}.

So 𝔪 and ν are the images of two Bernoulli measures on the coding space (ℕ × {0, 1})^ℕ under the same coding map, and the coding has exact overlaps: a state x equals χ_{k,i}(y) for at most two pairs ((k, i), y), one for each member w of x with k(w) < ∞. So the fibres of the coding map are binary trees, full except over the countable set of states from which a path of edges reaches [1^∞]. On the coding space the two Bernoulli measures are mutually singular [Ka]; all the difficulty lies in the overlaps.

**Theorem 17 (densities).** Write h = dν/d𝔪 when ν ≪ 𝔪.
- (a) sup_n ℓ₊(n)/ℓ₋(n) = ess sup h / ess inf h, read as ∞ unless ν ≪ 𝔪. Also log λ₊ = log 3 + lim_n n^{−1} log max_{|p|=n} ν̃[p] and log λ₋ = log 3 + lim_n n^{−1} log min_{|p|=n} ν̃[p]. So λ₋ = λ₊ if and only if max_{|p|=n} |log(2ⁿν̃[p])| = o(n), that is, every lower and upper dyadic local dimension of ν̃ equals 1, uniformly.
- (b) Either ν ≪ 𝔪 or ν ⊥ 𝔪; and ν ≪ 𝔪 implies ν ~ 𝔪.
- (c) The nonnegative f ∈ L¹(𝔪) with 𝒜f = f 𝔪-almost everywhere are exactly the multiples of h (zero if ν ⊥ 𝔪). Every bounded nonnegative solution of 𝒜f = f agrees 𝔪-almost everywhere with such a multiple. In particular a solution as in Theorem 13(ii) forces ν ~ 𝔪 with h and 1/h bounded.
- (d) With ω_n = ω(W_n(v)) and L_n = L_n(v): ν ≪ 𝔪 ⟺ 𝔪̃(Σ_n (ω_n/L_n)² < ∞) > 0 ⟺ 𝔪̃(Σ_n (ω_n/L_n)² < ∞) = 1. A sufficient condition is Σ_n E_{𝔪̃}[ω_n²]·(4/9)ⁿ < ∞.

So bounded ratio says that dν/d𝔪 exists and is bounded above and below. An integrable solution of 𝒜f = f, which is what Perron–Frobenius-type theorems produce, carries no L^∞ information: by (a), ℓ₊(n)/ℓ₋(n) is governed exactly by ess sup h/ess inf h. The individual extremal rays play no role, since L_n is a cylinder function.

**Proposition 10.2 (uniform balance).** Let ε(N) = sup{|ω(u)|/|u| : u smooth, |u| ≥ N}. (ε(N) → 0 is uniform balance in the sense of §9.0, by the empirical-measure argument of §9.7.)
- (a) If ε(N) → 0, then λ₋ = λ₊ = 3/2.
- (b) If Σ_n ε(c·(71/50)ⁿ) < ∞ for some (equivalently every) c > 0, then sup_n ℓ₊(n)/ℓ₋(n) < ∞.

Uniform balance implies Keane's frequency statement for K, so this route to equal rates is at least as strong as that statement.

*Remark 10.2 (Weakley's conjecture and the length ratio).* Weakley [We, Cor. 9], as restated by Cassaigne and Henry [CH, Theorem 1.23], bounds the complexity of smooth words between C₁n^ρ and C₂n^ρ, ρ = log 3/log(3/2), on windows L^bs_k + 1 ≤ n ≤ ℓ^bs_{k+1} + 1. Here T_k is generation k of the tree of strong bispecial smooth words [CH, Defs 3.1, 3.9, 3.11]: T₀ = {ε} and T_{k+1} = {P_c(u) : u ∈ T_k, c ∈ {1, 2}}, where P_c(u₁…u_m) = c·(runs of lengths u₁, …, u_m in alternating colours, the first of colour 3 − c)·d, and d is the letter opposite to the last run (d = 3 − c if m = 0). Write ℓ^bs_k and L^bs_k for the least and largest length in T_k [CH, Def. 4.1]. Weakley's conjecture [CH, Conjecture 1.24] is L^bs_k ≤ ℓ^bs_{k+1} for all k ≥ 0. It is proved in [CH] over even alphabets (both letters even; Remark 4.5) and is false over odd ones (both letters odd; Remark 4.7, e.g. L^bs_5 = 86 > ℓ^bs_6 = 64 over {1, 3}); over {1, 2} it is open. These are lengths of bispecial words, not of expansions of a 2, but the two are tied up to a bounded shift of height:

  (a) for k ≥ 1, ℓ₊(k − 1) < L^bs_k and ℓ₋(k − 1) < ℓ^bs_k;
  (b) for k ≥ 0, L^bs_k ≤ ℓ₊(k + 6) − 6 and ℓ^bs_k ≤ ℓ₋(k + 6) − 6.

Consequently sup_n ℓ₊(n)/ℓ₋(n) < ∞ if and only if sup_{k≥1} L^bs_k/ℓ^bs_k < ∞ (the finitely many n, k outside the ranges of (10.24) contribute finite terms). More precisely, for n ≥ 1 and k ≥ 2,

  ℓ₊(n)/ℓ₋(n) < (3/2)^7 · L^bs_{n+1}/ℓ^bs_{n+1},  L^bs_k/ℓ^bs_k < (3/2)^7 · ℓ₊(k + 6)/ℓ₋(k + 6). (10.24)

In particular Weakley's conjecture implies a bounded ratio,

  ℓ₊(n)/ℓ₋(n) < (3/2)^8 < 25.7 for all n,

and so does its weakening L^bs_k ≤ ℓ^bs_{k+d} for a fixed d ≥ 1, with (3/2)^{d+7}. The argument does not reverse: a bounded ratio bounds the spread within each generation, but it does not by itself order consecutive generations, and we do not know whether it implies Weakley's conjecture. The numbers are far apart: L^bs_k/ℓ^bs_k ≤ 1.26 for k ≤ 12, presumably because each level adds two pad letters whose descendants dilute the spread, while ℓ₊(n)/ℓ₋(n) ≈ 4.1. So Weakley's conjecture implies bounded ratio, and hence each of the equivalent conditions of Theorem 13 and Theorem 17(a); none of those conditions is known to imply it. Cassaigne and Henry prove their lower complexity bound [CH, Thm 1.31] through the *average* length in each generation; the normalisation Σ_{|p|=r} L_{r+1}(p) = 2·3^r of (10.9) is the same fair-average identity, so Theorem 16(b) is its measure-theoretic form.

*Proof.* Every row W_j(v) with j ≥ 1 is a concatenation of alternating runs of lengths 1 and 2, so it contains neither 111 nor 222. Hence any three consecutive letters contain a 2, and a factor X of a row with |X| ≥ 3 has an image of length |X| + #₂(X) ≥ |X| + 1. Also ℓ₋(j + 1) ≤ (3/2)ℓ₋(j) for j ≥ 1, because complementary last colours give next lengths summing to 3ℓ₋(j) (§10.0).

(a) In P_c(u) each letter of u becomes one run, so the descendants of a fixed letter of u form a factor. Let k ≥ 1, let u ∈ T_k with ancestors u₁ ∈ T₁ = {12, 21}, u₂, …, u_k = u, and let Z_j be the descendants in u_j of the letter 2 of u₁. Then Z₁ = 2 and Z_{j+1} = E_γ(Z_j), where γ is the colour of the run expanding the first letter of Z_j. That colour is c or 3 − c according to the parity of the number of letters of u_j before Z_j, so changing c changes γ. Along the tree the colours γ can therefore be chosen freely, and Z_k runs through all W_{k−1}(v). Since u also contains the descendants of the other letter of u₁, |u| > |Z_k|. Taking v with L_{k−1}(v) = ℓ₊(k − 1) gives the first inequality; every u contains some Z_k, which gives the second.

(b) Fix v. Since ℓ₋(6) = 7, write W₆(v) = A₆B₆ with |A₆| = 3 and |B₆| ≥ 4, and put P₆ = ε. Suppose W_j(v) = A_jP_jB_j with |A_j|, |B_j| ≥ 3. The next row is the image of A_j, then P_j, then B_j. Let x be the last letter of the image of A_j and y the first letter of the image of B_j. Put P_{j+1} = x·(image of P_j)·y, and let A_{j+1}, B_{j+1} be what remains. By the first paragraph |A_{j+1}| ≥ |A_j| ≥ 3, and likewise for B. Runs alternate, so the image of P_j has run lengths P_j and starts with 3 − x, and y is opposite to its last run (y = 3 − x if P_j = ε). That is, P_{j+1} = P_x(P_j). Hence P_j ∈ T_{j−6} and |P_j| ≤ |W_j(v)| − 6. Moreover x is v_j or 3 − v_j according to the parity of |A_j|. So for fixed v₀, …, v₅ the choices of v₆, …, v_{k+5} select the children freely, and every word of T_k equals P_{k+6} for some v. Hence every u ∈ T_k satisfies |u| ≤ L_{k+6}(v) − 6 ≤ ℓ₊(k + 6) − 6 for some v, and taking v minimising L_{k+6}(v) gives a word of T_k of length ≤ ℓ₋(k + 6) − 6. This gives (b).

(10.24): ℓ₊(n) < L^bs_{n+1} by (a), and ℓ^bs_{n+1} ≤ ℓ₋(n + 7) ≤ (3/2)^7 ℓ₋(n) by (b) and the (3/2)-step bound (n ≥ 1). Likewise L^bs_k ≤ ℓ₊(k + 6), and ℓ^bs_k > ℓ₋(k − 1) ≥ (3/2)^{−7} ℓ₋(k + 6) by (a) and the (3/2)-step bound (k ≥ 2). Under the conjecture, ℓ₊(n) < L^bs_{n+1} ≤ ℓ^bs_{n+2} ≤ ℓ₋(n + 8) ≤ (3/2)^8 ℓ₋(n) for n ≥ 1, and the case n = 0 is trivial. The gap-d version is the same with n + 7 + d. ∎

*Checks.* Exact integer computation (scratch, not in check.sh): T_k for k ≤ 12 and all 2^n rows for n ≤ 17; (a), (b) and L^bs_k ≤ ℓ^bs_{k+1} hold throughout, e.g. L^bs_11 = 375 < ℓ^bs_12 = 451. The identity {P_{k+6}} = T_k is proved in (b); as a check it was confirmed on 44 000 random rows and exhaustively for k ≤ 10. The shift 6 is an artefact of the proof: in the data L^bs_k ≤ ℓ₊(k + 2) and ℓ^bs_k ≤ ℓ₋(k + 5), which is why (3/2)^8 is far above the observed ratio ≈ 4.1. Values: ℓ₋(6) = 7, ℓ₊(9) = 77.

**Proposition 10.3 (Weakley's order in a finite range; computer-assisted).** *[Added in version 6.4 and refereed separately.]* For 0 ≤ k ≤ 4229,

  L^bs_k < ℓ^bs_{k+1}.

So the inequality of [CH, Conjecture 1.24] over {1, 2} holds, strictly, for these k. The proposition says nothing about larger k. The method loses a factor 1 + 1/30000 per generation against a fixed margin, so for every k it leaves only the statement that L^bs_k < ℓ^bs_{k+d} once d grows linearly with k. It gives neither a fixed d nor a bounded ratio. The statement is worst case, over all pairs of words of the two generations.

*What is imported.*
- (I1) *The first 22 generations.* `code/bispecial_tree.c` lists T_k for k ≤ 22 exactly (Appendix G). At k = 22 the least and largest lengths are 26081 and 33074, and |ω| ≤ 84 (ω = #₂ − #₁, §10.0).
- (I2) *Expansions of one letter.* Let F_j be the largest |ω| of a j-fold expansion of one letter, over both letters and all colours. The values for j ≤ 30 are those of [TT, §4]; F₂₂, …, F₂₉ = 57, 73, 89, 110, 140, 178, 220, 282 are used.
- (I3) *First certificate: 28 levels, 15 rows, 50 ppm* [DB, Lemma 2, Theorem A]. Let v be a finite smooth word and v₁, …, v₂₈ successive expansions of v, with arbitrary first colours. Put V = |v₁₄| + … + |v₂₈| and J = ω(v₁₄) + … + ω(v₂₈). Then

  −V/20000 − 3391.68195 ≤ J ≤ V/20000 + 3588.8764. (10.25)

- (I4) *Second certificate: 26 levels, 1 row, 100 ppm* [DB, Theorem C]. |ω(w)| ≤ 10⁻⁴·|w| + 2769 for every finite smooth word w. It is used only in the remark after the proof.

Each certificate is an exhaustive search made by two separately written programs with equal totals. We do not rerun them here.

*Proof.* **1. One step.** For u ∈ T_t put S(u) = |u| + 4. By the definition of P_c, |P_c(u)| = |u| + #₂(u) + 2, and P₁(u), P₂(u) are complements of each other. So

  S(P_c(u)) = (3S(u) + ω(u))/2, and the two children of u have equal S and opposite ω. (10.26)

D(P_c(u)) = u, since the two end runs are single, so all words of T_t are smooth.

**2. Strips.** A *strip of s steps* is a word α_s obtained from α₀ = ε by α_{i+1} = c_i·E_{3−c_i}(α_i), with arbitrary c_i ∈ {1, 2}. Let v ∈ T_m and let u ∈ T_{m+s} be a descendant of v. Then

  u = α·I·β,

where I is an s-fold expansion of v, α is a strip of s steps and β is a strip of s steps read backwards. Indeed P_c(αIβ) is c, then the runs that expand α, then those of I, then those of β, then the last letter. The first two pieces form the next strip. The last letter is opposite to the letter before it, so the last two pieces, read backwards, form a next strip too.

Let G_s be the largest |ω| of a strip of s steps. With m = 0 we get |ω(u)| ≤ 2G_s for u ∈ T_s, and the strips of s steps are exactly the parts of the words of T_s to the left of the central gap. So `bispecial_tree` gives G_s exactly for s ≤ 22, with G₂₂ = 64. For larger s look at the single letter α₁: its (s − 1)-fold expansion is the right end of α_s, and what stands to the left of it is a strip of s − 1 steps. So

  G_s ≤ G_{s−1} + F_{s−1}. (10.27)

*Bounds up to height 31.* Let a_t ≤ S(u) ≤ A_t for all u ∈ T_t. For t ≤ 22 take the exact extremes. By (10.26) and |ω| ≤ d_t on T_t, with d₂₂ = 84 and d_t = 2G_t for t > 22,

  A_{t+1} = ⌊(3A_t + d_t)/2⌋, a_{t+1} = ⌈(3a_t − d_t)/2⌉ (10.28)

are bounds for the next height. They give a₃₁ = 987313 and A₃₁ = 1287107, and A_k < a_{k+1} for 0 ≤ k ≤ 30. This proves the proposition for k ≤ 30.

**3. Fifteen rows.** Let u₀ = ε, u₁, u₂, … be a path in the tree, S_t = S(u_t), and for t ≥ 28 put

  U_t = S_{t−14} + … + S_t, J_t = ω(u_{t−14}) + … + ω(u_t).

By (10.26), U_{t+1} = (3U_t + J_t)/2. Apply step 2 to v = u_{t−28}, with s = 14, …, 28: each of the 15 words is an ordinary expansion of v between two strips. These expansions are successive, so (10.25) holds for them, with V ≤ U_t. The strips contribute at most P = 2(G₁₄ + … + G₂₈) = 5044 to |J_t|. Put b = 1/20000, q_± = 3/2 ± b/2, B₊ = 3588.8764 + P, B₋ = 3391.68195 + P. Then −bU_t − B₋ ≤ J_t ≤ bU_t + B₊. With c₊ = B₊/(1 + b) and c₋ = B₋/(1 − b) this gives

  U_{t+1} + c₊ ≤ q₊(U_t + c₊), U_{t+1} − c₋ ≥ q₋(U_t − c₋) for t ≥ 28. (10.29)

By (10.28), 2963926 ≤ U₃₁ ≤ 3843743 on every path. Put X = 3843743 + c₊ and Y = 2963926 − c₋ > 0.

**4. From fifteen rows back to one word.** Let n ≥ 31 and u ∈ T_n. Keep the path up to the parent of u. Choose the last letter c of u at random, 1 or 2 with probability ½ each, and then 14 further steps in the same way, independently. This is a device for one fixed word; no typical word is meant. S_n does not depend on the choice, by (10.26). Every later ω has mean 0 given the steps before it, so S_{n+i} has mean (3/2)^i S_n. Hence U_{n+14} has mean κS_n with κ = Σ_{i=0}^{14}(3/2)^i. On every one of these paths (10.29) can be used from height 31 to height n + 14. So

  q₋^{n−17}·Y < κS(u) < q₊^{n−17}·X for all u ∈ T_n, n ≥ 31. (10.30)

**5. Comparison.** Let k ≥ 31, u ∈ T_k and u′ ∈ T_{k+1}. If |u| ≥ |u′|, then (10.30) gives q₋^{k−16}Y < q₊^{k−17}X, that is (q₊/q₋)^{k−17} > q₋Y/X. For k = 4229 the opposite inequality (q₊/q₋)^{4212} ≤ q₋Y/X holds, and hence it holds for all smaller k. `code/bispecial_range.py` checks this in exact rational arithmetic, together with (10.28) and the sums. ∎

*Remarks.* (a) *With the second certificate alone.* (I4) gives |ω(u)| ≤ 10⁻⁴·S(u) + 2769 for each single word of T_t. So (10.29) holds with one row in place of fifteen, and step 4 is not needed. Starting from the same bounds at height 31, this gives the order for k ≤ 2060. (b) *With fewer lists.* If only the lists for k ≤ 18 are used (one second of computation), the first certificate gives k ≤ 2977. (c) *Data.* The ratio L^bs_k/ℓ^bs_{k+1} increases slowly in the lists, from 0.8396 at k = 14 to 0.8453 at k = 21. We draw no conclusion from this.

### 10.2 The cut calculation

**Lemma 10.1 (rays at transitions).** Let x₀, x₁, … be a chain of lifts in X, and let r be the ray at a transition of x_t.
- (a) The cut is a transition of x_{t+1}, with ray σr.
- (b) The cut between the two children of the double is not a transition of x_{t+1}; it is a transition of x_{t+2}, with ray Υ(r) as in (10.1).
- (c) Every ray occurs: for every r there is a chain of lifts with a transition of x₀ whose ray is r.

*Proof.* (a) The runs that expand the two letters next to the cut have opposite colours, and the run after the cut is coloured r₁.
(b) *Double on the right (r₀ = 2).* Its children in x_{t+1} are r₁r₁. In x_{t+2} the first child expands to a run of colour r₂ (the cut of (a) has ray σr), so the string of first-child colours at the cut between the two children (which excludes the letter) is obtained by crossing the letter r₁: it is g_{r₁}(σ²r). In x_{t+2} this cut is a transition, and its ray (which includes the letter) is that string. *Double on the left (r₀ = 1).* Its children are (3 − r₁)(3 − r₁), followed by the first child r₁ of the letter after the cut. If z is the string at the cut between the two children, crossing the second child gives the string at the old cut: g_{3−r₁}(z) = σ²r. So z = g_{3−r₁}^{−1}(σ²r).
(c) Take x₀ ∈ X with a transition whose letter after the cut is r₀ (both letters occur in every point), and lift with the first-child colours r₁, r₂, … (Lemma 0.1). ∎

`code/rays_and_towers.py` checks (10.1) on 3000 random towers of height 9 (Appendix D).

**Lemma 10.2 (the growing double).** Let r be a ray, and consider a chain of lifts realising r at a transition of x₀.
- (a) *Bounded start.* Some composition of σ and Υ of cost at most 4 maps r to a ray r′ with r′₀ = r′₁. (If r_k = r_{k+1} for some k ≤ 4, apply σ^k. Otherwise r₀ … r₅ alternate; apply σ at most once to reach a ray beginning with 21212; Υ maps it to a ray beginning with 122, and σ then gives 22.)
- (b) At a transition with ray r′, r′₀ = r′₁, the double emits 22. Take as **root** the member of this 22 nearer to the transition, a 2 in the next row. Then, in every later row t, every cut of the descendant interval of the root, including the two exterior cuts, satisfies: a transition has its ray in 𝒪_t(r); a cut that is not a transition is one in row t + 1, with ray in 𝒪_{t+1}(r). From two rows after the root on, both exterior cuts are transitions.

*Proof of (b).* The outer cut of the root is the old transition, with ray σr′; the inner cut is the cut inside the 22, which becomes a transition one row later with ray Υ(r′). Induction on t: a transition persists with ray σ applied (Lemma 10.1(a)), and a non-transition becomes a transition with its ray in 𝒪_{t+1}(r) by the induction hypothesis. The new cuts of row t + 1 are the cuts between the two children of the 2s of row t. Every 2 has a transition among its two neighbouring cuts in the interval (222 is not smooth, and a 2 inside a 22 has a transition on its other side), and Lemma 10.1(b) at that transition gives the ray of the new cut in 𝒪_{t+2}(r). Costs are counted from r. ∎

The descendant interval of the root in row t is an expansion of a 2, of length at least c(71/50)^t (Lemma 9.2).

**Markers.** For every prefix p of length k there is a smooth word U with a marked position such that, in every chain of lifts, an occurrence of U at the marked position of a row x_s with s ≥ k − 1 certifies a transition in x_{s−k+1} whose ray begins with p, located at a position determined by the occurrence. (Realise p at a transition of a chain of lifts, and let U be a factor of row k − 1 with a collar long enough to decode the k − 1 derivatives below it and the intervening cuts, as for the padded markers of §9.7.) We may enlarge U to contain, in addition, the complete descendant intervals of the two letters next to the certified transition, so that an occurrence of U inside the descendant interval of the root of Lemma 10.2 certifies a transition that lies within the root's descendant interval of row s − k + 1, or on one of its exterior cuts. We may also make U longer than every tile W_j(2; ·) with j below any prescribed bound, so that U cannot occur in the first rows of an expansion.

### 10.3 The centred Kolakoski point

**Lemma 10.3.** (a) There is z_K ∈ X such that for every R there is n₀ with (E₀ⁿy)[−R, R] = z_K[−R, R] for all y ∈ X and n ≥ n₀. Moreover E₀z_K = z_K, Δz_K = z_K, z_K[−j] = z_K[j] for all j, and z_K[0, ∞) = K.
(b) If a transition of a chain of lifts has a ray beginning with 1^d 2, then d rows later the row agrees with C·z_K on [−R(d), R(d)] around the first-child descendant of the letter after the cut, where R(d) → ∞ depends only on d.
(c) A_K := O(z_K) satisfies T A_K = A_K. If C·z_K ∈ A_K, then A_K = X. So if A_K is proper, C·z_K ∉ A_K.

*Proof.* (a) After one application of E₀ the letter at 0 is 1 and the letter at −1 is 2. After two, the letter at 0 is a singleton 1 between two 2s (the block 2212 on [−2, 1]). From then on the fixed central block expands, with its central colour fixed, to a longer fixed block; since the letters at −1 and 1 are 2s, each expansion adds at least one letter on each side. This gives the uniform convergence, and E₀z_K = z_K, Δz_K = z_K. Expanding a block symmetric about a singleton central 1 of colour 1 gives a block of the same kind, so z_K is symmetric. Since E₀z_K = z_K, the runs of z_K from 0 on have lengths z_K[0], z_K[1], … and colours 1, 2, 1, …; this self-reading property with first letter 1 defines K.
(b) Centre the rows at the first-child descendants of the letter after the cut. If the ray begins with 1^d 2, rows t + 1, …, t + d − 1 are obtained from row t by applying E₀ at the centre, and row t + d by E₁ = C·E₀. Apply (a).
(c) T A_K = O(Δz_K) = A_K by §0.4. If C·z_K ∈ A_K, then C·A_K ⊆ A_K, so C·A_K = A_K. A complement-invariant subshift with T A_K = A_K contains both lifts of each of its points (Lemma 0.1), hence every tile W_h(2; b), hence every smooth word (Corollary 0.4(b)), and A_K = X. ∎

### 10.4 Proof of Theorem 9

**Lemma 10.4 (bounded hitting under N).** Assume N. For every smooth word U there is H such that, for every b ∈ {0, 1}^H, U is a factor of W_j(2; b) for some j ≤ H.

*Proof.* Otherwise, by König's lemma, there is an infinite string b with U not a factor of any W_j(2; b). Embed the rows in points of X and centre them along a descendant path through site 3 of W₇, as in the proof of (4.2), so that the margins grow without bound on both sides. A weak limit of the centred rows of large index gives a point x all of whose derivatives Δ^i x omit U (each window of Δ^i x is, for large j, a window of row j − i). The closure of the union of the orbit closures O(Δ^i x), i ≥ 0, is a subshift Y with ΔY ⊆ Y that omits U, so it is proper. This contradicts N. ∎

*Proof of Theorem 9.* Fix d, and let U_d be a marker (§10.2) for the prefix 1^d 2, enlarged as described there. An occurrence of U_d in row s of the root's descendant interval (Lemma 10.2) certifies a transition of row s − d, in that interval or on its boundary, whose ray begins with 1^d 2. By Lemma 10.2(b) this ray lies in 𝒪_{s−d}(r): s − d hits d for r.

(i) ⟹. If X is minimal, it is uniformly recurrent, so U_d occurs in every smooth word longer than some N_d. The root lies in a row at most 5, so its descendant interval in row s has length at least c(71/50)^{s−5}, uniformly in r. So every large cost hits d, for every r.
(i) ⟸. Let Z ⊆ X be spatially minimal and z ∈ Z. Choose t with t hits d for every r. Row 0 of the chain Δ^{t+d}z, …, Δz, z has a transition; its ray in this chain is known to length t + d + 1; extend the chain beyond z arbitrarily, which gives a ray r. A member of 𝒪_t(r) beginning with 1^d 2 is the ray of a transition of row t (Lemma 10.1), and its first d + 1 letters depend only on the chain up to z. By Lemma 10.3(b), z contains the central block of C·z_K of radius R(d). Letting d → ∞, C·z_K ∈ Z. So every spatially minimal subshift of X contains C·z_K, and they all coincide: X has a unique spatially minimal subshift Z₀. C·Z₀ and T Z₀ are spatially minimal (§9.0), so C·Z₀ = Z₀ = T Z₀. As in Lemma 10.3(c), Z₀ contains every tile W_h(2; b), so Z₀ = X, and X is minimal.
(ii) ⟹. Under I, by (4.2) and §4.3, d(U_d) = 1, and the fraction of levels j < n at which U_d is not a factor of W_j(b) tends to 0 uniformly in the string b and over translated windows of levels. The rows of the root's descendant interval are W_j(b′) for a string b′ read off the chain. With the bounded start (the root lies in a row at most 5) and the fixed decoding depth d, the misses among costs t < n are o(n) uniformly in r.
(ii) ⟸. Under II let π be the ergodic minimiser of §3 (Z = X); π ≠ δ_X (§4.4). We claim C·z_K ∉ Y for π-almost every Y. The event E = {A_K ⊆ Y} satisfies E ⊆ T^{−1}E (T A_K = A_K), so it is invariant mod π and π(E) ∈ {0, 1}. If C·z_K ∈ Y with positive probability, then z_K = Δ(C·z_K) ∈ TY, so π(T^{−1}E) > 0 and π(E) = 1. Then δ_{A_K} is a stationary law with ∫f dδ_{A_K} ≤ ∫f dπ, with equality only if Y = A_K almost surely (f is strictly increasing); by minimality of π, Y = A_K almost surely. Since π ≠ δ_X, A_K is proper, and C·z_K ∉ A_K (Lemma 10.3(c)), a contradiction. So some central block of C·z_K is absent from L(Y) with positive probability, and by Lemma 3.1(ii) it is absent from L(Y_j) for a positive density of j, in a history as in Lemma 3.1. Choose d with R(d) at least the radius of that block. Take z₀ ∈ Y₀ with a transition of ray r, and lifts z_j ∈ Y_j (Lemma 3.1(iv)). A hit at cost t would place the block in Y_{t+d} (Lemma 10.3(b)), so t misses d for a positive density of t, for this one r.
(iii) ⟹. Apply Lemma 10.4 to U_d inside the descendant interval of the root; U_d is longer than every tile of the first rows, so it occurs at a depth where it decodes to a hit.
(iii) ⟸. If N fails, let Y ⊊ X with ΔY ⊆ Y. If A_K is proper, take a chain of lifts inside A_K (T A_K = A_K), and if A_K = X, inside the proper subshift Y* = ⋂_n TⁿY, which satisfies T Y* = Y* (Δ is continuous and the intersection is decreasing). In the second case C·z_K ∉ Y*, since otherwise z_K ∈ T Y* = Y* and X = A_K ⊆ Y*. In both cases some central block of C·z_K is missing from every row, so, for d with R(d) at least its radius, no cost hits d for the ray of any transition of row 0.
(iv) ⟹. Given a cycle (9.4), realise a two-sided path of G₀ and its iterated children as a chain of lifts (the rows are bi-infinite label sequences of the G_i, i mod p; they are smooth by §9.7). The ray of a transition is determined by the vertex after the cut and the row index mod p, so there are finitely many such rays, and by Lemma 10.1 they are closed under σ and Υ. Transitions exist, since bits alternate along edges.
(iv) ⟸. Let r have a finite orbit O. In the chain of Lemma 10.2 (whose start stays in O), the letter-including ray of every site of the root's descendant interval, read at the cut to its left, lies in O if that cut is a transition, and is a letter followed by a member of O otherwise; so there are at most 2|O| of them. Centre row t at a site of the descendant interval at distance at least c(71/50)^t/2 from its ends, and take a limit point x ∈ X as t → ∞. For fixed h, the ancestor in row t − h of the centre is at distance at least c(71/50)^t/(2C₀(79/50)^h) → ∞ from the ends (each site has at most C₀(79/50)^h descendants h rows later, Lemma 9.2), so every typed key of depth h of x is a prefix of one of these rays. Hence |K_h(x)| ≤ 2|O| for every h, and Theorem 7 ((ii) ⟹ (iii)) gives a cycle (9.4). ∎

### 10.5 Proof of Theorem 10

Take centred limits of the long words. *A palindrome of odd length* gives a point x ∈ Z with x[−j] = x[j]. The run containing 0 is symmetric about 0, so it is a singleton, and Δx is again symmetric about 0 with a 1 at 0; so is every further derivative. Each derivative is then E₀ or E₁ of the next at the central site, with E₀ from the first derivative on (central letter 1), so Δx = z_K by Lemma 10.3(a), and x ∈ {z_K, C·z_K}. *A palindrome of even length* gives x[−1 − j] = x[j]; the run containing −1 and 0 is a 22, and Δx is symmetric about a central 2, so Δx = C·z_K by the previous case. *A word equal to the complement of its reversal* has even length and gives x[−1 − j] = C·x[j]; the centre is a transition and the run lengths are symmetric about it, so Δx has a palindrome of even length about its centre and Δ²x = C·z_K. In all cases Δ³x is a shift of z_K, so z_K ∈ T³Z, and T³Z = A_K by minimality (§9.0).
(a) If T^pZ = Z, then Z = T^{3p}Z = T^{3p−3}A_K = A_K. A_K is T-fixed; if it were free it would contain both lifts of every point and equal X, so if proper it has no free step, and Proposition 9.3 (p = 1) applies. A cycle other than A_K, and in particular a cycle with free and determined steps, therefore has bounded palindromes of both kinds in each of its finitely many members.
(b) If X is minimal, it contains the central blocks of z_K, which are palindromes. Conversely, given a spatially minimal W, take a spatially minimal subset Z of the closed shift-invariant set Δ^{−3}W; then T³Z is a spatially minimal subset of W, so T³Z = W. If every spatially minimal subshift has long palindromes of one kind, then W = A_K for every spatially minimal W. So A_K is the unique spatially minimal subshift; C·A_K and T A_K are spatially minimal, hence equal to A_K, and A_K = X as in Lemma 10.3(c). So X is minimal.
(c) If arbitrarily long strings of first-child colour 1 occurred, then by compactness (the cycle has finitely many members) one member would contain points that agree with E₀ⁿy, centred at the site, on larger and larger windows, and so would contain z_K (Lemma 10.3(a)). That member is spatially minimal, so it equals A_K, and then the cycle is {A_K}, since T A_K = A_K. For strings of colour 2, follow instead the last child of the left neighbour; reflection exchanges first and last children and preserves smoothness, and z_K is symmetric. So both kinds of strings are bounded. A letter 1 keeps a single descendant only while its colours are 1, so after a bounded number of rows it reaches a 2, which then grows at least like c(71/50)^h (Lemma 9.2).
(d) The centring argument puts A_K in T³Y with positive probability. As in the proof of Theorem 9(ii), the event A_K ⊆ Y then has probability 1, and strict minimisation against δ_{A_K} gives Y = A_K almost surely. ∎

So under II with no proper periodic subshift, the rows of the minimiser have, almost surely, a finite bound on both kinds of palindromes (we do not obtain one bound for all rows).

### 10.6 Palm-fixed laws: proofs of Theorem 11 and Proposition 10.1

*Proof of (10.2).* For a spatially invariant μ, the density of run starts is ‖Λμ‖ = 1/b(Δ̂μ). Iterating, the density of n-starts (images of the cuts of Δⁿx) is ∏_{j=1}^n 1/b(Δ̂^jμ), so the mean length of the n-tile at an n-start, under the Palm law of n-starts, is ∏_{j=1}^n b(Δ̂^jμ). The n-tile of a source letter 2 has length between ℓ₋(n) and ℓ₊(n). A source 1 either keeps a single descendant or reaches a 2 after j ≥ 1 rows, and then has length at most ℓ₊(n − j) ≤ ℓ₊(n), since ℓ₊ is nondecreasing. At least a third of the source letters are 2s (no 111). ∎

*Proof of Theorem 11(a).* Let 𝒫 be the compact convex set of spatially invariant probabilities on X; Δ̂ maps 𝒫 continuously into itself. For a Δ̂-invariant probability Π on 𝒫, integrating the logarithm of (10.2) gives n∫log b dΠ ≤ log ℓ₊(n) and log(ℓ₋(n)/3) ≤ n∫log b dΠ for every n. Conversely, for each n choose v with L_n(v) = ℓ₊(n), and realise W₀(v), …, W_n(v) at [0, L_i(v)) in points x_i of a chain of lifts. The site sums ξ_i = Σ_{0≤j<L_i(v)} δ_{S^j x_i} satisfy Λξ_i = ξ_{i−1} exactly, because each expanded interval consists of complete runs. For η_i = ξ_i/L_i(v) this gives Δ̂η_i = η_{i−1} and b(η_{i−1}) = L_i(v)/L_{i−1}(v), so Σ_{i<n} log b(η_i) = log ℓ₊(n). Since L_i(v) ≥ c(71/50)^i, every weak limit of the empirical laws n^{−1}Σ_{i<n} δ_{η_i} is carried by 𝒫, and it is Δ̂-invariant by telescoping (Λ is continuous on these laws, whose run-start mass is at least ½). Its drift ∫log b dΠ is the limit of n^{−1}log ℓ₊(n) along the subsequence. Together with the first inequality, n^{−1}log ℓ₊(n) converges to the largest drift of a Δ̂-invariant Π; likewise n^{−1}log ℓ₋(n) converges to the smallest.

*From invariant Π to fixed laws.* Let log λ be an extreme drift, attained (by compactness and convexity) at an ergodic Π, and take a two-sided sequence (η_i)_{i∈ℤ} in 𝒫 with Δ̂η_i = η_{i+1}, generic for Π in both time directions. Put w₀ = 1 and w_{i+1} = λw_i/b(η_{i+1}) for i ∈ ℤ. By Birkhoff's theorem in both directions, log w_i = o(|i|), so Z_N = Σ_{|i|≤N} w_i grows subexponentially, and along a subsequence (Z_{N+1} − Z_{N−1})/Z_N → 0 (a positive lower bound would force geometric growth every two steps). Since Λη_i = η_{i+1}/b(η_{i+1}), the laws ν_N = Z_N^{−1}Σ_{|i|≤N} w_iη_i satisfy

  λΛν_N − ν_N = (w_{N+1}η_{N+1} − w_{−N}η_{−N})/Z_N,

which tends to 0 along the subsequence. A limit ν satisfies λΛν = ν, so ‖Λν‖ = 1/λ, Δ̂ν = ν and b(ν) = λ. Conversely δ_μ is Δ̂-invariant for every Palm-fixed μ, with drift log b(μ). So λ₋ and λ₊ are the least and largest means of Palm-fixed laws. Applying (10.2) to these two laws gives ℓ₋(n)/3 ≤ λ₋ⁿ and λ₊ⁿ ≤ ℓ₊(n), hence ℓ₋(n)/ℓ₊(n) ≤ 3(λ₋/λ₊)ⁿ. ∎

*Proof of Theorem 11(b).* ℓ₊(1) = ℓ₋(1) = 2. For n ≥ 1, the two expansions W and C·W with complementary last colours have equal length and next lengths summing to 3|W|, so ℓ₊(n + 1) ≥ (3/2)ℓ₊(n) and ℓ₋(n + 1) ≤ (3/2)ℓ₋(n). The outer bounds are Lemma 9.2 and Input (9.0). ∎

*Proof of Theorem 11(c).* Let v₀ and the means b_i = b(μ_i) be as in §9.8, and let μ⁰ be any spatially invariant probability on Y₀ with window vector v₀. Put μ^{j+1} = L_{j mod p}μ^j (the lifting laws of §9.8). Since v(L_iμ) depends only on v(μ) and v₀ is fixed by the composition around the cycle, b(μ^j) = b_{j mod p}. Λ(L_iμ)(ψ) = b(μ)^{−1}∫Σ_e w(z, e) ψ(ΔE_e z) dμ(z) = b(μ)^{−1}∫ψ dμ, since the run starts of the lifted law are the sites s = 0 and ΔE_e z = z; so Δ̂(L_iμ) = μ. Hence Δ̂^j μ^n = μ^{n−j}, and (10.2) at n = kp gives ℓ₋(kp)/3 ≤ (∏_{i<p} b_i)^k ≤ ℓ₊(kp). Taking k-th roots, λ₋^p ≤ ∏b_i ≤ λ₊^p. If λ₋ = λ₊, both equal 3/2 by (b), so 2^f∏b_i = 3^p/2^{p−f} with f < p (Proposition 9.2), a rational non-integer that is an algebraic integer, which is impossible. ∎

*Proof of Proposition 10.1.* (a) By §10.0, the next lengths of W and C·W are (3L_W ± |ω(W)|)/2. So ℓ₊(i + 1) = max_W (3L_W + |ω(W)|)/2 = ℓ₊(i)(3 + u_i)/2, and likewise ℓ₋(i + 1) = ℓ₋(i)(3 − v_i)/2. An extreme W gives u_i, v_i ≥ 0, and |ω(W)| ≤ L_W gives u_i, v_i ≤ 1. A_n = log(ℓ₊(n)/ℓ₋(n)) (ℓ±(1) = 2) is nondecreasing, so ℓ₋(n)/ℓ₊(n) = e^{−A_n} is nonincreasing and Cauchy's condensation test gives (10.3). If u_i + v_i ≤ 3/i + 3/(i log i) eventually, the Taylor remainders of log((3 + u)/(3 − v)) are summable and A_n ≤ log n + log log n + O(1), so the condensed series diverges. A bound ε_i on |ω(W)|/|W| gives u_i ≤ ε_i and v_i ≤ ε_i/(1 − ε_i/3).
(b) Reveal first the source letter and then, at each step, the colour of the last row needed. Given the past, l_{n+1} = l_n(1 ± δ_n/3) with a fair sign, since the newest colour complements the current row and so changes the sign of ω and not δ_n (l₀ = δ₀ = 1). By (1 + s)log(1 + s) + (1 − s)log(1 − s) ≥ s²,
  E l_{n+1}log l_{n+1} − E l_n log l_n ≥ E(l_nδ_n²)/18.
Since E l_n = 1 and l_n ≤ ℓ₊(n)/(3/2)ⁿ, summing gives Σ_{k<n} E(l_kδ_k²) ≤ 18 log(ℓ₊(n)/(3/2)ⁿ), and α_k² ≤ E(l_kδ_k²) by Cauchy–Schwarz. α_n is nonincreasing: the (n+1)-fold expansion of the source is the concatenation of the n-fold expansions of its children, each child has a fair source and, given it, fair remaining colours (the colour strings at the children are images of the global one under the bijections g), and the expected number of children is 3/2; so E|ω_{n+1}| ≤ (3/2)E|ω_n| by the triangle inequality. ∎

### 10.7 The two-edge graph: proofs of Theorems 12 and 13

Write q = 3/2 in this subsection and the next two.

*The reflection.* Reflecting the expansion of a 2 in space keeps the two first children ii (v₀ = i) and reverses each later row. The colours at the cut after them are g_i²(u) for v = iu, and reading leftwards changes each later starting colour to the opposite one (every old cut is a run boundary after expansion). This gives ρ(iu) = i·C·g_i²(u) at every depth, including the order of children. C·g_a·C = g_a^{−1} (induction on length), so ρ is an involution; it fixes the first letter and changes the second, since g_i² fixes the first letter of its argument. `code/rays_and_towers.py` checks ρ against the reflected towers for all rays of length at most 12.

*The edges.* For the first child of the root, an initial string of 1s in v represents singletons, each with one child; the first 2 of v, at index k(v) − 1, marks the first descendant 2, in row k(v), whose orientation ray is σ^{k(v)}v. For the second child apply the same rule to the reflected tower, that is, to ρv. So the expansion tree of a 2, with its descendant 2s as nodes, is the tree of paths of edges x → y(w), and

  L_n(v) = Σ_{w∈{v, ρv}} [ L_{n−k(w)}(σ^{k(w)}w) if k(w) ≤ n; 1 otherwise ]  (n ≥ 1). (10.10)

(The second case counts the single descendant of a child that has not reached a 2, including a child that never does.) Every state has an edge of cost at most 2, so 𝒜1 ≥ q^{−2}. For bounded continuous f, 𝒜_t f is continuous (truncate the costs uniformly).

*Closing.* If two states have the same first letter, their canonical members agree on two letters (the second letter is 1), and so do their other members, because ρ preserves the length of common prefixes. χ_{k,i}(y) has first letter 1 if k ≥ 2 and 2 if k = 1, and a further map χ_{k′,i′} adds k′ ≥ 1 letters to a common prefix. So the images of any two states under a composition of l maps agree on at least l + 1 letters. Hence a cyclic list of labels has exactly one solution (iterate the list backwards from any state and use compactness), and a state is determined, to its first l letters (l ≥ 2), by its next l edge labels.

*Proof of Theorem 12(a), lower bound.* Fix a table f of memory d and put D_f = Θ(f). For a path x₀ → x₁ → … → x_j of finite edges, close its own labels into a closed path x′₀, …, x′_{j−1}. At distance l ≥ 2 from the end, x_i and x′_i agree on at least l letters. For l ≥ d the tables agree, edges of cost at most l − d have the same cost and the same next table entry, and the longer edges contribute at most 2 max(f) q^{d−l}, while 𝒜f ≥ q^{−2}min(f). So |e_f(x_i) − e_f(x′_i)| is summable in l, and

  |Σ_{i<j} e_f(x_i)| ≤ jD_f + C_f, (10.11)

with C_f independent of j and of the costs. Use the probabilities p(w | x) = q^{−k(w)}f(y(w))/𝒜f(x) on the finite edges (zero on an infinite one). Starting at a 2, they define a probability on the paths of its expansion tree (singletons are followed deterministically), and a path of j completed edges of total depth h has mass exactly

  q^{−h}·(f(x_j)/f(x₀))·exp(−Σ_{i<j} e_f(x_i)). (10.12)

Let B = max f/min f. A 2 at depth n is reached after j ≤ n edges with h = n, so by (10.11) its mass is at least B^{−1}e^{−C_f}(q e^{D_f})^{−n}. These masses sum to at most 1, so there are at most Be^{C_f}(qe^{D_f})ⁿ 2s at depth n, and since every three consecutive letters contain a 2, ℓ₊(n) ≤ 3Be^{C_f}(qe^{D_f})ⁿ + 2. Hence λ₊ ≤ q e^{D_f}. For the other side take any site at depth n ≥ 1 with positive mass; if it is a singleton, finish its chain to the next 2, which has the same mass, total depth h ≥ n and at most n completed edges (the last choice was made before depth n). By (10.11) and (10.12) its mass is at most Be^{C_f}q^{−n}e^{nD_f}. The masses of the sites at depth n sum to 1, so ℓ₋(n) ≥ B^{−1}e^{−C_f}(q e^{−D_f})ⁿ and λ₋ ≥ q e^{−D_f}. Take the infimum over f. ∎

*Proof of Theorem 12(a), upper bound.* Let a_j = 𝒜^j 1: the sum of q^{−h} over the j-th returns to a 2 (at most 2^j of them), each at its depth h ≥ j. Uniformly in the starting state,

  a_j ≤ Σ_{h=j}^{2j} ℓ₊(h)q^{−h} + 2^j q^{−2j}.

For t > λ₊ choose C_t with ℓ₊(l) ≤ C_t t^l for all l ≥ 0. The sites at depth 2j either lie below a j-th return at depth h ≤ 2j (at most C_t t^{2j−h} each, and t^{−h} ≤ q^{−h}) or below a path with fewer than j completed returns; the choices made along the latter form a prefix-free set of strings of length at most j, so there are at most 2^j of them. So ℓ₋(2j) ≤ 2^j + C_t t^{2j}a_j. Since λ₋ ≥ 71/50 > √2, 2^j = o(ℓ₋(2j)), and

  limsup_j j^{−1}log max a_j ≤ 2 log(λ₊/q) ≤ 2G,  liminf_j j^{−1}log min a_j ≥ −2G.

For α > 2G put f_N = Σ_{j=0}^{2N} e^{−α|j−N|}a_j. Choose γ strictly between 2G and α and C with C^{−1}e^{−γj} ≤ a_j ≤ Ce^{γj}. In 𝒜f_N = Σ_j e^{−α|j−N|}a_{j+1} the coefficients differ from those of f_N by factors in [e^{−α}, e^{α}], except for the missing term e^{−αN}a₀ and the extra term e^{−αN}a_{2N+1}. Both are o(a_N) uniformly: a_{2N+1} = 𝒜^N a_{N+1} ≤ (max a_{N+1})a_N by positivity. So e^{−α} − o(1) ≤ 𝒜f_N/f_N ≤ e^{α} + o(1). Approximating the positive continuous f_N by tables with small relative error and letting α ↓ 2G gives Θ ≤ 2G. ∎

*Proof of Theorem 12(b).* A fixed table, rescaled into [1, q^d], is admissible for every large d; the lists of length d³ are closed paths, and truncating the costs above 3d omits at most one term of (10.5) (only the member without an edge of cost at most 2 can have cost above 3d), which changes e_f by at most B q^{1−3d}. So limsup Θ_d ≤ Θ. Conversely, take a table f attaining Θ_d (memory d, values in [1, q^d]), a closed path with any costs, and N repetitions of it, cut into consecutive blocks of d³ edges. In each block replace costs above 3d by 3d, keeping i, and close the block's list. Compare the original states x_i (with untruncated e_f) with the states x′_i of the closed list (with truncated e_f). Except at the last 3d positions of a block they agree on at least 3d − 1 letters: a changed label itself prescribes 3d − 1 initial 1s on both sides, and unchanged labels propagate agreement. Edges of cost at most 2d − 1 then see the same next d-letter entry, longer edges contribute at most 2q^{−d} to 𝒜f (f ≤ q^d), and 𝒜f ≥ q^{−2}; so the error is O(q^{−d}) per position. At the last 3d positions the error is O(d) per position, by the range of f and the edge of cost at most 2. A leftover partial block contributes O(d⁴/(N·r)) to the average over N repetitions of an r-cycle, which tends to 0 as N → ∞. So |average of e_f over the path| ≤ Θ_d + O(1/d) + O(q^{−d}), with absolute constants, and liminf Θ_d ≥ Θ.
For the lower bound on Θ_d, take the constant lists (k, 0) with k = d + 3 and k = 3d. The state is the class of (1^{k−1}2)^∞ (canonical since k ≥ 3); its long edge returns to it, and its other edge has cost 2 and the same next d-letter entry in both cases, since the two words share 1^{d+2}. So both ratios 𝒜f/f equal c + q^{−k} with the same c, and both costs are retained. If both logarithms have absolute value at most δ, then q^{−d−3} − q^{−3d} ≤ e^{δ} − e^{−δ} = 2 sinh δ. ∎

*Proof of Theorem 12(c) (the referee's corollary).* *Soundness.* If 𝒜_t f ≤ f, use p(w | x) = t^{−k(w)}f(y(w))/𝒜_t f(x). The mass (10.12), with t in place of q, of a path to a 2 at depth n is at least t^{−n}/B, so there are at most Bt^n such 2s and λ₊ ≤ t. If 𝒜_t f ≥ f, every site of positive mass at depth n has mass at most Bt^{−n} (finish its edge; t > 1), so ℓ₋(n) ≥ t^n/B and λ₋ ≥ t. *Sharpness.* For t > 1 put F_N(x) = Σ_{n=0}^{N} t^{−n}L_n(x), a strictly positive table of memory N. Decomposing at the first return to a 2 by (10.10),

  F_N ≤ 1 + 2/(t − 1) + 𝒜_t F_N.

If t > λ₊, F_N converges uniformly to F with 𝒜_t F ≤ F, so 𝒜_t F_N ≤ (1 + o(1))F_N uniformly. For t′ > t, 𝒜_{t′} ≤ (t/t′)𝒜_t since every cost is at least 1, so 𝒜_{t′}F_N ≤ F_N for large N. Hence the infimum is at most every t′ > λ₊. If 1 < t < λ₋, min F_N → ∞, so 𝒜_t F_N ≥ (1 − o(1))F_N, and for 1 < t′ < t, 𝒜_{t′} ≥ (t/t′)𝒜_t gives 𝒜_{t′}F_N ≥ F_N for large N. ∎

*Proof of Theorem 13.* For any positive f (a table or not) with range ratio B and ‖e_f‖_∞ ≤ δ, (10.12) with D_f = δ and C_f = 0 gives, for n ≥ 1,

  ℓ₋(n) ≥ B^{−1}qⁿe^{−nδ},  ℓ₊(n) ≤ 3Bqⁿe^{nδ} + 2.

This proves (ii) ⟹ (i) (δ = 0) and (iii) ⟹ (i) (δ → 0 at fixed n); no measurability is needed, since the counts concern single expansion trees. Under (10.6), on each interval [1/(2δ_j), 1/δ_j] the terms ℓ₋(n)/ℓ₊(n) are at least of order 1/B_j², so the sum over the interval is bounded below by a positive constant; disjoint intervals give (Σ).
(i) ⟹ (iii). The fair average of L_n over the colours is 2qⁿ⁻¹ (n ≥ 1), because complementary last colours give lengths summing to 3 times the previous one. So under (i) the normalised lengths l_n(x) = L_n(x)/qⁿ lie between two positive constants. By (10.10),
  l_n(x) = Σ_{w∈x} [ q^{−k(w)}l_{n−k(w)}(y(w)) if k(w) ≤ n; q^{−n} otherwise ]  (n ≥ 1, l₀ = 1).
The averages f_N = N^{−1}Σ_{n<N} l_n are tables with ‖𝒜f_N − f_N‖_∞ = O(1/N): the omitted term n = 0 costs 1 before division by N, the terms with k > n are bounded by two geometric sums, and for each finite k the shift loses at most k terms of size q^{−k}max l, which is bounded uniformly in k.
(iii) ⟹ (ii). Normalise the tables to minimum 1; a subnet converges pointwise in the compact product ∏_x [1, B], and since 𝒜f(x) involves at most two values of f, the limit satisfies 𝒜f = f.
*The oscillation bound.* Compare the states of 1^∞ and of (1^{l+2}2)^∞; their canonical members share l + 2 letters. The first has no finite long edge; the second has one of cost l + 3, contributing at least q^{−l−3}. Their edges of cost 2 lead to states whose members share l letters (ρ preserves common prefixes and σ² removes two letters). Subtracting the two equations 𝒜f = f gives osc_{l+2} ≥ q^{−l−3} − q^{−2}osc_l. ∎

### 10.8 Proofs of Theorems 14 and 15

*Proof of (10.7), upper bound.* For t > λ₊ the series F = Σ_{n≥0} t^{−n}L_n(x) converges uniformly, F is positive and bounded, and by (10.10) F ≥ 𝒜_t F. For an admissible β and a state x, the log-sum inequality applied to the conditional law of w given [w] = x and the weights t^{−k(w)}F(y(w))/F(x), whose sum is at most 1, gives
  H(w₁ | [w] = x) ≤ E[k(w) log t + log F(x) − log F(y(w)) | [w] = x].
Integrating, and using that [w] and y(w) = [σ^{k(w)}w] have the same law, gives H_β(w₁ | [w]) ≤ log t·E_β k. Let t ↓ λ₊.

*Attainment.* Use **full states**: a site label followed by its orientation ray. The children of au are u, and also ϑ(u) if a = 2, where ϑ(iv) = i·g_i(v); label an edge by its child index. Take an expansion of maximal length ℓ₊(n), extend its colours arbitrarily, choose a uniform site of row n, and average the n successive edge laws along the path to it. A weak limit has equal starting and ending marginals (telescoping). Its conditional entropy of the edge given the full starting state is at least log λ₊: the n choices have joint entropy log ℓ₊(n), given the root the previous choices determine the current state, conditioning on that state can only increase each term, averaging the laws can only increase the average conditional entropy (concavity), and conditional entropy given an infinite state is the infimum over finite prefixes, hence upper semicontinuous. The limiting conditional edge probabilities and state transitions define a stationary Markov chain, extended to both time directions. Every such chain has conditional entropy at most log λ₊ (from any full state there are at most ℓ₊(n) paths of length n, also from a singleton root, which stalls or reaches a 2), so the maximising chain has entropy exactly log λ₊. Almost every path visits 2s infinitely often in both directions: the only possible exception is the constant singleton state 1·1^∞, which is closed with zero entropy and receives no mass from outside, so removing its mass would increase the entropy. Condition on a 2. The induced chain from 2 to the next 2 is stationary, with mean return time 1/p, where p is the mass of 2s (Kac's formula, which here needs only that almost every path visits 2s; ergodicity is not used). Map each chosen branch to the edge w of §10.1, reflecting the second branch; its target is the state of the next 2. This gives an admissible β. Given the full state of the 2, the chosen w₁ is a bijective recoding of the chosen child, and conditioning only on the class [w] cannot decrease the entropy; unary steps contribute zero. So H_β(w₁ | [w]) ≥ (log λ₊)/p = log λ₊·E_β k. ∎

*Proof of (10.8).* Replacing w by ρw preserves [w] and changes w₁, so the mixture (β + ρ_*β)/2 has the same law of [w] as β and is uniform on the two members of each class. Hence JS(β, ρ_*β) = log 2 − H_β(w₁ | [w]). Since λ₊ ≥ 3/2 always, λ₊ = 3/2 if and only if H_β(w₁ | [w]) ≤ log(3/2)·E_β k for every admissible β, which rearranges to (10.8). ∎

*Proof of Theorem 15.* We use the ergodic decomposition of spatially invariant laws and that Δ̂ maps spatially ergodic laws to spatially ergodic laws (inducing on run starts and passing to a factor preserve ergodicity) [standard].
*Two identities.* Let μ be Palm-fixed with mean λ and ergodic decomposition α. Since Λμ = μ/λ and Λ is linear, uniqueness of the decomposition gives

  Δ̂_*α(dη) = (b(η)/λ)·α(dη),  and by induction  ∫ λⁿ/∏_{j=1}^n b(Δ̂^jξ) dα(ξ) = 1.

*Sufficiency.* If (a) holds for some t ≠ 3/2, then μ = Σ_j w_j(t)ξ_j/Σ_j w_j(t) satisfies tΛμ = μ (shift the absolutely convergent series; the chain need not consist of ergodic laws for this step), so μ is Palm-fixed with mean t ≠ 3/2, and λ₋ < λ₊ by Theorem 11(b). If (b) holds, (10.2) gives ℓ₋(n_i)/3 ≤ ∏_{j≤n_i} b(Δ̂^jξ), so λ₋ ≤ t < 3/2.
*The high end.* Suppose λ₊ > 3/2 and let μ be Palm-fixed with mean λ₊ (Theorem 11(a)). By the identity above with λ = λ₊, Markov's inequality and the Borel–Cantelli lemma, α-almost every ξ has liminf_n (∏_{j=1}^n b(Δ̂^jξ))^{1/n} ≥ λ₊, and (10.2) gives the matching upper limit. Fix such a ξ and put ξ_j = Δ̂^jξ for j ≥ 0. Every spatially ergodic η has a spatially ergodic lift ζ with Δ̂ζ = η and b(ζ) ≤ 3/2: choose the starting colour fairly over η, take an ergodic component of the resulting two-colour expansion (each projects to η), and of ζ and C·ζ, which both lift η and have means summing to 3, take the one with the smaller mean. This gives ξ₋₁, ξ₋₂, … with means at most 3/2. For 3/2 < t < λ₊ the forward tail of w_j(t) decays exponentially, and w_{−n}(t) = t^{−n}∏_{j=−n+1}^{0} b(ξ_j) ≤ b(ξ₀)(3/2)^{n−1}/tⁿ; so (a) holds for all such t at once. For full support keep ξ_j (j ≥ 0) and use instead, at every negative index, the fair lift (both colours averaged, then weighted by the height), of mean exactly 3/2. Over an ergodic base the two-colour extension has at most two ergodic components (the fibre count of an invariant set is constant almost surely), so the k-th fair lift has at most 2^k components. At each level of the fair lift the colour is conditionally fair, so every k-fold expansion of a 2 has positive probability in the k-th lift, and every smooth word is a factor of such an expansion (Corollary 0.4(b)). So the series Σ_j w_j(t)ξ_j/Σ_j w_j(t) is a Palm-fixed law of mean t with full support and countably many ergodic components, and the laws for different t have the same null sets.
*The low end.* Suppose λ₋ < 3/2 and that (a) fails; we produce (b) with t = λ₋ = λ. Let μ be Palm-fixed with mean λ and decomposition α. Define a law P on two-sided sequences (ξ_j)_{j∈ℤ}: ξ₀ has law α, ξ_j = Δ̂^jξ₀ for j > 0, and the earlier coordinates are sampled successively from the conditional law of ζ given Δ̂ζ = η under ζ ~ α (equivalent to α by the identity above). Let 𝒯 advance the index by one. Then

  d(𝒯_*P)/dP = b(ξ₀)/λ,  P(𝒯^jE) = ∫_E w_j(λ) dP  for all j ∈ ℤ. (10.13)

(The shifted coordinate zero has law Δ̂_*α, its conditional past uses the same kernel, and its future is deterministic; multiply the cocycles.) There is no wandering set W of positive measure: its disjoint translates would give ∫_W Σ_j w_j(λ) dP ≤ 1, hence (a). If a positive mass is 𝒯-periodic, some period p has positive mass, w_p(λ) = 1 almost surely on its fixed set by (10.13), and the multiples of p give (b). On the aperiodic part we show: for every set E of positive measure and r > 1, almost every point of E returns to E at some j ≥ 1 with r^{−1} < w_j(λ) < r. Otherwise let B ⊆ E be a positive set of exceptions. Along one orbit, give the visit 𝒯^jx ∈ B the weight w_j(x); the weights of distinct visits are separated by factors at least r (the ratio of a later to an earlier weight is the forward cocycle at the earlier visit), and changing the reference point rescales all weights by one factor. On orbits with bounded weights the visits of largest weight form a wandering set, which is null. On the others, map each visit to the visit of next larger weight; this map is injective, measurable, and on the piece using 𝒯^j has Jacobian w_j ≥ r by (10.13), so it maps a part of B of finite positive measure into itself while multiplying its measure by at least r, which is impossible. Returns arbitrarily late follow by applying this to positive pieces disjoint from their first N translates (such pieces cover the aperiodic part). Taking countably many neighbourhoods of ξ₀ from a base of the weak topology and r ↓ 1, almost every sequence has times n_i → ∞ with Δ̂^{n_i}ξ₀ → ξ₀ and w_{n_i}(λ) → 1, which is (b) at t = λ₋. ∎

### 10.9 The length measure: proofs of Theorems 16 and 17 and Proposition 10.2

*Proof of Theorem 16(a).* Let V have law 𝔪̃. Then [ρV] = [V], ρV has law 𝔪̃, and ρV ≠ V, so ∫ g·𝒜_t f d𝔪 = 2E[g([V])·t^{−k(V)}f([σ^{k(V)}V])]. Under 𝔪̃, V = 1^{k−1}2U with P(k) = 2^{−k} and U fair and independent of k; given [U] = y, U is c₀(y) or c₁(y) with probability ½ each, by ρ-invariance; and [1^{k−1}2c_i(y)] = χ_{k,i}(y). Summing gives the duality, and ℒ_t1 = Σ_k 2(2t)^{−k} = 2/(2t − 1). *Injectivity.* For k ≥ 2 the words 1^{k−1}2c_i(y) and their reflections differ in the second letter. For k = 1, χ_{1,i}(y′) = χ_{1,i}(y) with y′ ≠ y would need 2c_i(y′) = ρ(2c_i(y)), that is c_i(y′) = C·g₂²(c_i(y)), whose second letter is 3 − c_i(y)₁; so the type i would change. *The Jacobian* 𝔪(χ_{k,i}E) = 2^{−k}𝔪(E) follows from the same decomposition. ∎

*Proof of Theorem 16(b).* By the closing paragraph of §10.7, any composition of l maps χ_{k,i} sends all states into one cylinder of length at least l + 1. By the backward-iteration principle [Le], [Hu, §4.4], the random system has exactly one stationary probability ν, the law of lim χ_{a₀}∘…∘χ_{a_n}(x*) for independent labels. Define μ̃[p] by the right side of (10.9). It is a probability on rays: the two continuations of p give complementary rows r + 1, so Σ_c L_{r+2}(pc) = 3L_{r+1}(p), and L₁ = 2. It is ρ-symmetric, since reflection preserves lengths. Stationarity under the system reads, in cylinder form,

  μ̃[p] = Σ_k 3^{−k}(μ̃(β_k^{−1}[p]) + μ̃(β_k^{−1}[ρp])),  β_k u = 1^{k−1}2u,

because a sample of [χ_{κ,ι}(y)] lifts to β_κ applied to a uniform member, followed by a fair choice between the result and its reflection. For w ∈ {p, ρp} only k = k(w) contributes when k(w) ≤ r, giving 3^{−k}μ̃[σ^k w]; when w = 1^r, all k > r contribute Σ_{k>r}3^{−k} = 1/(2·3^r). Multiplied by 2·3^r, the identity becomes (10.10) at n = r + 1, including the cases L₀ = 1 and "1 otherwise". The sets [p] ∪ [ρp] form a π-system generating the σ-algebra of states, so μ is stationary, and μ = ν by uniqueness. The same computation with 2^r in place of L_{r+1}(p) shows that 𝔪 is stationary for the probabilities 2^{−k−1}. ∎

`code/rays_and_towers.py` checks the ρ-symmetry and the cylinder form of stationarity as exact rational identities for all words of length at most 10 (Appendix D).

*Proof of Theorem 17(a).* For |p| = r put l(p) = ν̃[p]/𝔪̃[p] = L_{r+1}(p)/(2q^r), so that max_{|p|=r} l(p)/min_{|p|=r} l(p) = ℓ₊(r + 1)/ℓ₋(r + 1). Since l(p) = ½Σ_c l(pc), b_r = max_{|p|=r} l(p) is nondecreasing and a_r = min_{|p|=r} l(p) is nonincreasing, so sup_n ℓ₊(n)/ℓ₋(n) = lim b_r/lim a_r. If ν ≪ 𝔪, l(p) is the 𝔪̃-average over [p] of the density h̃ of ν̃, so a_r ≥ ess inf h and b_r ≤ ess sup h; and by Doob's martingale convergence theorem l(v[0, r)) → h̃(v) almost surely, so lim b_r ≥ ess sup h and lim a_r ≤ ess inf h. If ν is not ≪ 𝔪, the martingale tends to ∞ on a set of positive ν̃-measure, so b_r → ∞, while a_r ≤ 1. The formulas for log λ± are (10.9) with n = r + 1, and the last statement uses λ₋ ≤ 3/2 ≤ λ₊. ∎

*Proof of Theorem 17(c).* By monotone convergence the duality extends to nonnegative f ∈ L¹(𝔪). If 𝒜f = f almost everywhere, then ∫ ℒg·f d𝔪 = ∫ g·f d𝔪 for bounded g ≥ 0, so f·𝔪 is stationary for the system and is a multiple of ν. Conversely ∫ g·𝒜h d𝔪 = ∫ ℒg dν = ∫ g dν = ∫ g·h d𝔪 for all g, so 𝒜h = h almost everywhere. If f is a solution as in Theorem 13(ii), then f = c·h almost everywhere with c > 0, so ν ≪ 𝔪 with h bounded above and away from 0. ∎

*Proof of Theorem 17(b).* (χ_{k,i})_* maps measures carried by 𝔪-null sets to measures carried by 𝔪-null sets (𝔪(χ_{k,i}N) = 2^{−k}𝔪(N)), and maps measures ≪ 𝔪 to measures ≪ 𝔪 (𝔪(χ_{k,i}^{−1}E) ≤ 2^k𝔪(E), by injectivity and the Jacobian). So the Lebesgue decomposition ν = ν_a + ν_s splits the stationarity equation into one for ν_a and one for ν_s; comparing masses, each nonzero part, normalised, is stationary, and by uniqueness one part vanishes. *ν ≪ 𝔪 implies 𝔪 ≪ ν (the referee's proof).* Let Q₀ = {h = 0} and Q₊ = {h > 0}. By (c), 𝒜h = h off an 𝔪-null set N′. If y ∈ Q₊, then x = χ_{k,i}(y) has an edge of cost k to y, so 𝒜h(x) ≥ q^{−k}h(y) > 0, and x ∉ N′ forces x ∈ Q₊. So Q₊ ⊆ χ_{k,i}^{−1}(Q₊) up to the 𝔪-null set χ_{k,i}^{−1}(N′). Since 𝔪 is stationary for the probabilities 2^{−k−1}, 𝔪(Q₊) = Σ 2^{−k−1}𝔪(χ_{k,i}^{−1}Q₊) ≥ 𝔪(Q₊), so χ_{k,i}^{−1}Q₊ = Q₊ and χ_{k,i}^{−1}Q₀ = Q₀ modulo 𝔪 for all (k, i). Then 𝔪 restricted to Q₀ is stationary for these probabilities, so 𝔪(Q₀) ∈ {0, 1} by uniqueness; 𝔪(Q₀) = 1 would give ν = 0. So 𝔪(Q₀) = 0. ∎

*Proof of Theorem 17(d).* L_{n+1} = L_n + #₂(W_n) = (3L_n + ω_n)/2, so with l_n = L_n/(2q^{n−1})

  l_{n+1}/l_n = 1 + ω_n/(3L_n),  |ω_n|/(3L_n) ≤ 1/3.

Changing v_{n−1} complements row n, so given v₀, …, v_{n−2} the factor is 1 ± δ_n with δ_n = |ω_n|/(3L_n) and a fair sign. So log l_n is a martingale with bounded increments plus a drift comparable to −½Σδ_j². On {Σδ_j² < ∞} the martingale part converges (conditional variances δ_j²), so l_n has a positive limit; on {Σδ_j² = ∞}, log(1 + s) ≤ s − (7/18)s² for |s| ≤ 1/3 and the strong law for martingales give l_n → 0 [Du, Ch. 4]. The density of the absolutely continuous part of ν̃ is lim l_n almost surely [Du, Ch. 4]. With (b), ν ≪ 𝔪 if and only if this limit is positive with positive probability, and then with probability 1, since 𝔪 ≪ ν. For the sufficient condition: l_{n+1} − l_n = ω_n/(6q^{n−1}), so Σ_n E[ω_n²]\(4/9)ⁿ < ∞ makes l_n bounded in L², so lim l_n has mean 1 and is positive with positive probability. ∎

*Proof of Proposition 10.2.* The rows W_n(v) are smooth, of length L_n(v) ≥ c(71/50)ⁿ (Lemma 9.2), so |ω_n|/(3L_n) ≤ ε(c(71/50)ⁿ)/3. Since |log(1 + s)| ≤ (3/2)|s| for |s| ≤ 1/3, |log l_n(v)| ≤ C + ½Σ_{j<n} ε(c(71/50)^j) uniformly in v. Under (a) the right side is o(n), so λ₋ = λ₊ by Theorem 17(a); under (b) it is bounded, which is a bounded ratio. Since ε is nonincreasing, changing c shifts the index of the series, so (b) does not depend on c. ∎

The converse direction stated in the write-up (uniform balance follows from uniform smallness of |ω_n|/L_n over all rays) was found by the referee to have a gap and is not included. The converse is now proved in our note [one ray](../../measures/one-ray/NOTE.md), §1.2 and §3: uniform balance holds if and only if max_b |ω(W_n(2;b))|/L_n(2;b) → 0. Here the ray may change with n; balance on every fixed ray is a different statement.

### 10.10 Laws near symmetry and regular laws: Theorems 18–20

*[New in version 3; from a fourth write-up, refereed blind once.]* Theorem 14 reduces λ₊ = 3/2 to the inequality (10.8) for all admissible laws. The results of this subsection prove (10.8) for three classes of admissible laws. None of them proves (10.8) in general, and Remark 10.3 explains why the general case is of a different kind.

Throughout, β is admissible (Theorem 14), q = 3/2, and

  JS(β) = JS(β, ρ_*β) = log 2 − H_β(w₁ | [w]),  u = E_β(k − 1),  s = β{w₀ = 1},

so (10.8) reads JS(β) + u·log q ≥ log(4/3). β is **ρ-symmetric** if ρ_*β = β, that is, JS(β) = 0. H₂ is the binary entropy function (natural logarithms). Since w₀ = 1 forces k ≥ 2, u ≥ s.

**Theorem 18 (laws near symmetry).** For every admissible β:
- (a) E_β min(k − 1, 4) ≥ 73/102 − √(2·JS(β)·V(s)), where V(s) = ((1 − s)·182² + s·335²)/204²; (10.16)
- (b) JS(β) ≥ (1 − s)·[log 2 − H₂(min{s/(1 − s), ½})] (read as 0 for s = 1); (10.17)
- (c) for every t > 0,
  JS(β) + u·log q ≥ log 2 + s·log t − (1 − s)·log(1 + t) − s·log M(t),  M(t) = q^{−1}·max{1 + q^{−2}, t + q^{−1}, t(1 + q^{−1})}; (10.18)
  for s ≤ 7/23 the supremum over t of the right side is at least
  (1 − s)·(log 2 − H₂(s/(1 − s))) + s·log(27/13). (10.19)

Consequently (10.8) holds strictly for every ρ-symmetric admissible β, which has E_β(k − 1) ≥ 73/102 = 0.71569… > log(4/3)/log(3/2) = 0.70951… (already (5/7)·log(3/2) > log(4/3), since 3¹² > 2¹⁹). An admissible β violating (10.8) satisfies

  0 < s < log(4/3)/log(9/5) = 0.4894…,  (73/102 − log(4/3)/log q)²/(2V(s)) < JS(β) < log(4/3) − s·log q,

and the left bound on JS(β) exceeds 1.1·10⁻⁵.

**Theorem 19 (regular laws).** Let β be admissible. For a word v with β[v] > 0 (a **positive prefix**) put ψ(v) = 2β(w_{|v|} = 2 | w begins with v) − 1. Suppose there are ε₀ > 0 and n₀ such that after every positive prefix of length at least n₀ both letters have conditional probability at least ε₀, and let δ_d bound |ψ(v) − ψ(v′)| over positive prefixes v, v′ of lengths at least n₀ + d (not necessarily equal) with the same last d letters.
- (a) If Σ_d δ_d < ∞ and liminf_d 2^d·δ_d = 0, (10.20)
  then β satisfies (10.8). This holds in particular if, after a finite initial segment, the letters of β follow a homogeneous Markov kernel of some finite order with all transition probabilities positive (the initial distribution is arbitrary), and whenever δ_d = O(θ^d) with θ < 1/2.
- (b) Every probability on rays with E k < ∞ that is invariant under both σ and w ↦ σ^{k(w)}w is a mixture of i.i.d. laws. If β is as in (a) and also σ-invariant, then β is i.i.d.

**Theorem 20 (Markov laws of order at most two).** Every admissible β that is σ-invariant and Markov of order at most two is i.i.d. (the law of the constant ray 2^∞ included), and satisfies (10.8). No positivity is assumed.

Admissible laws, and the maximisers in (10.7), need not be σ-invariant, so Theorem 19(b) and Theorem 20 are side results; Theorem 19(a) does not assume σ-invariance.

*Remark 10.3 (size and sharpness).* (i) Theorem 18 excludes only a small neighbourhood of symmetry: the referee found numerically that (10.16)–(10.18) and u ≥ s together still allow JS(β) + u·log q ≈ 0.222 < log(4/3) ≈ 0.288 (near s ≈ 0.27), and that 73/102 is the optimum of the linear program "minimise E min(k − 1, 4) at symmetry" over the nine classes of Table 10.1, so the constant cannot be improved without longer prefixes. (ii) (10.8) is sharp: by Theorem 14 the maximum in (10.7) is attained and λ₊ ≥ 3/2, so some admissible β has H_β(w₁ | [w]) ≥ log q·E_β k, that is, JS(β) + u·log q ≤ log(4/3). So (10.8) says exactly that the infimum of its left side over admissible laws is log(4/3). The referee's numerics point to an equality case far from symmetry: the admissible law whose incoming edge label (k, i) (x = χ_{k,i}(y)) is independent of the target y with probability 3^{−k} for each (k, i), whose state law is the length measure ν of Theorem 16 (s = 1/3, u = 1/2, JS ≈ 0.085). We do not prove that this law attains equality. *(Version 4: this is the reference law β_r of §11; by Theorem 22(c), (10.8) for it is equivalent to full dimension of ν, and with Input (11.0), 0 ≤ log 2 − d(ν) ≤ 3.48·10⁻¹⁰ (Theorem 23). By Theorem 22(d) it is the unique maximiser among laws whose state law is ≪ ν.)* Any proof of λ₊ = 3/2 through (10.8) must therefore be exact at an extremal law, which numerically lies far from symmetry, where the bounds of Theorem 18 say nothing, and no finite relaxation of (10.8) can certify it.

*Proof of Theorem 18.* In this proof the **representative** of a state x is its member c₁(x) with second letter 2, and the prefix of a state means the prefix of its representative. A state is of **type 1** or **type 2** according to its first letter, which both members share; so s is the probability that [w] has type 1. A type-2 state has two edges of cost 1: the representative's edge goes to a type-2 state and its mate's edge to a type-1 state. At a type-1 state the representative 12… has k = 2, and its mate 11… has k ≥ 3 or k = ∞. A bar denotes letter exchange.

*Prefix formulas.* For every ray,

  ρ(1 a b d e …) = 1 ā b̄ d e′ …, with e′ = e if a = b and e′ = ē otherwise;
  ρ(2 2 i j a f …) = 2 1 ī j̄ a f′ …, with f′ = f̄ if i = j and f′ = f otherwise; (10.14)

and ρ does not change the fifth letter of a ray that starts with 2. Indeed, start at a single 2. The reflection changes the colour at level j exactly when the length after j expansions is even: crossing the current word changes the starting colour by the parity of its length, and reversal changes it once more. For a first letter 1 the lengths after the first three expansions are 2, 2, 3, and the fourth is ab + (3 − a)(3 − b), which is even exactly when a ≠ b. For a first letter 2 the lengths are 2, 4, 6, and the fourth is 9 whatever the second letter, since the six-letter row has three letters of each kind. For 22ij… the third row is i i ī ī i ī, the fourth has 3 + i copies of j and 6 − i of j̄, and the fifth length (3 + i)j + (6 − i)(3 − j) is even exactly when i = j.

*Classes.* Partition the type-1 states by the prefix of the representative; the entries follow the representative's edge, then its mate's, and give k − 1 (not k):

| class | k − 1 | target types |
|---|---|---|
| 1212 | 1, 2 | 1, 2 |
| 1211 | 1, 2 | 1, 1 |
| 12222 | 1, 3 | 2, 2 |
| 12221 | 1, 3 | 2, 1 |
| 1221 | 1, ≥ 4 | 2, any |

**Table 10.1.** In the last row the mate's edge may have k = ∞. The entries follow by deleting through the first 2 in (10.14); for example the mate of 12222… begins 11122. Write the representative of a type-2 state as 2 2 i j a f … and split the type-2 states into the classes 22ij1 (a = 1), 22ii2 (a = 2, i = j), 22122 and 22212. The type-2 edge leaves the ray 2 i j a f …, the type-1 edge leaves 1 ī j̄ a f′ … (replaced by its reflection if its second letter is 1). Consequently 22ij1 sends its type-1 edge to 1211 or 1221, 22ii2 to 12222 or 12221, and 22122 and 22212 to 1212; 22122 sends its type-2 edge to 22ii2 or 22ij1, and 22212 to 22122 or 22ij1 (normalise 2 i j 2 f … by (10.14) and the invariance of the fifth letter). Moreover

  if the type-1 edge of a state goes to 12222, its type-2 edge goes to 22ij1. (10.15)

Indeed the type-1 successor must begin 12222 or 11122, so i = j, a = 2 and f′ = 2; then f = 1, and the fifth letter of the type-2 successor, 1, is unchanged by normalisation. This pairs a cheap return with a forced later cost on the other branch.

*A potential.* Give the classes the integer values U below; the last column gives lower bounds for the values of

  Z = 204·min(k − 1, 4) + U(y(w)) − U([w])

on the two edges (at type-2 states the type-2 edge first; at type-1 states in the order of Table 10.1). An edge with k = ∞ may be given target value 0; it has probability 0.

| class | U | lower bounds for Z |
|---|---|---|
| 22ii2 | 3 | 33, 259 if the type-1 target is 12222; −3, 390 if it is 12221 |
| 22122 | 1 | 2, 290 |
| 22212 | 0 | 1, 291 |
| 22ij1 | 36 | −36, 328 |
| 12222 | 262 | −58, 350 |
| 1212 | 291 | 175, 117 |
| 1211 | 422 | 44, 248 |
| 1221 | 364 | −160, 452 |
| 12221 | 393 | −189, 481 |

**Table 10.2.** The bounds follow by substitution, using that U is at least 262 on type-1 classes and at least 0 on type-2 classes, and (10.15) for the first line. Lowering 390 to 295 in the second case of the first line, every pair has mean exactly 146, and its entries differ from 146 by at most 182 at type-2 states and at most 335 at type-1 states.

*Proof of (10.16).* Let p(x) be the conditional probability, given [w] = x, of the first listed edge. If the pair at x has mean 146 and entries 146 ± a(x), the conditional mean of Z is at least 146 − 2a(x)|p(x) − ½|. By Pinsker's inequality, JS(β) = E[log 2 − H₂(p)] ≥ 2E(p − ½)². Since [w] and y(w) have the same law and U is bounded, E[U(y(w)) − U([w])] = 0; neither orientation needs to be stationary on its own. So, by the Cauchy–Schwarz inequality,

  204·E min(k − 1, 4) ≥ 146 − 2√(E a²)·√(E(p − ½)²) ≥ 146 − √(2·JS(β)·((1 − s)·182² + s·335²)),

which is (10.16). For JS(β) = 0 it gives E(k − 1) ≥ 73/102.

*Proof of (10.17).* At a type-2 state the bit w₁ decides whether the next state has type 1, and the total probability of moving from a type-2 state to a type-1 state is at most s. Jensen's inequality over the type-2 states, and nonnegativity of log 2 − H₂ at type-1 states, give (10.17).

*Proof of (10.18) and (10.19).* For t > 0 give an edge the weight q^{−(k−1)}·t^{1[y(w) has type 1]}. By the two-point log-sum inequality, at each state x,

  H₂(p(x)) − log q·E[k − 1 | x] + log t·P(y(w) has type 1 | x) ≤ log(sum of the two edge weights at x).

At a type-2 state the sum is 1 + t. At a type-1 state Table 10.1 bounds it by M(t): the classes 12222, 1212 and 1211 give the three terms of the maximum; 12221 gives q^{−1}(1 + tq^{−2}), and 1221 at most q^{−1}(1 + max(1, t)·q^{−3}), both covered by the first term for t ≤ 1 and by the third for t ≥ 1. Integrating, and using that y(w) has type 1 with probability s, gives (10.18). For s ≤ 7/23 take t = s/(1 − 2s) ≤ 7/9 (the limit at s = 0); the first term of the maximum is then the largest, and substitution gives exactly (10.19).

*The consequences.* At t = 1, M(1) = 10/9 and (10.18) gives JS(β) + u·log q ≥ s·log(9/5). If β violates (10.8), then s > 0 by (10.17) (at s = 0 it gives JS(β) ≥ log 2), s < log(4/3)/log(9/5) < 1/2 because 2·log(4/3) < log(9/5), and JS(β) < log(4/3) − u·log q ≤ log(4/3) − s·log q. Also E min(k − 1, 4) ≤ u < log(4/3)/log q, so (10.16) gives √(2·JS(β)·V(s)) > 73/102 − log(4/3)/log q, which is the stated lower bound; with s < 0.4895 it exceeds 1.1·10⁻⁵. ∎

`code/near_symmetry.py` checks (10.14) on all prefixes of length 8, and Tables 10.1–10.2 and (10.15) on all rays of length 16 (Appendix D).

*Proof of Theorem 19.* *Sections.* A **prefix permutation** Ψ is a bijection of finite words that preserves lengths and prefixes; ρ is one. Its **section** at v is the prefix permutation Ψ|v with Ψ(vz) = Ψ(v)·(Ψ|v)(z), and e_v(Ψ) ∈ {0, 1} records whether Ψ changes the letter after v. Every section Ψ of ρ, ρ included, satisfies at every word v

  e_{v1}(Ψ) = e_{v2}(Ψ),  e_{v11}(Ψ) ⊕ e_{v21}(Ψ) = 1 ⊕ e_{v1}(Ψ). (10.21)

Indeed, as in the proof of (10.14), a change occurs exactly when the current length is even, and the parity of the next length is known before the last colour is chosen. The two choices for that colour give complementary rows of the same length l, whose next lengths sum to 3l, so their parities differ exactly when l is odd. (10.21) passes to limits of sections in the topology of agreement on every finite level.

*Transitivity.* Suppose Ψ satisfies (10.21) and e_v(Ψ) = 0 at some nonempty v. Then the group generated by the sections of Ψ (Ψ included) acts transitively on every level; so the graph on the words of length d + 1 whose edges are given by these sections and their inverses is connected, with diameter at most 2^{d+1} − 1. To prove this, call (e_∅, e_1) the **pair** of a map satisfying the first identity of (10.21). Pairs add modulo 2 under composition, because the two child changes agree, and the first identity persists under composition and inversion. Replace the constant 1 in the second identity by a parameter κ. It also adds under composition and passes unchanged to sections: a map sends v11 and v21 into opposite child subtrees of the image of v, their last letters do not matter by the first identity, and the chain rule for changes gives the addition rule. A zero at a nonempty word gives two sibling zeros, by the first identity; by (10.21) their sections have pairs (0, 0) and (0, 1) in some order. Some further section has pair (1, ·): if every change vanished, the second identity would read 0 = 1. So the subgroup of products of an even number of sections and their inverses has full pair image and κ = 0. In any group with these two properties choose h with pair (0, 1) and g with a root change. The two sections of h at the children of the root have pairs (1, 0) and (1, 1) in some order, by the second identity with κ = 0. Conjugation by g exchanges these, since (ghg⁻¹)|1 = (g|2)(h|2)(g|2)⁻¹ and pairs are unchanged under conjugation. So the sections at either child of the root stabiliser again form a group with full pair image and κ = 0, and induction on the depth proves transitivity.

The other possibility, that every change at a nonempty word equals 1, makes both child sections equal to C. It does not occur for an actual section of ρ. Every nonempty section of ρ is C∘g_W, where g_W is the composition of the maps g_c over the letters c of a nonempty word W, read from left to right: ρ|i = C∘g_i², and the crossing recursion g_c(iu) = (3 − i)·g_i^c(u) gives g_W|i = g_{E_i(W)}, where E_i(W) is the expansion of W whose first run has colour i. No such g_W is the identity. If g_W were, so would be both g_{E_i(W)}, and N = Σ_j W_j would be even, since each expansion has length N and a trivial crossing has even length. We show by induction on m that a nonempty W with trivial g_W has letter sum divisible by 2^m. Put x = E₁(W) and y = E₂(W); they are complementary, so the letter sums of E₁(x) and E₁(y) add to Σ_{j<N}(x_j + y_j)(1 + (j mod 2)) = 9N/2. Both terms are divisible by 2^m by induction, so 2^{m+1} divides N. This is impossible for N > 0.

*A transitive section forces a fair predictor.* For a word v of length d choose ψ_d(v) to be ψ at some positive prefix of length at least n₀ + d ending in v; one exists by positivity, and every such choice is within δ_d of ψ on that suffix class. Suppose every section Ψ′ of some Ψ satisfying (10.21) (Ψ included) satisfies, for |v| = d,

  |ψ_d(Ψ′v) − (−1)^{e_v(Ψ′)}·ψ_d(v)| ≤ c₀δ_d, (10.22)

with c₀ independent of d, Ψ′ and v. Give the words v2 and v1 the values ψ_d(v) and −ψ_d(v). An edge of the level graph changes this value by at most c₀δ_d. If Ψ has a zero at a nonempty word, joining v1 to v2 by a shortest path gives 2 max_v |ψ_d(v)| ≤ (2^{d+1} − 1)c₀δ_d. By (10.20) the right side is small for infinitely many d. Comparing a positive prefix v of length n₀ + d′ with arbitrarily long positive prefixes ending in its last d′ letters gives |ψ(v)| ≤ δ_{d′}. So the likelihood ratios of the cylinders of β against the fair measure 𝔪̃ are bounded by a constant times ∏_{d≥1}(1 + δ_d), and β has bounded density with respect to 𝔪̃.

*Bounded density gives (10.8).* Let β have bounded density with respect to 𝔪̃, and put L_n(x) = L_n(c₀(x)). Averaging over fair rays gives E L_n = 2qⁿ⁻¹ for n ≥ 1 (complementary last colours), so for t > q the function R = Σ_{n≥0} t^{−n}L_n is integrable under the state law of β, and R ≥ 1. By (10.10), R ≥ 𝒜_t R. The proof of the upper bound in (10.7) now applies with R in place of F: log R is integrable, so its two ends cancel because [w] and y(w) have the same law, and H_β(w₁ | [w]) ≤ log t·E_β k. Letting t ↓ q gives (10.8).

*From admissibility to transport.* Let β′ be the law of σ^{k(w)}w under β, and η = β − β′. Since (μ + ρ_*μ)/2 depends only on the state law of μ, admissibility says exactly

  ρ_*η = −η. (10.23)

After a positive β′-prefix of length at least n₀ + d, the predictor of β′ is also within δ_d of ψ_d at the suffix, since it is a mixture of predictors of β at the prefixes 1^{k−1}2v; and both letters have β′-probability at least ε₀ after n₀.

*Case η ≠ 0.* Write η[v] for the signed mass of a cylinder. The probability m′ = (β + β′ + ρ_*β + ρ_*β′)/4 is ρ-invariant. There are a > 0 and arbitrarily long prefixes v₀ with β[v₀] + β′[v₀] > 0, |η[v₀]| ≥ a·m′[v₀] and |η[ρv₀]| ≥ a·m′[ρv₀] (refine a cylinder of nonzero signed mass and average the signed ratios; the second bound follows from (10.23)). At both prefixes |η| ≥ (a/4)(β + β′). Along all continuations the ratio of the β- and β′-masses changes by a factor between e^{−r} and e^{r}, with r → 0 as the length of v₀ grows, since the differences of log transition probabilities after v are at most δ_{|v|−n₀}/ε₀, which is summable. A zero starting mass stays zero, and the positivity of the descendant cylinders comes from whichever of β, β′ is positive at v₀. As (z − 1)/(z + 1) is a Lipschitz function of log z, a long enough v₀ gives |η[v]| ≥ (a/8)(β[v] + β′[v]) > 0 throughout both descendant trees, and every finite continuation occurs. So the signed predictor (η[v2] − η[v1])/η[v] is within 8δ_d/a of ψ_d at the suffix whenever |v| ≥ n₀ + d. By (10.23) the signed predictors at v and ρv agree up to the next change. Applied at v = v₀sz with arbitrary s and |z| = d, this gives (10.22) for Ψ = ρ|v₀ and all its sections, with c₀ = 16/a. An actual section of ρ has a zero at a nonempty word (*Transitivity* above), so β has bounded density and satisfies (10.8).

*Case η = 0.* If β and ρ_*β are mutually singular, then JS(β) = log 2 and (10.8) holds. Otherwise put m″ = (β + ρ_*β)/2 and take a typical ray in the part where both densities with respect to m″ are positive. Along its prefixes v the conditional suffix laws of β and ρ_*β merge in total variation: the conditional distance to m″ is at most the conditional mean absolute deviation of the relevant density divided by its conditional mean, the denominator has a positive limit, and the numerator tends to 0 by martingale convergence applied to the bounded density and its square. The conditional suffix law of ρ_*β after v is the image under ρ|ρv of the conditional suffix law of β after ρv. Along a subsequence the sections converge on every finite level and both suffix laws of β converge weakly; by positivity both limits charge every cylinder, and the limiting section Ψ carries the first limit law to the second. At every descendant and after any d-letter extension the limiting predictors are within δ_d of ψ_d at the suffix, which gives (10.22) with c₀ = 2. If Ψ has a zero at a nonempty word, we conclude as before. Otherwise a child section of Ψ is C, and (10.22) gives |ψ_d(Cv) + ψ_d(v)| ≤ 2δ_d: positive histories of β and of C_*β of length at least n₀ + d with the same last d letters have next-letter probabilities within 2δ_d. Couple β and C_*β letter by letter after n₀ by maximal agreement. At every step the probability of agreement is at least 2ε₀, and after d consecutive agreements it is at least 1 − 2δ_d; so from any restart there is a fixed positive probability of agreeing forever, and almost surely there are only finitely many mismatches. Since η = 0, β is invariant under w ↦ σ^{k(w)}w, and the Birkhoff theorem for k gives an almost sure limit M ≥ 1 of the average gap between consecutive 2s, with E M = E k; so the frequency of 2 exists and is 1/M. Under the coupled complement this frequency has the reflected law and agrees almost surely with the first, so E(1/M) = 1/2 and E k = E M ≥ 2 by Jensen's inequality. Then u ≥ 1 > log(4/3)/log q, and (10.8) holds. The examples in (a) satisfy (10.20): for finite order r, δ_d = 0 for d ≥ r.

*Proof of (b).* Let μ be invariant under σ and under w ↦ σ^{k(w)}w, with E k < ∞. Its σ-ergodic components are invariant under the second map, since that map shifts by finitely many places and preserves the empirical word frequencies that label the components. On a component, p = μ[2] > 0, and for a bounded cylinder function f the average of f over the first n images of w under the second map samples the shifts immediately after the successive 2s; by the ergodic theorem, dividing by the number of 2s, it tends to p^{−1}∫ 1[w₀ = 2]·f(σw) dμ(w), and by invariance under the second map and bounded convergence this equals ∫ f dμ. So w₀ is independent of σw, and σ-invariance makes μ i.i.d. If β is as in (a) and σ-invariant, then η ≠ 0 is impossible: the proof of (a) gave β bounded density with respect to 𝔪̃, and σ-invariance then forces β = 𝔪̃ (integrate the fair word frequencies), for which η = 0. So η = 0 and β is a mixture of i.i.d. laws. In the two-sided stationary extension the infinite past determines the parameter p by the law of large numbers, and the predictor given the past is 2p − 1, the limit of the finite-past predictors by martingale convergence; so ε₀ ≤ p ≤ 1 − ε₀ almost surely. On the event that the past ends in 1^d the essential range of 2p − 1 has diameter at most δ_d, and conditioning on this event weights the mixing law by (1 − p)^d > 0, which does not change the essential range. Letting d → ∞, p is constant. ∎

*Proof of Theorem 20.* Keep β′ and η. Since ρ fixes the first letter, (10.23) gives η[1] = η[2] = 0. Let s = β[1] and t = β[12] = β[21]. If s = 0, β is the law of 2^∞. Otherwise t > 0, because k is finite, and β[22] > 0, because without 22 the letter after the deleted word 1^{k−1}2 would be 1 almost surely, forcing s = 1. Write a, b₁, c₁, d for the probabilities of a next letter 1 after 11, 21, 12, 22 respectively (a only if β[11] > 0). If β[11] > 0, then a < 1, since k is finite. Also d > 0: if d = 0, then 22 is followed only by 2s, so the mass of 22 is the mass of the atom at 2^∞; this atom is itself admissible, and after removing it the normalised stationary law has no 22, which is impossible. The deleted word consists of a single 2 or ends in 12, so

  β′[1] = t + s·c₁,  β′[11] = b₁·β′[1],  β′[21] = d·(β[22] + s(1 − c₁)),  t = t·c₁ + β[22]·d,

the last by stationarity of 21. With η[1] = 0 these give s = t + s·c₁, so β[11] = s − t = s·c₁, β′[11] = s·b₁ and η[11] = s(c₁ − b₁); and β′[21] = (1 − s)d, η[21] = t(c₁ − d). On a cylinder of length at least 2 with nonzero signed mass the signed conditional continuation is the Markov kernel: subtract the continuation formulas for β and β′, and note that a prefix seen under β′ occurs as a factor under β, hence as a prefix, by σ-invariance. If η[11] ≠ 0, then η[112] ≠ 0 since a < 1. The reflection pairs 112 with 121 and keeps the fourth letter, so by (10.23) the signed predictors at 112 and 121 agree, c₁ = b₁, a contradiction. So b₁ = c₁. If η[21] ≠ 0, the reflection pairs 21 with 22 and changes the third letter, so b₁ + d = 1; since d > 0 the cylinder 212 has nonzero signed mass, its mate is 221 and the fourth letter changes, so c₁ + b₁ = 1. Hence d = c₁, a contradiction. So b₁ = c₁ = d > 0, and β[11] = s·c₁ > 0. Stationarity at 11 gives β[11](1 − a) = t·b₁, hence a = c₁. All four transition probabilities agree, and σ-invariance makes β i.i.d. A nondegenerate i.i.d. law satisfies (10.8) by Theorem 19(a), and the ray 2^∞ differs from its reflection, so its law has JS = log 2. ∎

`code/near_symmetry.py` also checks the three pairings used here (Appendix D).

### 10.11 Where 1 and 2 enter, and the alphabet {1, 3}

Length 2 gives a double exactly one internal cut, length 1 gives none, and at a transition exactly one neighbour is a double: this is why (10.1) needs only two maps. The odd complementary sum 1 + 2 = 3 gives λ₋ ≤ 3/2 ≤ λ₊, the fair sign in Proposition 10.1(b) and Theorem 17(d), the exponent in Theorem 11(c) (3^p/2^{p−f} is not an integer), the single bit w₁ in (10.7), the paired costs {1, 1} or {2, k} at a double and the uniform short edge. The count 2^j in §10.7 uses two children per 2, and the passage from counts of 2s to lengths uses that 111 is not smooth. In §10.10 the binary choice at a double gives the orientation bit, the two outgoing edges and the two incoming labels of each cost, and the mixed-parity restrictions (10.14)–(10.15) force the positive cost at symmetry (equal probabilities alone would not). The odd sum 1 + 2 makes the two parities in (10.21) differ when the common length is odd; this gives the full pair image and the odd coefficient 9 in the proof of Theorem 19. Both steps fail for 1 + 3 = 4.

Over {1, 3} the second bit of the two-bit phase update equals the first (Appendix A); a 3 has two internal cuts and a middle child fixed by reflection; a centred palindrome can have a central 3; complementary lengths sum to 4, and the fair mean 2 makes 2^f·2^p an integer, so the arithmetic obstruction of Theorem 11(c) disappears. Henry's thesis supplies the same-parity comparison [He, Theorem 8.1.5, Lemma 8.2.7, and Proposition 8.2.8: over a same-parity alphabet no smooth sequence contains both u and its complement once D(u) is "almost long"]; see also Remark 9.1. Moreover, over {1, 3} the Palm-fixed laws do not all have the fair mean 2. Grouping aligned pairs of letters (A = 11, B = 13, C = 33), expanding with colour 1 at the first letter of each pair gives the substitution A → B, B → BC, C → ABC, with characteristic polynomial z³ − 2z² − 1 and Perron root s = 2.2055694…; it is primitive (its cube is positive). The law μ obtained from its invariant law by averaging the two positions within a pair satisfies Δ̂μ = μ and b(μ) = s ≠ 2. This is the substitution of the Kolakoski sequence over {1, 3} studied by Baake and Sing [BS, eqs. (2), (5)] (they write the letters in the order 3, 1, with A = 33, B = 31, C = 11). Over {1, 2} the pairing fails already on 12, whose two runs have odd total length. *(Credit for the same-parity comparison: R. Henry's thesis [He]; for the {1, 3} substitution: Baake–Sing [BS].)*

---

## 11. Entropy, dimension, finite orbits and the residue of N

*[New in version 4.]* This section adds results from six further write-ups, each refereed blind once, and from the part of the fourth write-up of §10.10 that version 3 omitted (its information-dimension identity). First, the margin in the entropy inequality (10.8) is expressed through an information dimension (Theorem 21); the reference law of Remark 10.3(ii), whose incoming labels are independent with probabilities 3^{−k}, is identified, its margin is −(3/2)(log 2 − d(ν)), where d(ν) is the dimension of the length measure ν of Theorem 16, and it is the unique maximiser among laws absolutely continuous with respect to its state law (Theorem 22). With a published computer-assisted passage bound as input, 0 ≤ log 2 − d(ν) ≤ 3.48·10⁻¹⁰ (Theorem 23); a family of tilts and an explicit law of full dimension show what a violation of (10.8) would have to look like (Theorem 24), and an exact renewal identity rewrites full dimension of ν as a decorrelation statement (Theorem 25). Second, a finite (σ, Υ)-orbit (equivalently a cycle (9.4)) forces the parities of the lengths of expansions of a 2 along a periodic colour path to be eventually periodic, and every finite orbit has at least 4096 rays (Theorem 26, the second part by exact computation; 1267 in version 6.4, 25 before). Third, N is equivalent to full support of every Palm-fixed law (Theorem 27); under equal rates, N fails exactly when a residual object W_N exists, a proper non-minimal subshift fixed by T with a singular step (Theorem 28), and W_N has a list of proved necessary properties (Theorem 29). None of these results proves (10.8), λ₋ = λ₊, N, alternative I or Dekking's conjecture.

### 11.0 Notation and one input

- **Edges and labels.** Let β be admissible (Theorem 14). A ray w with k(w) < ∞ is an **edge** from the state x = [w] to the state y = [σ^{k(w)}w]; its **orientation** is I = w₁ and its **incoming label** is a = (k(w), i), where x = χ_{k,i}(y) (§10.1, i ∈ {0, 1}). The **reference label law** is r(k, i) = 3^{−k} (k ≥ 1, i ∈ {0, 1}), a probability. Write H(I|x) = H_β(w₁ | [w]) as in (10.7), and put
  Q(β) = log q·E_β k − H_β(I|x) = JS(β) + u·log q − log(4/3),  g(β) = −Q(β)/E_β k,
  D_in(β) = E_β KL(Law(a | y) ‖ r) = log 3·E_β k − H_β(a | y). (11.1)
  So (10.8) says Q(β) ≥ 0, and a **violator** is an admissible β with Q(β) < 0. H(a|y) is finite because E k < ∞ (compare with r).
- **Stationary edge processes.** A stationary sequence of edges in which the target of each edge is the source of the next has an admissible one-edge law; conversely every admissible β is the one-edge law of the stationary Markov chain that starts from the state law and draws each edge from β given its source. *Ergodic* refers to this sequence of edges. For a state x and m ≥ 2, x_m denotes the first m letters of c₀(x), and π is the state law (the common law of x and y).
- **The reference law β_r.** Take two-sided independent labels a_j with law r and let the state x_j be the limit of χ_{a_j}∘χ_{a_{j+1}}∘⋯∘χ_{a_n}(x*) as n → ∞ (it exists and does not depend on x*, by the closing paragraph of §10.7). The edges x_j → x_{j+1} form an ergodic stationary edge process (a factor of independent labels), and β_r is its one-edge law. This is the law described in Remark 10.3(ii).
- **Towers.** In §11.3 a **free tower from a 2** has rows W₀ = 2 and W_{j+1} = E_{γ_j}(W_j) with arbitrary colours γ_j; L_j = |W_j|, ω_j = ω(W_j) = 2L_{j+1} − 3L_j (§10.0) and Ω_j = Σ_{i≤j} ω_i. Every row is smooth (factor closure [DB, Lemma 1]).
- **Input (11.0) (passage certificate).** *For every free tower from a 2, every assignment of row colours and every j ≥ 28,*
  |Σ_{i=0}^{14} ω_{j−i}| ≤ A_*·Σ_{i=0}^{14} L_{j−i} + 3589,  A_* = 1/20000. (11.0)
  This is the computer-assisted Theorem A of [DB] (28 levels, 15 counted rows, both signs, all 2²⁸ starting states) with its passage lemma [DB, Lemma 2] (maximal cost below 3589), applied with the smooth top word W_{j−28} and the 28 row colours as starting state; the same inequality in interval form is [BK, (10)]. *Status of the input:* the 50 ppm computation rests on two independently written programs whose totals agree exactly; the line-by-line refereed rerun of [DB] was made at 80 ppm. Input (11.0) is used only in Theorem 23, in the upper bound of Theorem 24(b) and in Theorem 24(d); Remark 10.3 quotes Theorem 23.
- **Constants.** A_* = 1/20000, B_* = (2001/2000)A_*, U_* = artanh B_*,
  C_* = 5/18 + 8A_*/9 + 2B_*/9,  C_det = 53/151 + A_*,  E_* = C_*U_*²/2 = 3.4764…·10⁻¹⁰ < 3.48·10⁻¹⁰,
  and V(z) = min{C_det, C_* + (2/9)√(2z)} for z ≥ 0. (U_* ≤ B_*/(1 − B_*²) gives the bound on E_*; `code/dimension_checks.py` checks all constants in exact arithmetic.)

### 11.1 Statements: information dimension and the reference law

**Theorem 21 (information dimension).** (a) For an ergodic stationary edge process with one-edge law β, almost surely
  d(β) := lim_m −(1/m) log π{x′ : x′_m = x_m} = lim_m −(1/m) log β[w₀ … w_{m−1}] = (H(a|y) − H(I|x))/E k, (11.2)
and 0 ≤ d(β) ≤ log 2. Consequently
  g(β) = (log 2 − d(β)) − D_in(β)/E_β k, (11.3)
and an ergodic violator satisfies d(β) < log 2 − D_in(β)/E k ≤ log 2 − KL(Bern(s) ‖ Bern(1/3))/E k.
(b) In the ergodic decomposition of the stationary edge process of an admissible β, the conditional law of the edge given the current state is unchanged on almost every component, and H(I|x) and E k are the integrals of the component values. Hence a maximiser in (10.7) can be taken ergodic, and if (10.8) fails, some ergodic admissible law violates it.
(c) If liminf_m −(1/m) log π{x′ : x′_m = x_m} = log 2 almost surely (for instance, if the law of the rays w is absolutely continuous with respect to the fair measure 𝔪̃), then β satisfies (10.8), with equality if and only if D_in(β) = 0.

**Theorem 22 (the reference law and the dimension of ν).** (a) β_r is admissible and ergodic, with P(k = j) = 2·3^{−j}, E k = 3/2, s = 1/3, u = 1/2, H(a|y) = (3/2) log 3, D_in(β_r) = 0, and state law ν (Theorem 16). On oriented prefixes of length m ≥ 2,
  β_r[1^{k−1}2v] = 2·3^{−k}ν̃[v] (|v| ≥ 1),  β_r[1^{m−1}2] = 2·3^{−m},  β_r[1^m] = 3^{−m}, (11.4)
so that, with B_j(w) = L_{j−k(w)}(σ^{k(w)}w) for k(w) ≤ j and B_j(w) = 1 otherwise, the conditional probability of the member w of x given x_m is the **tower share** B_{m+1}(w)/L_{m+1}(x). (The two shares add to 1 by (10.10).)
(b) ν is exact dimensional: with d(ν) := d(β_r), −(1/m) log ν{x′ : x′_m = x_m} → d(ν) ν-almost surely, the entropy of ν on m-cylinders divided by m tends to d(ν), and
  d(ν) = log 3 − (2/3)·H_{β_r}(I|x). (11.5)
The numbers d_m = log 3 − (2/3)H_{β_r}(I | x_m), m ≥ 2, are nondecreasing and converge to d(ν); with G_j the entropy of ν̃ on words of length j,
  H_{β_r}(I | x_m) = Σ_{k=1}^{m−1} 2·3^{−k}[k log 3 − log 2 + G_{m−k}] + 2·3^{−m}(m log 3 − log 2) + 3^{−m}m log 3 − G_m + log 2. (11.6)
(c) Put δ_ν = log 2 − d(ν) ≥ 0. Then Q(β_r) = −(3/2)δ_ν. So β_r attains equality in (10.8) or violates it, and (10.8) for β_r alone is equivalent to d(ν) = log 2.
(d) (Uniqueness.) For every admissible β whose state law π satisfies π ≪ ν,
  H_β(I|x)/E_β k = log 3 − d(ν) − D_in(β)/E_β k. (11.7)
So H_β(I|x)/E_β k ≤ log 3 − d(ν) = H_{β_r}(I|x)/E_{β_r} k, with equality if and only if β = β_r. The same bound, with the same equality case, holds for every ergodic admissible β whose state law is not singular to ν.
(e) Put α_min = −lim_n (1/n) log max_{|p|=n} ν̃[p] (the limit exists, and log λ₊ = log 3 − α_min, by Theorem 17(a)). Then α_min ≤ d(ν), and:
- λ₊ = 3/2 if and only if α_min = log 2, and then d(ν) = log 2;
- β_r is a maximiser in (10.7) if and only if α_min = d(ν);
- if d(ν) = log 2, then (10.8) holds for every admissible β whose state law is ≪ ν, with equality only at β_r, and every ergodic violator of (10.8) has state law singular to ν (and an ergodic violator exists whenever a violator does, by Theorem 21(b)).

So (10.8), and hence λ₊ = 3/2, needs both d(ν) = log 2 and α_min = d(ν); the first concerns β_r alone, the second is a statement about the largest cylinders of ν.

**Theorem 23 (the sibling charge and the dimension of ν).** Assume Input (11.0). Let β be the one-edge law of an ergodic stationary edge process, with p(x) its orientation kernel and p_j(x) = (B_j(w)/L_j(x))_{w∈x} the tower shares at horizon j. Put
  𝔖 = limsup_n (1/(n·E k)) Σ_{j=1}^{n} E KL(p(x) ‖ p_j(x)),  ϑ = D_in(β)/E k.
Then 0 ≤ 𝔖 ≤ ϑ, and with ζ = ϑ − 𝔖,
  Q(β)/E k ≥ 𝔖 − min{log(1 + A_*/(2q)), U_*²V(ζ)/2 + U_*√(2ζV(ζ))}. (11.8)
Every ergodic maximiser in (10.7) has 𝔖 = 0. In particular, applied to β_r (ϑ = 𝔖 = 0),

  0 ≤ δ_ν = log 2 − d(ν) ≤ E_* < 3.48·10⁻¹⁰. (11.9)

**Theorem 24 (tilts and an explicit law).** (a) For t ≥ 1 the limit
  P(t) = lim_n (1/n) log[2^{−n} Σ_v (L_n(v)/q^n)^t],
over the 2ⁿ **full n-types** v (a site letter followed by n − 1 colours; L_n(v) the length of the n-fold expansion of the site), exists, is convex, P(1) = 0, and
  max{(t − 1)δ_ν, t·log(λ₊/q) − log 2} ≤ P(t) ≤ t·log(λ₊/q). (11.10)
(b) At every point t > 1 where P is differentiable there is an ergodic admissible law β_t with 𝔖 = 0,
  g(β_t) = P′(t),  ϑ_t := D_in(β_t)/E_{β_t}k = (t − 1)P′(t) − P(t),  δ_ν + ϑ_t/(t − 1) ≤ g(β_t), (11.11)
and, with Input (11.0), g(β_t) ≤ U_*²V(ϑ_t)/2 + U_*√(2ϑ_tV(ϑ_t)). If ϑ_t = 0 then β_t = β_r; if ϑ_t > 0 then β_t violates (10.8) strictly. As t ↓ 1, β_t → β_r on every cylinder and g(β_t) → δ_ν; as t → ∞, g(β_t) is nondecreasing and tends to log(λ₊/q).
(c) Consequently exactly one of the following holds: β_t = β_r at every differentiability point t > 1, and then P(t) = (t − 1)δ_ν, λ₊ = q·e^{δ_ν} and β_r is a maximiser in (10.7); or some ergodic β_t ≠ β_r violates (10.8) strictly. In particular (10.8) holds if and only if δ_ν = 0 and β_t = β_r at every differentiability point t > 1.
(d) (An explicit law.) Put E₀ = (5/18 + 8A_*/9)U_*²/2 = 3.4762…·10⁻¹⁰ < E_*. With Input (11.0), for every ε with E₀ < ε < log q there is an ergodic admissible law whose state law and edge law have densities, with respect to 𝔪 and 𝔪̃, depending on finitely many letters, with d = log 2 and Q/E k = ϑ = ε. For ε = 4·10⁻¹⁰ this law misses a violation of (10.8) by 4·10⁻¹⁰ per unit cost; by Theorem 21(c), no law of full dimension can cross.

**Theorem 25 (a renewal identity).** For n ≥ 1 let ν_{n−1} be the law on words x of length n given by ν̃ on the first n − 1 letters and a fair n-th letter, so ν_{n−1}(x) = L_n(x)/(4·3^{n−1}). Let δ_n(x) = ω(W_n(x))/(3L_n(x)) = (2L_{n+1}(x) − 3L_n(x))/(3L_n(x)) be the signed relative discrepancy (§10.9), u_n = E_{ν_{n−1}}δ_n² and u₀ = 1/9. For the two members w ∈ {x, ρx} of the n-prefix x put y_w = σ^{k(w)}w and p_w = L_{n−k(w)}(y_w)/L_n(x) (p_w = 1/L_n(x) if k(w) > n), and write δ(y_w) = δ_{n−k(w)}(y_w), read as +1/3 when k(w) = n and −1/3 when k(w) > n. Then
  δ_n(x) = Σ_{w∈{x,ρx}} p_w δ(y_w)  (the root split), (11.12)
and with V_n = E_{ν_{n−1}}[p_x p_{ρx}(δ(y_x) − δ(y_{ρx}))²] ≥ 0, for every n ≥ 1,
  u_n = Σ_{k=1}^{n} 2·3^{−k}u_{n−k} + 3^{−n}/9 − V_n. (R)
Moreover:
- (i) S_n := Σ_{m≤n} 3^{m−n}u_m = 1/6 − 3^{−n}/18 − Σ_{j=1}^n V_j. Hence Σ_j V_j ≤ 1/6, the limit u_∞ = lim u_n exists, u_∞ = 1/9 − (2/3)Σ_{j≥1}V_j, and u_∞ ≤ (2/3)(S_n + 3^{−n}/18) for every n. (11.13)
- (ii) log 2 − c₉u_∞ ≤ d(ν) ≤ log 2 − u_∞/2, with c₉ = 9φ(1/3) = 0.50970… and φ(z) = ½[(1 + z)log(1 + z) + (1 − z)log(1 − z)]. Hence d(ν) = log 2 ⟺ u_∞ = 0 ⟺ Σ_{j≥1}V_j = 1/6.
- (iii) If there is η > 0 with V_n ≥ η(V_n + u_n) for all large n, then ν ~ 𝔪 and d(ν) = log 2.

*Remark 11.1.* (a) *Meaning of (R).* Under β_r the chain from x picks the member w with probability p_w and moves to y_w; this is the ancestry of a uniformly chosen site of row n of a ν-random expansion, along which δ is a martingale. So 9u_n = E[s₁s₂], where s₁, s₂ = ±1 are the colours of two independent uniform sites of row n, and full dimension of ν says exactly that these colours decorrelate on average. V_n measures how far the two sibling subtowers below the root disagree in bias. The ρ-symmetry of ν̃ is already built into (R): dropping V_n leaves u ≤ (renewal kernel of mass 1)·u + 3^{−n}/9, which gives no decay.
(b) *What a finite computation certifies.* d_m < d(ν) unless the orientation kernel of β_r is x_m-measurable, and the bound u_∞ ≤ (2/3)(S_n + 3^{−n}/18) is always strictly positive. So these two monotone certificates give d(ν) ≥ log 2 − ε for each computed ε and never d(ν) = log 2 at a finite stage; we do not prove that the kernel is not x_m-measurable for every m. *[Not a result: the floating-point values of d_m for m ≤ 28 and of S_n for n ≤ 27, rerun by the referee, give log 2 − d(ν) ≤ 7.8·10⁻⁹ and ≤ 1.2·10⁻⁸; they decrease by a factor of about 0.665 per level. Theorem 23 is a proof-level bound twenty times sharper.]*
(c) *Chain of sufficient conditions.* u_∞ = 0 (full dimension) ⟸ ν ≪ 𝔪 ⟸ sup_n ℓ₊(n)/ℓ₋(n) < ∞, and the misalignment bound of (iii) ⟹ ν ≪ 𝔪. Only a bounded ratio gives λ₊ = 3/2 (Theorem 13); full dimension settles (10.8) for β_r alone, and by Theorem 22(d) leaves only competitors whose state laws are singular to ν. *(Relation to the literature: for finite conformal iterated function systems Feng and Hu prove exact dimensionality of projections of ergodic measures and dim = h_π/χ with a projection entropy h_π [FH]; their theorem does not apply verbatim to the countable, symbolic, non-conformal system of Theorem 16. With χ = (3/2)log 2 and h = (3/2)log 3 − H_{β_r}(I|x), which is the projection entropy of the coding of Theorem 16 by the Bernoulli weights r, (11.5) reads d(ν)/log 2 = h/χ.)*

### 11.2 Statements: crossing parity and finite orbits

For a word V over {1, 2} (or {1, 3}) and a letter j, E_j(V) is the word with runs of lengths V₀, V₁, … in alternating colours, the first of colour j (§0.2). For a colour string x = x₀x₁ … x_{h−1}, E_x applies E_{x₀} first. Crossings g_c and their compositions g_W = g_{c_m}∘⋯∘g_{c_1} for W = c₁ … c_m act on rays as in §10.0.

**Lemma 11.1 (crossing parity).** Let W be a nonempty word and y a ray; put W₀ = W and W_{k+1} = E_{y_k}(W_k). Then
  g_W(y)_k = y_k if |W_k| is even,  g_W(y)_k = 3 − y_k if |W_k| is odd. (11.14)
Since |W_{k+1}| = ΣW_k does not depend on y_k, the flip at level k + 1 depends only on y₀ … y_{k−1}. With f_W(x) = ΣE_x(W) mod 2, the **parity rule**
  f_W(x1) + f_W(x2) ≡ f_W(x) (mod 2)
holds for every colour string x. Over {1, 3}, with crossings g_c(iu) = (4 − i)·g_i^c(u), every crossing is a power of the complement: g_W = C^{|W|}.

**Theorem 26 (finite orbits and parities).** Let O be a finite nonempty set of rays closed under σ and Υ.
- (a) Every member of O is eventually periodic, with preperiod n₀ and least period p satisfying n₀ + p ≤ |O|.
- (b) O contains a purely periodic ray that contains the letter 2.
- (c) For every purely periodic u ∈ O and every i with u_i = 2, put s = σ^i u and N_k(s) = |E_{s_k}∘⋯∘E_{s_1}(2)| (k ≥ 0). Then N_k(s) mod 2 is eventually periodic in k.
- (d) (Computer-assisted.) |O| ≥ 4096. More exactly, each of the 4096 words of 12 letters begins a member of O; this does not need that O is finite. *[Version 6.4: 1267; before: 25.]*

Consequently, by Theorem 9(iv), the following statement implies that X has no linearly recurrent point and no cycle (9.4):

  (A**) for every purely periodic ray s with s₀ = 2, the sequence N_k(s) mod 2 is not eventually periodic,

and it suffices to know (A**) for the rays s that lie in some finite (σ, Υ)-orbit. The implication runs one way only. (A**) is open even for s = 2^∞, where N_k(s) = 1, 2, 4, 6, 9, 14, 22, … are the lengths of the successive generations of the Kolakoski word.

*Remark 11.2.* (a) *The alphabet {1, 3}.* By Lemma 11.1, over {1, 3} every composition of shifts, crossings and inverse crossings sends σ^j u into {σ^{j′}u, C·σ^{j′}u}; so every eventually periodic ray has a finite orbit under any such system of maps. Taking for granted that the {1, 3} analogue of Υ (a triple has two internal cuts) is such a composition, which we do not derive here, this is the exact reason why finite orbits, and linearly recurrent smooth sequences, appear at once over {1, 3} (Remark 9.1). Over {1, 2} the flip along s changes from level k to level k + 1 by #₂(W_k) mod 2, and the parity rule is the only exact trace of the odd sum 1 + 2 = 3 that we found; we could not combine it with the self-similarity of the rows along a periodic path.
(b) *Integrality gives nothing here.* A linearly recurrent point gives a cycle with no free steps (Proposition 9.3), and Proposition 9.2 and Theorem 11 give an algebraic integer ∏b_i with (∏b_i)^{1/p} ∈ [1.49992, 1.50008]. Algebraic integers are dense in ℝ, so integrality alone excludes nothing for any p; even a rational integer fits, since [1.49992^p, 1.50008^p] contains an integer for every p with 14 ≤ p < 200 (and for none below 14; for p ≥ 16 the interval is longer than 1). The exclusion in Theorem 11(c) needs λ₋ = λ₊.
(c) *Size of the computation.* The longest prefix of an image needed by the search grows from 41 at bound 20 to 49 at bound 24, and the cost per word grows roughly like (3/2) to that power, so the method stops being practical a little beyond 24. (This concerns the first proof of (d) in §11.8, which gives 25.)
(d) *Colour strings without the letter.* *[Added in version 6.4.]* Theorem 26 concerns rays that include the letter after the cut (§10.0). Let u be the string of colours at a cut before a letter a, without the letter a itself, and put R(cy) = g_c(y) for c ∈ {1, 2}. In the next row σu is the string at the first cut of the run that expands a. If a = 2, R(u) is the string at the second cut of this run, since one letter u₀ is crossed. If a = 1, then R(u) = σg₁(u), and this is the string at the first cut of the next run. So the set of all strings at the cuts of a two-sided system of rows closed under the derivative is closed under σ and R. *Every finite nonempty set of rays closed under σ and R has at least 1267 elements* (exact computation, by the second proof of (d) in §11.8, where A_{k−1} now contains the words R(w), w ∈ A_k, instead of the words Υ(w), w ∈ A_{k+1}: the first k − 1 letters of R(r) are determined by the first k letters of r). *[Version 6.5.]* By a longer computation such a set has at least 4096 elements, and all 4096 words of 12 letters begin elements of it: from every string of 113 colours each word of 12 colours is reached by 101 suitable steps σ or R [parity-columns, Lemma 2(c), version 1.1]; there the digit b stands for the colour 1 + b. The two conditions are different: Υ(2u) = R(u), but Υ(1u) uses the inverse of a crossing. For 1267 the search was run for both. The third proof of (d) in §11.8 derives the bound 4096 for σ and Υ from the one for σ and R.

### 11.3 Statements: N in measure form and its residue W_N

A failure of N gives a proper T-fixed subshift (intersect the successive images, as in the proof of Theorem 9(iii)), and a proper T-periodic subshift violates N (Proposition 9.1). So N is equivalent to the absence of proper T-periodic subshifts, and the branch of alternative II without proper T-periodic subshifts lies inside N; since N implies Dekking's conjecture (Corollary 1.1), that branch is not on the route from N to Dekking's conjecture. *(These two facts were known before this version; we record the consequence.)*

**Theorem 27 (N in measure form).** The following are equivalent.
- (a) N.
- (b) Every Palm-fixed law on X has full support.
- (c) For every x ∈ X (equivalently, every uniformly recurrent x ∈ X), ∪_{n≥0} L(Δⁿx) = L(X).
- (d) For every smooth word u, the set Z_u = {x ∈ X : u ∉ L(Δⁿx) for all n ≥ 0} is empty.

Dekking's conjecture implies (c) at z_K, and (c) at any single point of X_K implies Dekking's conjecture.

For a subshift Y ⊆ X with ΔY = Y, the step Y → Y is **free** if CY = Y, and it has a **continuous selector** if there is a continuous β: Y → {0, 1} such that, for z ∈ Y and e ∈ {0, 1}, E_e z ∈ Y if and only if e = β(z) (as in Lemma 9.4). A step that is neither free nor has a continuous selector is **singular**. Y is **(S, Δ)-minimal** if it is minimal among nonempty closed sets Y′ with SY′ = Y′ and ΔY′ ⊆ Y′. Min(Y) is the set of spatially minimal subshifts of Y.

**Theorem 28 (the residue under equal rates).** Assume λ₋ = λ₊. Then N fails if and only if there is a subshift Y₀ ⊆ X with the following properties (**W_N**).
- (i) Y₀ ≠ X, ΔY₀ = Y₀, and Y₀ is (S, Δ)-minimal.
- (ii) Y₀ is not spatially minimal, CY₀ ≠ Y₀, and T(CY₀) = Y₀.
- (iii) T maps Min(Y₀) onto itself, at most two-to-one, and has no periodic point there. So every forward chain M, TM, T²M, … consists of distinct spatially minimal subshifts, Min(Y₀) is infinite, and every M ∈ Min(Y₀) has a full history (M_i)_{i∈ℤ}, TM_{i+1} = M_i, inside Y₀.
- (iv) For every M ∈ Min(Y₀), the closure of ∪_{n≥0} TⁿM is Y₀.
- (v) Palm-fixed laws carried by Y₀ exist, and each has support Y₀ and mean 3/2.
- (vi) Y₀ ⊆ Z_u for some smooth word u, and every such u has length at least 39 *[computer-assisted, through word-frequencies, Corollary 1; before version 6.3 the bound was 27, from the uncertified computation of Appendix B]*.
- (vii) The step Y₀ → Y₀ is singular (neither free nor with a continuous selector).

Properties (i), (iii) without "no periodic point", (iv), the part CY₀ ≠ Y₀, T(CY₀) = Y₀ of (ii), the support statement in (v) and (vi) hold for every (S, Δ)-minimal proper Y₀ with ΔY₀ = Y₀, without assuming equal rates; such a Y₀ exists whenever N fails. Equal rates are used for non-minimality, the absence of periodic points, the mean 3/2 and (vii). Under equal rates W_N is exactly the case left open by the Scope paragraph of Theorem 11(c): a proper T-periodic (here T-fixed) subshift that is not spatially minimal and has a step without a continuous selector. The proof of (vii) uses the following extension of Theorem 11(c).

**Lemma 11.3 (cycles with selectors).** *[Added in version 4 and refereed separately.]* Let Z ⊊ X be T-periodic, not necessarily spatially minimal, with cycle Y₀, …, Y_{p−1}, and suppose that every step is free or has a continuous selector β_i: Y_i → {0, 1} (E_e z ∈ Y_{i+1} if and only if e = β_i(z)). Then the number f of free steps is less than p, and there are spatially invariant probabilities μ_i on Y_i with means b_i such that both 2^f∏_{i<p}b_i is an algebraic integer and λ₋^p ≤ ∏b_i ≤ λ₊^p. Consequently, if λ₋ = λ₊, no such Z exists.

**Theorem 29 (necessary properties of W_N).** Assume λ₋ = λ₊ and let Y = Y₀ be as in Theorem 28, with complexity p_Y(n). Let 𝔅 = {x ∈ Y : E₀x ∈ Y and E₁x ∈ Y} be the **fork set**. For x ∈ Y let rad(x) be the least R such that every allowed lift in Y of a point with the window x[−R, R] gives the run at 0 the same colour (rad(x) = ∞ if there is no such R), and A_R = {x ∈ Y : rad(x) > R}. For a nonempty word W ∈ L(Y) let κ(W) be the length of the common prefix of the future first-child colour strings at the first site of W, over all occurrences of W in rows of Y and all towers of lifts inside Y (κ(W) = 0 if the first colour is already ambiguous). For a Palm-fixed law μ on Y and R ≥ 1, e_R(μ) is the least probability of error in guessing the colour of the run at 0 of a Palm sample from the window of radius R of its derivative.
- (a) *Forks and descent.* 𝔅 is a nonempty (by Theorem 28(vii)) proper closed subshift, A_R is clopen and 𝔅 = ∩_R A_R. Every κ(W) is finite, and if κ(W) > 0 then
  κ(W) ≥ 1 + κ(W′) for every nonempty factor W′ of the (unique) one-step image of W. (11.15)
  Along a pointed path x₀, x₁, … in Y (Δx_{i+1} = x_i), if rad(x_i) ≤ R for H consecutive indices i, then
  H(2d + 1) ≤ p_Y(2R + 2d + 1),  d = ⌊R/6⌋. (11.16)
- (b) *No centred point.* Y contains no Δ-fixed point, in particular z_K ∉ Y. There is a common bound on the lengths of palindromes and of words equal to the complement of their reversal in Y, and there is b_Y ≥ 3 (not effective) such that no b_Y consecutive first-child colours along a tower inside Y are equal. Hence the least and largest lengths ℓ^Y₋(j) ≤ ℓ^Y₊(j) of j-fold expansions of a single site inside towers in Y satisfy ℓ₋(j − b_Y) ≤ ℓ^Y₋(j) ≤ ℓ^Y₊(j) ≤ ℓ₊(j) (j ≥ b_Y), and both are q^{j+o(j)}.
- (c) *Transitivity.* If Y is spatially transitive, it contains no Δ-periodic point.
- (d) *Moments.* For every Palm-fixed law μ on Y and every a > 0, ∫ rad(x)^a dμ(x) = ∞; more precisely Σ_{j≥0}(q^j/ℓ^Y₋(j))·μ(A_{ℓ^Y₋(j)}) = ∞ and limsup_n n^a μ(A_n) = ∞. If u is a shortest smooth word omitted by Y, then v = D(u) is nonempty, occurs in Y and forces the colour at its first site, and the distance from 0 to the nearest occurrence of v has infinite moments of every positive order; the same holds for the nearest occurrence of any member of a finite list of such forcing words, and if almost every row meets the list, the return time to it has infinite (1 + a)-moment for every a > 0.
- (e) *Complexity.* p_Y(n + 1) − p_Y(n) ≥ (1 − o(1)) log n/log(3/2), and the ratio tends to ∞ if 𝔅 contains infinitely many spatially minimal subshifts. Also p_Y(n) ≤ n^{1+α_Y+o(1)} with α_Y = log γ_Y/log q < log 2/log q and γ_Y = (2^{b_Y} − 2)^{1/b_Y} (not effective).
- (f) *Error floor.* For every Palm-fixed μ and R ≥ 1, with n = 2R + 1, c_n the number of weakly connected components of the graph whose edges are the words of length n of Y and whose vertices are their prefixes and suffixes of length n − 1, and d′ = p_Y(n) − p_Y(n − 1) + c_n,
  e_R(μ) ≥ 1/(8d′·7^{d′−1}). (11.17)
- (g) *With a Δ-periodic point.* If Y contains a point z with Δ^m z = z for some m ≥ 1, the distinct orbit closures O(Δ^j z) form a T-cycle of some length p ≥ 2 that covers Y, has a free member and has a singular step (neither free nor with a continuous selector) [this clause: added in version 4, refereed separately; it uses Lemma 11.3], and some Palm-fixed law μ′ on Y has inf_R e_R(μ′) ≥ 1/(2Σ_{s<p}(10/9)^s).
- (h) *Without a Δ-periodic point.* If Y has no Δ-periodic point and some Palm-fixed μ on Y has e_R(μ) = O(R^{−β}) for some β > 0, then
  Σ_{j≥0} ℓ^Y₋(j)/q^j < ∞ and Σ_{j≥0} ℓ₋(j)/q^j < ∞, (11.18)
  liminf_n log(ℓ₊(n)/q^n)/log n ≥ β/α_Y,  liminf_n log(ℓ₊(n)/ℓ₋(n))/log n ≥ 1 + β/α_Y. (11.19)
  (11.18) also follows, without any rate, if the law ϖ of the type of the site at 0 (its letter and its infinite string of future first-child colours; §11.9) has an atom.
- (i) *A conditional link.* Since ℓ₊(j) ≥ q^j (proof of Theorem 11(b)), the condition (Σ) of §10.1 implies Σ_j ℓ₋(j)/q^j = ∞. So, **if (Σ) holds, then on every W_N without Δ-periodic points (in particular on every spatially transitive W_N), no Palm-fixed law has e_R = O(R^{−β}) for any β > 0, and the type law ϖ of every Palm-fixed law is atomless.** (Σ) is open.

*Remark 11.3.* (a) *Strength.* (d) is a polynomial-tail statement: it is implied by E log(1 + rad) = ∞ but does not imply it. For a Δ-invariant law on pointed paths, the same first-split argument without weights gives Σ_j μ(A_{ℓ^Y₋(j)}) = ∞, an infinite logarithmic moment; we do not discard the weights for Palm-fixed spatial laws. (d) says nothing if μ(𝔅) > 0 or μ(rad = ∞) > 0; it is informative when rad < ∞ almost surely. The bound (11.17) is exponentially small in the cycle rank; in the most favourable case (logarithmic first differences) it reads e_R ≥ R^{−log 7/log q − o(1)} = R^{−4.80…}. Nothing bounds μ(A_R) from above, and nothing excludes W_N.
(b) *Finite models.* Using the strongly connected graph on phase strings with the two crossings as edges and an Euler circuit [Sh, Definition 2.2, Theorem 2.3, Proposition 3.5], one can build, for h = 2r + 2, a finite union Y_h of periodic orbits in the full two-shift, smooth to growing depth, whose retained rows have mean exactly 3/2, which is not C-invariant, ends in a pair of complementary terminal lifts without a common colour selector, and carries a law μ_h with full support, ‖Dμ_h − μ_h‖_TV = 1/(r + 2) and Dμ_h = μ_h on all words of length at most r + 1 (here D is the Palm derivative Δ̂). These models keep the row means, the fork and the local Palm identities and lose exactly the persistent omission, which escapes to longer words; they are not T-invariant at their ends, and Y_h ⊄ X. (That the rows have least periods 2^{h+1−j}3^j was checked by the referee for h = 4, 6, 8; the written proof of this has a gap, and nothing depends on it.)

### 11.4 Proofs of Theorems 21 and 22

*Proof of Theorem 21.* (a) At each edge and each m ≥ k + 2 there is an exact cylinder identity

  −log π[x_m] + log π[y_{m−k}] = −log P(a | y_{m−k}) + log P(I | x_m), (11.20)

with the probabilities evaluated at the observed labels: the event "x_m and I" fixes the m-letter oriented prefix of w, and so does the event "a and y_{m−k}" by w = 1^{k−1}2c_i(y); the two state prefixes are weighted by the same π, and at least two letters left after the erasure make the orientation of the next state readable. Along the stationary process with costs k_j, put m_n = 2 + Σ_{j<n}k_j and apply (11.20) down the path, shortening the prefix by the successive costs. The sum telescopes, and the terminal term −log π[x_2] is bounded, since only finitely many two-letter prefixes have positive mass. For a label L of finite entropy and increasing observations V_l, the information functions −log P(L | V_l) converge almost surely to the information given the limit, and their supremum is integrable: for each value c, stopping when P(L = c | V_l) first drops below e^{−t} gives P(L = c, sup_l(−log P(L = c|V_l)) > t) ≤ min(P(L = c), e^{−t}), and summing over c and integrating over t ≥ 0 gives the bound H(L) + 1. So the tail suprema of the approximation errors tend to 0 in L¹. Apply this to a and to I: all but the last l₀ terms of the path sum have conditioning lengths at least l₀, Birkhoff's theorem bounds their average error by the expectation of the tail supremum, the last l₀ errors divided by n tend to 0 almost surely (integrable envelope and Borel–Cantelli), and l₀ → ∞. So the telescoped sum divided by n tends to H(a|y) − H(I|x), while m_n/n → E k; since m_{n+1}/m_n → 1 and prefix information is nondecreasing in the length, the limit holds along all lengths. The oriented prefix costs only the additional term −log P(I | x_m), which converges almost surely to a finite value. The bound log 2 follows from the number of prefixes of length m and Borel–Cantelli. (11.3) is (11.2) combined with (11.1); for the last inequality keep only the event {k ≥ 2} in (11.1), which has r-mass 1/3, and use convexity.
(b) Work with the two-sided stationary process. An invariant event belongs, modulo null sets, to the σ-field of the past up to the current state (approximate it by events depending on finitely many coordinates and shift them into the past). The current state is known there, and the conditional law of the next edge given this past is the original kernel. So conditioning further on the invariant σ-field leaves the kernel unchanged (test on a countable generating family of state and edge cylinders before disintegrating). Hence H(I|x) and E k are integrals of the component values. Every component has ratio H/E k at most log λ₊, so equality of the integrated ratio forces equality on almost every component, and Q < 0 for the mixture forces Q < 0 on a component of positive mass.
(c) Apply the telescoping of (a) to the stationary process itself, with conditional Birkhoff averages given the invariant σ-field. If the lower pointwise rate is log 2 almost surely (it is at most log 2 by counting), the limiting difference of the two information averages equals log 2 times the limiting average cost; integrating gives H(a|y) − H(I|x) = log 2·E k, which is (11.3) with d = log 2, that is Q = D_in ≥ 0. If the law of the rays is absolutely continuous with respect to 𝔪̃, the finite-prefix likelihood ratios converge almost surely to a finite positive density, so the pointwise rate is that of 𝔪̃, namely log 2. ∎

(Theorem 21 is the information-dimension identity of the fourth write-up of §10.10, refereed with it; part (c) was stated as a proposition on its referee's recommendation.)

*Proof of Theorem 22.* (a) P(k = j) = Σ_i r(j, i) = 2·3^{−j}, so E k = 3/2; w₀ = 1 exactly when k ≥ 2, so s = 1/3 and u = E(k − 1) = 1/2. The label a_j is independent of the target x_{j+1}, which is a function of the later labels; so Law(a|y) = r, H(a|y) = H(r) = (3/2) log 3 and D_in = 0. The state at time j is the image of x_{j+1} under one step of the random iterated function system of Theorem 16(a) with probabilities 3^{−k}; by stationarity its law is stationary for that system, so it is ν (Theorem 16(b)). For (11.4): an oriented prefix 1^{k−1}2v with |v| ≥ 1 requires label (k, i) for the appropriate i and c_i(y) beginning with v; since ν̃ = ½Σ_i (c_i)_*ν, its mass is 3^{−k}·2ν̃[v]; the prefix 1^{m−1}2 requires k = m and either i (mass 2·3^{−m}), and 1^m requires k > m (mass Σ_{k>m}2·3^{−k} = 3^{−m}). By (10.9), 2·3^{−k}ν̃[σ^k w_{<m}] = L_{m+1−k}(σ^k w)/3^m = B_{m+1}(w)/3^m, and the boundary cases give B_{m+1}(w)/3^m with B = 2 and B = 1. The two members of x carry B_{m+1}(w)/3^m and B_{m+1}(ρw)/3^m, whose sum is L_{m+1}(x)/3^m by (10.10); this gives the tower share.
(b) The pointwise statement is (11.2) for the ergodic law β_r, with H(a|y) = (3/2) log 3 and E k = 3/2; this gives (11.5). For the entropy dimension, Fatou's lemma gives liminf H_m/m ≥ d(ν); there are at most 2^m prefixes of length m, so E[Z_m; Z_m > (log 2 + η)m] ≤ 2^m(log 2 + η)m·e^{−(log 2+η)m} → 0 for Z_m = −log ν[x_m] and η > 0, and dominated convergence gives H_m/m → d(ν) [cf. FLR]. Conditioning on more reduces entropy, and martingale convergence gives H(I | x_m) ↓ H(I | x), so d_m increases to d(ν). For (11.6): H(I | x_m) = H_{β_r}(w_{<m}) − H_ν(x_m), with H_ν(x_m) = G_m − log 2 (ν(x_m) = 2ν̃[p] for either member p) and H_{β_r}(w_{<m}) computed from (11.4).
(c) By (11.3) with D_in = 0, g(β_r) = log 2 − d(ν) = δ_ν, and Q = −E k·g = −(3/2)δ_ν.
(d) By (b), −(1/m) log ν[x_m] → d(ν) ν-almost surely. If π ≪ ν, the ratio π[x_m]/ν[x_m] is a nonnegative ν-martingale converging π-almost surely to dπ/dν ∈ (0, ∞), so −(1/m) log π[x_m] → d(ν) π-almost surely: β's own state law has pointwise rate d(ν). The telescoping of the proof of Theorem 21(c), with d(ν) in place of log 2 (it uses only that the rate is an almost sure constant), gives H(a|y) − H(I|x) = d(ν)·E k, and (11.1) gives (11.7). Equality forces D_in = 0, that is Law(a|y) = r almost surely; then x is the image of y under one step of the random system of Theorem 16, π is stationary for it, π = ν by uniqueness, and the edge law is β_r. If β is ergodic and π is not singular to ν, put ϖ₀ = (π + ν)/2; on the set {dπ/dϖ₀ > 0, dν/dϖ₀ > 0}, which has positive π-mass, π[x_m]/ν[x_m] converges to a finite positive limit, so the almost sure constant d(β) of (11.2) equals d(ν), and (11.3) gives the same bound and equality case.
(e) max_{|p|=n} ν̃[p] ≥ e^{−H_n(ν̃)} and H_n/n → d(ν) give α_min ≤ d(ν). β_r is admissible, so log λ₊ ≥ H_{β_r}(I|x)/E k = log 3 − d(ν) by (10.7). If λ₊ = 3/2 then log 3 − α_min = log q, so α_min = log 2 and d(ν) ≥ α_min = log 2; the converse is Theorem 17(a). β_r is a maximiser if and only if log 3 − d(ν) = log λ₊ = log 3 − α_min. If d(ν) = log 2, (11.7) gives H/E k = log q − D_in/E k ≤ log q for π ≪ ν, with equality only at β_r, and the second part of (d) shows that an ergodic law whose state law is not singular to ν has ratio at most log q. ∎

### 11.5 Proof of Theorem 23

*Tower lemmas.* Let W_j be a free tower from a 2 (§11.0). Summing (11.0) over disjoint groups of 15 rows gives |Ω_j| ≤ A_*Σ_{i≤j}L_i + O(j + 1). Changing the last colour γ_{j−1} complements W_j: it negates ω_j and changes none of L₀, …, L_j or ω₀, …, ω_{j−1}. Hence

  |ω_j| + |Ω_{j−1}| ≤ A_*Σ_{i≤j}L_i + O(j + 1).

Changing the penultimate colour complements W_{j−1}; the alternating sums of the run lengths of a word and of its complement add to 0 or ±3, so the two possible values of |ω_j| differ by at most 3, while L_j changes by |ω_{j−1}|. Choosing the penultimate sign to align ω_{j−1} with Ω_{j−2}, and then the last sign, gives

  |ω_j| + (1 − A_*)|ω_{j−1}| + |Ω_{j−2}| ≤ A_*Σ_{i≤j}L_i + O(j + 1). (11.21)

One final flip in (11.0) gives |ω_j| ≤ 3A_*L_j + o(L_j); since there is no 111, L_{j−1}/L_j ≤ 3/4 + o(1), which improves this to 4A_*, and then L_{j−1}/L_j ≤ 2/(3 − 4A_*) + o(1), whose powers from 0 to 14 sum to 2.99354… < 3. Uniform exponential growth from a 2 absorbs all boundary terms. Put r₀ = 2/3, r_j = L_{j−1}/L_j and

  v_j = ω_j/(3B_*L_j),  x_j = |v_j|,  c_j = |Ω_j|/(3B_*L_j),  m_j = x_j + r_jc_{j−1}.

Then, uniformly in the colours and for all large j, |r_j − r₀| ≤ A_* and

  0 ≤ c_j ≤ m_j ≤ 1,  x_j + r₀m_{j−1} ≤ 1: (11.22)

c_j ≤ m_j is the triangle inequality; limsup Σ_{i≤j}L_i/(3L_j) ≤ (1 − A_*)/(1 − 3A_*) by the improved ratio bound, so m_j ≤ (A_*/B_*)(1 − A_*)/(1 − 3A_*) + o(1) = 0.99960… + o(1); and (11.21), with r₀ ≤ (1 + A_*)r_j, gives x_j + r₀m_{j−1} ≤ (A_*/B_*)(1 + A_*)/(1 − 3A_*) + o(1) = 0.99970… + o(1).

*Two potentials.* Condition on the colours before the last one, so that x = x_j, m = m_{j−1} and l = c_{j−1} are known, and the last colour decides the sign of v_j relative to Ω_{j−1}; after relabelling, the new values are m_j = x + r_jl and c_j = |±x + r_jl|. Put P₁(m, l) = (5/18)(m + l) + l²/6 and P₂(m, l) = (53m + 17l + 28l²)/151. If the two signs have probabilities (1 ± τ)/2, then

  E[x² + P₁(m, l) − P₁(m_j, c_j) | past] ≤ 5/18 + 8A_*/9 + (2/9)|τ|,  x² + P₂(m, l) − P₂(m_j, c_j) ≤ 53/151 + A_* (11.23)

for either sign in the second inequality. *Proof.* First take r_j = r₀ and write P = αm + β₁l + εl². At τ = 0 the left side of the first inequality is (1 − ε)x² − αx + αm + (β₁ − αr₀)l + ε(1 − r₀²)l² − β₁max(x, r₀l); for the second, replace max(x, r₀l) by |x − r₀l| and add 2εr₀xl. Both are convex on each side of the plane x = r₀l (for the second this uses ε = 28/151 ≤ 1 − r₀² = 5/9). On the domain 0 ≤ l ≤ m ≤ 1, x ≥ 0, x + r₀m ≤ 1 (which implies x + r₀l ≤ 1), cut by that plane, the vertices (m, l, x) are (0, 0, 0), (0, 0, 1), (1, 0, 0), (1, 0, 1/3), (1, 1, 0), (1, 1, 1/3), (1, 1/2, 1/3) and (3/4, 3/4, 1/2), and the maxima of the two expressions over them are exactly 5/18 and 53/151, attained at (0, 0, 1) among other vertices. The skew penalty of the first potential is at most |τ|[(5/18)min(x, r₀l) + (1/3)x·r₀l] ≤ (2/9)|τ|, since x + r₀l ≤ 1. Restoring r_j costs at most A_*(α + β₁ + 2ε) by (11.22) and the Lipschitz bound for the absolute value, which is 8A_*/9 for P₁ and (126/151)A_* ≤ A_* for P₂. ∎ `code/dimension_checks.py` recomputes the vertices and maxima exactly and checks (11.23) on a grid with skewed signs and perturbed ratios.

*Sibling charge.* Fix an ergodic stationary edge process with one-edge law β and put 𝔖_n = (1/(n E k))Σ_{j=1}^n E KL(p(x) ‖ p_j(x)). Expanding KL(p ‖ p_j) = −H(p) − Σ_w p(w) log p_j(w) with B_j(w) = L_{(j−k(w))₊}(y), using that x and y have the same law to telescope the common terms (all logarithms are at most j log 2), gives

  H(I|x) + E k·𝔖_n = (1/n)E Σ_{i=0}^{min(k,n)−1} log L_{n−i}(y) = (1/n)E[k·log L_n(y)] + o(1); (11.24)

the error is controlled by increments in [0, log 2] and domination by k log 2 after division by n, so E k < ∞ suffices. Since L_n ≤ ℓ₊(n), the right side is at most E k·log λ₊ + o(1); so every maximiser has 𝔖 = 0. With R₀ = q + A_*/2 and F_n = Σ_{i=0}^{14}L_{n−i}, (11.0) and the length identities give F_{n+1} ≤ R₀F_n + O(1), so ℓ₊(n) = O(R₀ⁿ) and Q/E k ≥ 𝔖 − log(R₀/q); this is the first term of the minimum in (11.8).

*The phase-by-phase charge.* Let β♯ be β multiplied by E[k | y = [w]]/E k, viewed as a function of the source; then E♯f(x) = E[k f(y)]/E k by stationarity, and (11.24) reads E♯ log(L_n(x)/qⁿ)/n = g + 𝔖_n + o(1). The prefix information rate of β♯ is d(β): its prefix likelihood ratios against β converge to a finite positive density, and the probability that the information of a prefix of length n exceeds n log 2 + t is at most e^{−t}, which gives uniform integrability. Reveal the letters of the source ray one by one; the next letter decides between the two lengths L_{j+1} = qL_j(1 ± y) with y = B_*x_j. Let τ be the conditional signed mean of this choice (plus meaning the longer expansion, with a fixed tie rule), F(y) = ½[(1 + y)log(1 + y) + (1 − y)log(1 − y)] and d_j = KL(Bern((1 + τ)/2) ‖ Bern((1 + y)/2)). The conditional expected log gain equals

  log 2 − h₂((1 + τ)/2) − d_j = F(y) + (τ − y)·artanh y, (11.25)

with h₂ the binary entropy. The chain rule, (11.3) and (11.24) give avg_{j≤n} E♯d_j = ϑ − 𝔖_n + o(1), so 0 ≤ 𝔖 ≤ ϑ; along a subsequence attaining 𝔖 this tends to ζ, and Pinsker's inequality d_j ≥ (τ − y)²/2 bounds avg E♯(τ − y)² by 2ζ + o(1). Since y ≤ B_*, |τ| ≤ B_* + |τ − y|, and (11.23), telescoped with the bounded potentials cancelling at the ends, gives limsup avg E♯x_j² ≤ min{C_det, C_* + (2/9)√(2ζ)} = V(ζ) along the subsequence. For 0 ≤ x ≤ 1, F(B_*x) ≤ artanh(B_*x)²/2 (differentiate F(tanh t), which gives t·sech²t ≤ t) and artanh(B_*x) ≤ U_*x (convexity). The right side of (11.25) and Cauchy–Schwarz give g + 𝔖 ≤ U_*²V(ζ)/2 + U_*√(2ζV(ζ)), which is (11.8). This charges the actual split and the cost of changing the phase predictor separately; charging the whole of ϑ to each would double count. For β_r, ϑ = 0 forces 𝔖 = ζ = 0 and V(0) = C_*, and Q(β_r)/E k = −δ_ν by Theorem 22(c); this is (11.9). ∎

(An independent route to (11.9), noted by the referee: the reference law in physical time gives Q(β_r) = −(3/2)E F(y₀) for a stationary relative discrepancy y₀ ≤ B_*, and F(y) ≤ U_*²x²/2 with (11.23) at |τ| = y gives the same bound. We do not include that construction.)

### 11.6 Proof of Theorem 24

*(a)* Given the root n-type, each depth-n site has a fair continuation under fair colours (its cut string is obtained by a prefix permutation), and its letter can be fixed by conditioning on one more colour, after which the remaining colours are still fair; so its conditional t-th moment at depth m is at most twice the unconditional moment of full types, and (Σa_i)^t ≤ N^{t−1}Σa_i^t for N terms gives Z_{n+m} ≤ 2Z_nZ_m for the sums Z_n in the definition. Fekete's lemma gives the limit, and P is convex with P(1) = 0 (P_n ≥ 0 by Jensen). For any ergodic admissible β, the entropy inequality against the uniform law on n-types, using a fixed initial 2 and the first n − 1 colours of β♯, has cost per letter tending to log 2 − d(β) = g + ϑ (by (11.3)), and along the subsequence of (11.24) this gives

  P(t) ≥ (t − 1)g(β) − ϑ(β) + t·𝔖(β), with ϑ(β) = D_in(β)/E_β k; (11.26)

for β_r this is P(t) ≥ (t − 1)δ_ν. Finally 2^{−n}Σ_v(L_n(v)/qⁿ)^t lies between 2^{−n}(ℓ₊(n)/qⁿ)^t and (ℓ₊(n)/qⁿ)^t, since a full type of a site with letter 1 has length at most ℓ₊(n); this gives the other two bounds in (11.10) (the referee's observation).

*(b)* At a fixed horizon n give each full n-type v probability proportional to L_n(v)^t and, given it, choose a uniform terminal leaf; extend the root by a fixed tail independent of the leaf. For this finite tilted word of physical labels (a site letter and child index at each step, three possibilities), the expected log length per step is log q + P_n′(t) and the entropy per step is log 3 − (t − 1)P_n′(t) + P_n(t); the derivatives converge to P′(t) at a differentiability point by the two secant bounds for convex functions. Average the one-step edge laws over the n steps and take a subsequential limit; it is stationary by telescoping. With f the entropy of the child choice given the full source and 𝔞 the entropy of the incoming physical label given the full target,

  f ≥ log q + P′(t),  𝔞 ≥ log 3 − (t − 1)P′(t) + P(t). (11.27)

(For the first use the chain rule for the uniform leaf given its root: the source at each step is known from the root and the previous choices. For the second, fix a target prefix of length l before the limit; except at the last l steps it is determined by the next l labels, so conditioning on it gives at least the entropy given all later labels, and the reverse chain rule loses at most l log 3 in total; average by concavity, pass to the limit at fixed l, then let l → ∞.) Make the chain Markov with this one-edge law and decompose it ergodically; both conditional entropies integrate over the components, because an invariant event is measurable modulo null sets from the past before the current edge and from the future after it. In a component in which a 2 occurs with probability p₂ > 0, induce at the 2s and encode the chosen child by reflection: the second child of a 2 with full state au has full state a·g_a(u) (for a = 2), its walk to the next 2 has the same cost as the reflected member ρw of the class and ends in the class [σ^kρw], because reflecting the subtree of the 2 exchanges its two children and classes identify mirror images. This gives an ergodic stationary edge process with E k = 1/p₂, H(I|x)/E k ≥ f and H(a|y)/E k ≥ 𝔞 (unary steps cost no entropy; given the full target the incoming block is determined by k and the first child index, that is by a; forgetting all but the class can only increase entropy). On each component (t − 1)(f − log q) + 𝔞 − log 3 ≤ P(t) by (11.26); a component without 2s would have f = 𝔞 = 0 and strict inequality, so the integrated bounds (11.27) force equality throughout, exclude that component, and give 𝔖 = 0 on every remaining component. The affine lower bounds (11.26) at nearby arguments then force g = P′(t), which is (11.11) with ϑ_t = (t − 1)P′(t) − P(t); (11.26) for β_r gives δ_ν + ϑ_t/(t − 1) ≤ g(β_t), and (11.8) gives the upper bound. The orientation probabilities are determined in L¹ by the Cesàro averages of the tower shares, since 𝔖 = 0 and Pinsker applies, so the construction never splices unrelated sibling tails; take for β_t one ergodic component. If ϑ_t = 0, the reverse kernel is r, and iterating the distributional identity for the source through the inverse branches fixes every finite prefix, so β_t = β_r; if ϑ_t > 0, g(β_t) > δ_ν ≥ 0, a strict violation. As t ↓ 1: g(β_t) ≤ log(2/q) gives ϑ_t ≤ (t − 1)log(2/q); by the reverse chain rule the KL cost of m successive inverse labels relative to independent r is at most m·E k·ϑ_t, and these labels force the first m letters of the source, so every fixed cylinder converges (E k ≤ log 2/log q); k is uniformly integrable as ϑ_t → 0 (for 0 < a₀ < log 3, a₀E[k; k > N] ≤ E k·ϑ_t + log E_r exp(a₀k1_{k>N})); and conditional orientation entropy is upper semicontinuous under finite conditioning, so limsup g(β_t) ≤ δ_ν. As t → ∞, P′ is nondecreasing and its limit is the asymptotic slope log(λ₊/q) of P, by (11.10).
*(c)* If β_t = β_r at every differentiability point, then P′ = g(β_r) = δ_ν almost everywhere, so P(t) = (t − 1)δ_ν; (11.10) gives log(λ₊/q) ≤ δ_ν, while β_r gives log λ₊ ≥ log 3 − d(ν) = log q + δ_ν, so λ₊ = qe^{δ_ν} and β_r is a maximiser. Otherwise some β_t ≠ β_r has ϑ_t > 0 and is a strict violator by (b). If (10.8) holds, λ₊ = q, so δ_ν ≤ g(β_t) ≤ log(λ₊/q) = 0 forces δ_ν = 0 and ϑ_t = 0, hence β_t = β_r; the converse is the first alternative with δ_ν = 0. ∎

*Proof of Theorem 24(d).* Start at a 2 with fair colours and, at depth n, choose uniformly among the terminal 2s, whose number N_n is at least (L_n − 2)/3 by the absence of 111; the selected 2 again has a fair future colour string (the path choice uses only the first n colours, and the cut map on the rest is a prefix permutation). Restart the same rule there and average the returning edges within one block, dividing expected edge counts by the expected number of returns; the two endpoint laws agree, so the law is stationary, all waits are at most n, and the state and edge laws have densities depending on finitely many letters. Replace the block process by the stationary Markov chain with the same one-edge law, which leaves H and E k unchanged; its kernel E[choice | state] is an average over the depth within a block, each term depending only on the first n letters. The chain rule given the full starting ray gives H/E k ≥ E_fair log N_n/n; on fair colours the conditional log loss per step after the first is −½log(1 − B_*²x_j²) = log cosh(artanh(B_*x_j)) ≤ U_*²x_j²/2, and (11.23) at τ = 0 gives liminf E_fair log N_n/n ≥ log q − E₀. For exact equality and ergodicity, use a prefix length m ≥ n + 2 on which both densities, hence the forward probabilities, are constant on positive prefix classes; at a transition choose the edge, erase k letters, normalise by ρ if needed and complete the new m-prefix by fair bits (the unused suffix of the source is fair even after the choice, and its image under any required section is fair; these fresh bits are exactly the source's fair tail letters, mapped by a prefix permutation when normalising, which is why the lift is consistent and is a factor of the finite chain). Take a closed irreducible class whose rate is at least the pooled rate (one exists by averaging with weights proportional to the class means of k), with n large enough that the rate exceeds log q − ε. Interpolate the kernel linearly, with weight θ ∈ [0, 1), towards a deterministic choice of one positive edge per state; support and irreducibility persist, the stationary probabilities vary continuously and the entropy tends uniformly to 0 as θ → 1, so at the first θ with H/E k = log q − ε the margin is Q/E k = ε. The finite chain is ergodic, its inverse labels are readable (m − k ≥ 2) and determine the full ray by the prefix contraction of §10.7, so the lifted law is ergodic; its dimension is log 2 by the finite densities, and (11.3) gives ϑ = ε. ∎

### 11.7 Proof of Theorem 25

*Lemma 11.2.* Let e_n = KL(ν̃_n ‖ 𝔪̃_n) − KL(ν̃_{n−1} ‖ 𝔪̃_{n−1}), where the subscript denotes the restriction to words of length n. Then e_n = E_{ν_{n−1}}φ(|δ_n|) and u_n/2 ≤ e_n ≤ c₉u_n; consequently d(ν) = log 2 − lim_n (1/n)KL(ν̃_n ‖ 𝔪̃_n) = log 2 − lim_n (1/n)Σ_{j≤n}e_j.
*Proof.* With l_n as in §10.9, KL(ν̃_n ‖ 𝔪̃_n) = E_𝔪̃[l_{n+1} log l_{n+1}] and l_{n+1} = l_n(1 + δ_n). The term E_𝔪̃[l_nδ_n log l_n] vanishes because the sign of δ_n is fair given the first n − 1 letters (§10.9), and what remains is E_𝔪̃[l_nφ(|δ_n|)] = E_{ν_{n−1}}φ(|δ_n|). Since |δ_n| ≤ 1/3 and φ(z)/z² increases from 1/2 to 9φ(1/3) on (0, 1/3], the bounds follow. The entropy of ν̃_n is n log 2 − KL(ν̃_n ‖ 𝔪̃_n), and Theorem 22(b) gives the limit. ∎

*Proof of Theorem 25.* By (10.10) at levels n and n + 1, both L and ω are additive over the two members of x, which gives (11.12) (a single 2 has δ = +1/3, and a member with k > n contributes a single 1 with δ = −1/3). Since δ_n(x) is an average with weights p_x + p_{ρx} = 1, the two-point variance identity gives δ_n(x)² = Σ_w p_wδ(y_w)² − p_xp_{ρx}(δ(y_x) − δ(y_{ρx}))². Average over ν_{n−1}. The weight of a pair (x, w) is ν_{n−1}(x)p_w = L_{n−k}(y_w)/(4·3^{n−1}), which does not depend on x, and (x, w) ↦ w is two-to-one onto words of length n (ρ is a bijection on n-prefixes). So the oriented prefix 1^{k−1}2y (k < n) receives mass L_{n−k}(y)/(2·3^{n−1}), which sums over y to 2·3^{−k}, and given k, y has law ν_{n−k−1}; this gives Σ_{k<n}2·3^{−k}u_{n−k}. The two boundary prefixes 1^{n−1}2 and 1^n each receive mass (3/2)·3^{−n} (not 2·3^{−n} and 3^{−n}, as one might expect from (11.4): the last letter of ν_{n−1} is fair), and both carry δ² = 1/9; their total 3^{1−n}·(1/9) equals 2·3^{−n}u₀ + 3^{−n}/9 with u₀ = 1/9, so (R) holds as written. (i) From (R), u_n = (2/3)S_{n−1} + 3^{−n}/9 − V_n, and S_n = u_n + S_{n−1}/3, so S_n = S_{n−1} + 3^{−n}/9 − V_n, which telescopes from S₀ = 1/9. Since S_n ≥ 0, ΣV_j converges, S_n → S_∞ = 1/6 − ΣV_j, and u_n = S_n − S_{n−1}/3 → (2/3)S_∞. (ii) Lemma 11.2 and Cesàro. (iii) By (R), u_n + V_n = Σ_k 2·3^{−k}u_{n−k} + 3^{−n}/9, so the hypothesis gives u_n ≤ (1 − η)(Σ_k 2·3^{−k}u_{n−k} + 3^{−n}/9); a renewal inequality with kernel of mass 1 − η < 1 has geometrically decaying solutions. So Σe_n < ∞ and KL(ν̃_n ‖ 𝔪̃_n) is bounded; then l_n is uniformly integrable (de la Vallée-Poussin), l_n converges in L¹(𝔪̃), ν ≪ 𝔪, and ν ~ 𝔪 by Theorem 17(b). ∎

`code/dimension_checks.py` checks (10.10), (11.4) and the state marginal of β_r, (11.6) against a direct computation, (11.12), (R), (11.13) and the two boundary masses exactly for n ≤ 11 (Appendix E).

### 11.8 Proofs of Lemma 11.1 and Theorem 26

*Proof of Lemma 11.1.* Crossing one letter c at a cut whose first child has colour y₀ flips y₀ and then crosses c letters, all of colour y₀, in the next row (g_c(iu) = (3 − i)g_i^c(u)). Crossing c₁, …, c_m in turn therefore flips the first letter m = |W| times, and in the next row crosses c₁ letters of colour y₀, then c₂ letters of colour 3 − y₀, and so on, that is the word E_{y₀}(W). Induction on the level gives (11.14). For the parity rule, E₁(V) and E₂(V) are complementary words of length ΣV, so their letter sums add to 3ΣV ≡ ΣV (mod 2); take V = E_x(W). Over {1, 3} the same proof works with 4 − i, and since every letter is odd, |W_{k+1}| = ΣW_k ≡ |W_k| (mod 2), so the flip at every level is |W| mod 2. ∎

*Proof of Theorem 26.* (a) The σ-orbit of a member lies in O and has exactly n₀ + p elements.
(c) Let s = σ^i u (so s₀ = 2) and y = σs. By Lemma 11.1 with W = 2, g₂(y)_k = y_k when N_k(s) is even and 3 − y_k when it is odd. Since y is periodic, g₂(y) is eventually periodic if and only if N_k(s) mod 2 is, so it suffices that some shift of g₂(y) lies in O. Read indices modulo the period of u. *If u_{i−1} = 2,* put r = σ^{i−1}u; then r₀ = r₁ = 2, σ²r = y and Υ(r) = g₂(y) ∈ O by (10.1). *If u_{i−1} = 1,* the period is at least 2, and the last index j before i − 1 with u_j = 2, counted cyclically (possibly j = i − p), satisfies j ≤ i − 2. Put r = σ^j u; then r₀ = 2, r₁ = 1, and Υ(r) = g₁(1^m 2y) with m = i − j − 2 ≥ 0. From g₁(1w) = 2g₁(w) and g₁(2w) = 1g₂(w) we get g₁(1^m 2y) = 2^m 1 g₂(y), so σ^{m+1}Υ(r) = g₂(y) ∈ O.
(b) Shifting any member far enough gives a purely periodic member. Suppose 1^∞ were the only purely periodic member. Then z = Υ(1^∞) = g₂^{−1}(1^∞) ∈ O, and z begins with 21 (g₂ flips the first letter, so z₀ = 2; writing z = 2v, g₂(2v) = 1·g₂(g₂(v)) = 1^∞ gives g₂(v) = z, which begins with 2, so v₀ = 1). By (a) z = x1^∞ with x containing a 2, and shifting to its last 2 gives 21^∞ ∈ O. Then Υ(21^∞) = g₁(1^∞) = 2^∞ ∈ O, a contradiction.
The consequence: a cycle (9.4) gives a finite orbit (Theorem 9(iv)), which by (b) contains a purely periodic u with some u_i = 2, and by (c) N_k(σ^iu) mod 2 is eventually periodic, contradicting (A**).
(d) *First proof, for the bound 25.* Suppose |O| ≤ S. By (a) and (b), O contains a purely periodic u containing a 2, with least period at most S, together with all its rotations; and for every j with u_j = 2, the member Υ(σ^ju) has preperiod n₀′ and period p′ with n₀′ + p′ ≤ S, so its letters o_k satisfy o_k = o_{k+p′} for every k ≥ S − p′. So a single index k ≥ S − p′ with o_k ≠ o_{k+p′} excludes p′ for every admissible preperiod, and refuting every p′ ≤ S for one rotation excludes u. Every purely periodic ray of least period at most S is a rotation of exactly one Lyndon word of that length. `code/orbitbound.c` enumerates the Lyndon words containing a 2 of length at most S (Duval's algorithm; their number is Σ_{n≤S}L₂(n) − 1 by the Möbius formula), computes prefixes of Υ(σ^ju) = g_{u_{j+1}}(σ^{j+2}u) by (11.14) with exact integer words, and stops at the first rotation for which every p′ ≤ S is refuted. At S = 24 all 1,465,019 words are refuted (1,465,026 rotations tried, prefixes of length at most 49).
*Second proof, for the bound 1267.* *[Added in version 6.4 and refereed separately.]* Let x = m₀ … m_{n−1} be a prefix of a member m of O. Put A_n = {x} and A_{n+1} = ∅, and for k = n, …, 1 let A_{k−1} consist of
- the words w without their last letter and the words w without their first letter, for w ∈ A_k;
- the words Υ(w), for w ∈ A_{k+1}. By (10.1) the first k − 1 letters of Υ(r) are determined by the first k + 1 letters of r.

All words of A_k are prefixes of length k of members of O, so |O| ≥ |A_k| for every k. Now let m be the least member of O in the lexicographic order. Then no word of A_k is smaller than m₀ … m_{k−1}. The search starts with the empty word. It drops x if some A_k contains a word smaller than the prefix of x of length k. It closes x if some |A_k| ≥ M. In all other cases it goes on with x1 and x2. Suppose that the search ends. No prefix of m is ever dropped, so some prefix of m is closed, and |O| ≥ M. For M = 1267 the search ends after 325,753 words, the longest of length 30 (`code/closed_ray_sets.cpp`, exact). The number 1267 is only where we stopped. The search for a given M ends if and only if there is no such O with fewer than M elements, so this method alone does not decide whether finite orbits exist. ∎

*Third proof, for the bound 4096.* *[Added in version 6.5.]* Let r ∈ O. By Lemmas 10.1(c) and 10.2 there is a chain of lifts with a letter 2, the root, such that all cuts of the descendant interval of the root have the following property in every later row t: a transition has its ray in O, and any other cut is a transition of row t + 1 with its ray in O. In both cases the string of colours at the cut in row t, without the letter, is the ray of the same cut in row t + 1. So it lies in O. Take a row in which the interval has at least three letters, and start at its left end. A step σ or R leads from a cut to a cut of the next row (Remark 11.2(d)). If the first cut stands d ≥ 3 letters before the right end of the interval, the second one stands at least 4 − 1 = 3 letters before it, since three successive letters have a sum of at least 4. So all steps stay in the interval. By [parity-columns, Lemma 2(c)], 101 suitable steps lead to a cut whose string begins with any given word of 12 letters. So all 4096 words of 12 letters begin elements of O. ∎

The search of the first proof was rerun by the referee at S = 20, 22 and 24 with identical results, and an independent brute-force program (all primitive words, every rotation, all pairs (n₀′, p′) tested explicitly) found no unresolved word for S ≤ 13. `check.sh` reruns S = 20 and the brute force for S ≤ 12; `check.sh --full` reruns S = 24 (about eleven minutes; Appendix E).

### 11.9 Proofs of Theorems 27 and 28 and Lemma 11.3

*Proof of Theorem 27.* (a) ⟹ (b): Let 𝒮 be the clopen set of run starts. Δ̂μ is the normalised image of μ restricted to 𝒮 under Δ, so supp Δ̂μ = Δ(supp μ ∩ 𝒮) = Δ(supp μ), because every point of supp μ shifts back, inside supp μ, to the start of its run, without changing Δ (this support identity is [OM, Lemma 3.1(c)]). So Δ̂μ = μ gives T(supp μ) = supp μ, a nonempty subshift with Δ(supp μ) ⊆ supp μ, which is X under N.
(b) ⟹ (a): Let Y ≠ X be a subshift with ΔY ⊆ Y; replacing Y by ∩_nΔⁿY we may assume ΔY = Y. Δ̂ maps spatially invariant probabilities on Y to spatially invariant probabilities on ΔY = Y (§10.0), and it is weak*-continuous, since ‖Λμ‖ = μ(𝒮) ≥ 1/2 (runs have length at most 2). The set of spatially invariant probabilities on Y is nonempty, compact and convex in a locally convex space, so the Schauder–Tychonoff theorem gives a Palm-fixed law on Y, whose support is not X.
(a) ⟺ (c): For x ∈ X, Z_x = closure of ∪_nO(Δⁿx) is closed and shift-invariant, and ΔZ_x ⊆ Z_x because Δ(cl A) ⊆ cl Δ(A) and ΔO(z) = O(Δz); and L(Z_x) = ∪_nL(Δⁿx). So N gives Z_x = X. Conversely, a proper Y with ΔY ⊆ Y contains a spatially minimal M, and every x ∈ M is uniformly recurrent with ∪_nL(Δⁿx) ⊆ L(Y) ≠ L(X).
(a) ⟺ (d): Z_u is closed (each condition "u ∉ L(Δⁿx)" is closed), shift-invariant and forward invariant, so N forces Z_u = ∅; conversely a proper Y with ΔY ⊆ Y omits some u and Y ⊆ Z_u.
Finally, z_K[0, ∞) = K (Lemma 10.3(a)), so Dekking's conjecture gives L(X) = L(K) ⊆ L(z_K). If x ∈ X_K, then Δⁿx ∈ X_K and L(Δⁿx) ⊆ L(X_K) ⊆ L(K) (§0.1), so (c) at x gives L(X) ⊆ L(K). (The equivalence of (c) at z_K with Dekking's conjecture would need L(z_K) ⊆ L(K), which includes closure of L(K) under reversal; we do not know this.) *[Version 6: the equivalence holds, and its proof does not assume closure of L(K) under reversal; see Theorem 36 and Corollary 13.1 in §13.]* ∎

*Proof of Lemma 11.3.* *[Added in version 4 and refereed separately: the source write-up obtained (vii) of Theorem 28 from a closing argument of another write-up, which is not included here; this lemma replaces it.]* At a step with a continuous selector, β_i∘S = 1 − β_i holds automatically: if E_e z ∈ Y_{i+1}, then S^{z₀}E_e z = E_{1−e}(Sz) ∈ Y_{i+1}, so β_i(Sz) = 1 − e. The lifting laws, the window matrices and the Brouwer argument of §9.8, and the proof of Theorem 11(c) from them, use only this property of β_i (with its finite radius), the inclusion E_e z ∈ Y_{i+1} for the allowed bits, ΔE_e z = z, the fact that every point has an allowed lift and both lifts are allowed at a free step (ΔY_{i+1} = Y_i, Lemma 0.1), that the lifting weights sum to 1, and the fact that the Y_i are subshifts; spatial minimality is used in §9.8 only through Lemma 9.4, which supplied the selectors. So they apply verbatim and give laws μ_i on Y_i with 2^f∏b_i an eigenvalue of a product of p nonnegative integer matrices, and λ₋^p ≤ ∏b_i ≤ λ₊^p. If every step were free, Y₀ would contain every lift of each of its points, hence every tile W_h(2; t) with p | h (every phase string occurs at a 2, §0.3), and Y₀ = X (Corollary 0.4(b)); so f < p. If λ₋ = λ₊, then λ± = 3/2 by Theorem 11(b), so ∏b_i = (3/2)^p by the inequalities just proved, and 2^f∏b_i = 3^p/2^{p−f} is a rational non-integer, which is not an algebraic integer. ∎

*Proof of Theorem 28.* *Existence and (i).* If N fails, there is a proper subshift Y with ΔY ⊆ Y. Decreasing chains of nonempty compact shift-invariant sets with ΔY′ ⊆ Y′ have nonempty intersections of the same kind, so by Zorn's lemma Y contains an (S, Δ)-minimal Y₀; ΔY₀ is again such a set inside Y₀, so ΔY₀ = Y₀. Conversely any Y₀ with (i) violates N.
*(iii), surjectivity.* For M′ ∈ Min(Y₀) the set Δ^{−1}M′ ∩ Y₀ is nonempty (ΔY₀ = Y₀), closed and shift-invariant, so it contains some M ∈ Min(Y₀); for z ∈ M, O(Δz) = ΔO(z) = TM, so TM is spatially minimal and contained in M′, hence TM = M′. Iterating gives the full histories. *At most two-to-one:* over a spatially minimal M′ the run starts of the lifts of its points form the space M′ × {two colours}, with return map (x, c) ↦ (Sx, 3 − c); this is minimal if S² is minimal on M′, and otherwise splits into two minimal sets exchanged by C. Filling in the runs preserves minimality of each part, so the lifts of the points of M′ form one minimal subshift or the union of two, and every spatially minimal T-preimage of M′ is one of them.
*(iii), no periodic point, under equal rates.* A periodic M ∈ Min(Y₀) is a proper spatially minimal T-periodic subshift, excluded by Theorem 11(c); a repetition T^aM = T^{a′}M with a < a′ makes T^aM periodic.
*(ii).* If Y₀ were spatially minimal, it would be a proper spatially minimal T-fixed subshift, excluded by Theorem 11(c). If CY₀ = Y₀, then Y₀ contains both lifts of each of its points, hence every tile W_h(2; t) (h ≥ 0), and Y₀ = X (Corollary 0.4(b), as in Lemma 10.3(c)). Since letter exchange does not change run lengths, ΔC = Δ and T(CY₀) = TY₀ = Y₀.
*(iv).* The closure of ∪_{n≥0}TⁿM is nonempty, closed, shift-invariant, forward invariant and contained in Y₀, so it equals Y₀ by (i).
*(v).* Palm-fixed laws on Y₀ exist by the proof of Theorem 27 ((b) ⟹ (a)); the support of each is T-fixed (proof of (a) ⟹ (b)), hence equal to Y₀ by (i). By Theorem 11(a), every Palm-fixed law has mean between λ₋ and λ₊, both equal to 3/2 by (b) of that theorem.
*(vi).* Y₀ is proper, so it omits some smooth u, and Y₀ ⊆ Z_u. By [word-frequencies](../../density/word-frequencies/NOTE.md), Corollary 1 (computer-assisted), every point of X contains every smooth word of length at most 38; Appendix B finds this up to length 26 by a separate computation that is not certified.
*(vii).* The step is not free by (ii). If it had a continuous selector, Lemma 11.3 with p = 1 and Z = Y₀ would contradict λ₋ = λ₊. ∎

(The refereed write-up obtains (vii) from a closing argument for histories with finite colour rules from another write-up, combined with Theorem 11(c); that argument is not included here, and Lemma 11.3 is used instead.)

### 11.10 Proof of Theorem 29

Throughout, Y = Y₀ satisfies (i)–(vii) of Theorem 28, q = 3/2, and Palm-fixed laws on Y have mean q, so Λμ = μ/q. A tower in Y uses only lifts in Y. A marked occurrence of a word can be followed through any tower: its sites generate complete intervals, and given the colours of the successive first children of its first site, the images of the whole word and all their internal offsets are fixed.

*(a) Forks.* For e ∈ {0, 1} the set D_e = {x ∈ Y : E_ex ∈ Y} is compact, and D₀ ∪ D₁ = Y because every point of Y = ΔY has a lift in Y. If D₀ ∩ D₁ = ∅, both are clopen and x ↦ e on D_e is a continuous selector, contradicting (vii); so 𝔅 = D₀ ∩ D₁ ≠ ∅. rad(x) > R if and only if the cylinder of x[−R, R] meets both D₀ and D₁, so A_R is clopen, and closedness of the D_e gives 𝔅 = ∩_RA_R. 𝔅 is shift-invariant by alternation, and 𝔅 = Y would give CY ⊆ Y. *Finiteness of κ.* Choose a spatially minimal M ⊆ 𝔅 and y ∈ M. By Theorem 28(iv), W occurs in Δ^jy for arbitrarily large j. Follow the occurrence through the actual j lifts back to y and then use both colours at y (both lifts lie in Y since y ∈ 𝔅); the two towers agree through j bits and differ at the next one, and they extend indefinitely since TY = Y. *(11.15).* If κ(W) > 0, the first bit fixes the one-step image of W, and W′ sits at a known position in it; the next colour of W′ fixes the colour of the whole image by alternation, and at every further step the offset needed for this transport is known from the preceding bits. So κ(W) ≥ 1 + κ(W′). *(11.16).* Suppose rad(x_i) ≤ R for H consecutive i. At each such i take the 2d + 1 words of length 2R + 2d + 1 centred at the offsets −d, …, d. They all contain the central forcing window, so κ ≥ 1 on each. They are distinct: two equal windows at distance t ≤ 2d contain a word of period t and length 2R + 2d + 1 + t ≥ 3t, a cube, and smooth words contain no cubes [Ca] (cited, not re-checked here). Each of these words expands to contain every word of the next group: on either side of the marked site there are at least R parent letters, which expand to at least R + ⌊R/3⌋ ≥ R + 2d letters because 111 does not occur, even at a second child. So by (11.15) the minimum of κ over one group exceeds the maximum over the next, the H groups are pairwise disjoint, and H(2d + 1) ≤ p_Y(2R + 2d + 1). Applying this to a periodic Δ-orbit, which is a finite list of points, shows that every periodic Δ-orbit in Y meets 𝔅.

*(b) No centred point.* Let z ∈ Y with Δz = z. Then O(z) is closed, shift-invariant and forward invariant, so Y = O(z) by (S, Δ)-minimality. The constant pointed path z, z, … meets 𝔅 by (11.16), so z ∈ 𝔅 and both lifts of z lie in Y. Since z = S^sE_e(Δz) = S^sE_ez for some s and e, the other lift is C·S^sE_ez = S^s(Cz), so Cz ∈ Y = O(z) and CY = Y, contradicting (ii). In particular z_K ∉ Y (Lemma 10.3(a)). If Y contained arbitrarily long palindromes, or words equal to the complement of their reversal, a centred limit would give x ∈ Y of the kind used in §10.5, and there Δ³x is a shift of z_K, which would lie in Y = ΔY; so both lengths are bounded, with one bound. If arbitrarily long strings of first-child colour 1 occurred in towers inside Y, compactness would give points of Y agreeing with E₀ⁿy on growing windows, hence z_K ∈ Y (Lemma 10.3(a)); for colour 2 follow the last child of the left neighbour of the cut and use the symmetry of z_K, as in §10.5(c). This gives b_Y, by compactness and without an explicit value. A singleton must then reach a 2 within b_Y steps and has a single descendant until it does, and ℓ₋ is nondecreasing, so ℓ₋(j − b_Y) ≤ ℓ^Y₋(j); the bounds q^{j+o(j)} follow from Theorem 11.

*(c) Transitivity.* Suppose Δ^mz = z with z ∈ Y. The finitely many distinct orbit closures Z_i = O(Δ^jz) have closed, shift-invariant, forward-invariant union, so their union is Y; T permutes them cyclically, with some period p. They are pairwise incomparable: if Z_i ⊆ Z_k, then Z_k ⊇ T^{k−i}Z_k ⊇ … ⊇ T^{p(k−i)}Z_k = Z_k forces equality along the cycle. By (a) some point z′ = Δ^jz lies in 𝔅. The point Δ^{j−1}z (index mod m) is a lift of z′, and so is its complement, which therefore lies in Y, hence in some Z_k; then C·O(Δ^{j−1}z) ⊆ Z_k and T(C·O(Δ^{j−1}z)) = T O(Δ^{j−1}z), so incomparability and the cycle force Z_k = O(Δ^{j−1}z), and this member is C-invariant: a free member. Since CY ≠ Y, some member is not C-invariant, so p ≥ 2. A spatially transitive Y would equal the orbit closure of one point, which lies in a single member, so p = 1, a contradiction. *[Added in version 4 and refereed separately: by Lemma 11.3 and λ₋ = λ₊, not every step of this cycle is free or has a continuous selector; the refereed write-up drew this conclusion from the closing argument mentioned after Theorem 28.]* This also gives the cycle statement in (g).

*(d) Moments.* (1) *Tile sampling.* Sample μ at a j-tile start, that is at a site that is a run start through j successive derivatives. Iterating Λμ = μ/q, these sites have intensity q^{−j} and the j-th derivative pointed at them has law μ; assigning each site to the start of its tile gives, for Borel sets E,
  (ℓ^Y₋(j)/q^j)·μ(E) ≤ μ{x : Δ^jx ∈ E} ≤ (ℓ^Y₊(j)/q^j)·μ(E). (11.28)
(2) *The first split.* Fix R and partition the parent law by τ = κ(x[−R, R]); put F_R = max κ over words of length 2R + 1 (finite by (a)). If τ = j, the whole j-step image of the window is prescribed, and at the next step two opposite colours occur over that same image, at every one of its sites; each of the R parent sites on either side of the centre has at least ℓ^Y₋(j) descendants, so every descendant of the central site lies in A_{Rℓ^Y₋(j)}. Charging the disjoint central j-tiles with this property, whose starts have intensity q^{−j}μ{τ = j}, (11.28) gives μ(A_{Rℓ^Y₋(j)}) ≥ (ℓ^Y₋(j)/q^j)μ{τ = j}, and summing over the partition,
  1 ≤ Σ_{j=0}^{F_R}(q^j/ℓ^Y₋(j))·μ(A_{Rℓ^Y₋(j)}). (11.29)
The central tile is counted under the actual law, whichever continuation it takes, and tiles at different heights need not be disjoint. If Σ_j(q^j/ℓ^Y₋(j))μ(A_{ℓ^Y₋(j)}) were finite, then μ(𝔅) = 0 (each weight is at least 1, and A_n ⊇ 𝔅), every summand of (11.29) (extended to infinity) tends to 0 as R → ∞ while being dominated by that series, and (11.29) fails; so the series diverges. Since ℓ^Y₋(j) = q^{j+o(j)}, a bound μ(A_n) = O(n^{−a}) would make it converge; so limsup n^aμ(A_n) = ∞ for every a > 0, and ∫rad^a dμ = ∞ by Markov's inequality. (3) *Markers.* Let u be a shortest smooth word omitted by Y and v = D(u) (§0.1). The words u with D(u) = ε are 1, 2, 12 and 21, which occur in every point of X, so v ≠ ε, and |v| < |u|, so v ∈ L(Y). Write u as the image E_c(v) for one colour c with possibly an exterior singleton run at each end; in any row the opposite-coloured neighbours supply those singletons, so the lift of an occurrence of v with colour c would contain u and is forbidden. Every point of Y has a lift in Y, so the other colour is forced at the first site of v (both colourings cannot be forbidden, since v ∈ L(Y)). For a finite list V of forcing words, rad(x) ≤ D_V(x) + max_{v∈V}|v| by alternation, where D_V(x) is the distance from 0 to the nearest start of a member of V; so D_V has all positive moments infinite. If almost every row meets A = ∪_{v∈V}[v], the intervals between successive visits partition almost every row, and ∫D_V^a dμ ≤ ∫_A T_A^{1+a} dμ, where T_A is the return time.

*(e) Complexity.* A branching past of a spatially minimal subshift is a left-infinite word admitting both next letters there; every spatially minimal subshift of X has one (Lemma 9.3(a)). Deleting its last letter and reading the preceding complete runs gives a branching past of the derived system (the two continuations give run lengths 1 and 2); in reverse, a lift takes a branching past to at least one branching past, and over a minimal subshift contained in 𝔅 both colours lift (in the two-component case of the proof of Theorem 28(iii) the alternating selector takes the same value on the two continuations, by shifting into their common past). Record the last letters at h successive pasts; let b_Y(h) count the distinct records over all spatially minimal subshifts of Y and b_𝔅(h) those starting in one contained in 𝔅 (the empty record counted once in both). Every record extends by lifting and every record of the second kind extends by both letters, and lifts of different records do not collide, so b_Y(h + 1) ≥ b_Y(h) + b_𝔅(h) ≥ b_Y(h) + 1, and b_Y(h) ≥ h + 1. Reading a record needs a suffix of length at most 2Σ_{j<h}ℓ₊(j) = q^{h+o(h)} (each extra letter at a decoding level contributes at most ℓ₊(j) letters after j lifts). So distinct records give distinct right-special words of every longer length, and in a binary subshift p_Y(n + 1) − p_Y(n) counts the right-special words of length n; take h = ⌊(1 − ε)log n/log q⌋. If 𝔅 contains infinitely many spatially minimal subshifts, b_𝔅(h) → ∞ (distinct minimal subshifts cannot share a past, and records of all lengths distinguish pasts). For the upper bound, a first-child colour string of length j has O(γ_Y^j) possibilities, by cutting it into blocks of length b_Y, none constant. Project a word of length n to its ancestors until it meets at most six sites for the first time, at depth j ≤ (1 + o(1))log n/log q by (b); record these letters, the j colours at the first of them and the position of the first internal boundary of depth j (at most n choices). These data recover the word by expansion, and summing over j gives p_Y(n) ≤ n^{1+α_Y+o(1)}.

*(f) Error floor.* Condition μ on a run start and read the derivative and the colour of that run; the parent marginal is μ, and e_R ≤ μ(A_R)/2. Let v be the vector of probabilities of the words of length n = 2R + 1 (the edges of the graph in (f)). For each such word choose a most likely colour of its central run and let the corresponding column of F count the windows of length n around the children of the central site after lifting with that colour (the window has a witness in Y). With the true colours the mean count vector is qv by tile sampling, and a wrong guess changes a column by at most 4 in ℓ¹. So z = (3I − 2F)v = 2(qv − Fv) has ‖z‖₁ ≤ 8e_R, and each column of A = 3I − 2F has ℓ¹ norm at most 7. Let P be a fundamental circulation basis of the graph for a spanning forest, with d′ columns; its nonzero maximal minors are ±1 (arbitrary integer values on the d′ edges outside a spanning forest extend uniquely to an integer circulation by removing leaves), so its Plücker vector w = ∧(columns of P) has entries 0 and ±1. Since A ≡ I (mod 2), every nonzero coordinate of (∧^{d′}A)w stays odd, so ‖(∧^{d′}A)w‖₁ ≥ ‖w‖₁. On the other hand v is a nonzero circulation (1ᵀv = 1) with (A − z1ᵀ)v = 0, so (∧^{d′}(A − z1ᵀ))w = 0. Expanding ∧^{d′}(A − z1ᵀ) on each basis wedge, terms using the rank-one part twice vanish, and the d′ single replacements have total ℓ¹→ℓ¹ norm at most d′·7^{d′−1}‖z‖₁ on basis wedges (an operator bound, not a product over the columns of P). The triangle inequality gives ‖w‖₁ ≤ d′7^{d′−1}·8e_R‖w‖₁, which is (11.17).

*(g) With a Δ-periodic point.* The cycle is as in (c). Take two-sided sequences of spatially invariant laws η_i on the members, with Δ̂η_{i+1} = η_i, using a fair independent colour at every free output and, at the other steps, choosing uniformly among the allowed colours of each base point (measurable and equivariant, because the allowed set flips at the next run); start arbitrarily far back and use compactness on finite coordinate sets (the required relations, including the fair lift, are closed). Put w₀ = 1 and w_{i+1} = w_ib(η_i)/q; by (b), log w_i = o(|i|). As in the proof of Theorem 11(a), normalise Σ_{|i|≤N}w_iη_i and pass to a subsequence on which the relative boundary weight vanishes, keeping separate limits μ′_i for the p residue classes; then qΛμ′_{i+1} = μ′_i, and μ′ = Σ_iμ′_i is Palm-fixed. With a_i = ‖μ′_i‖, a_{i+1} ≤ (10/9)a_i, because every spatially invariant law has mean at most 5/3 (no 222). At a free output the Palm sample keeps an exactly fair colour over its parent; this piece has weight a_i in the Palm sample of μ′, so any predictor, even one seeing the whole parent, errs with probability at least a_i/2. Cyclically min_ia_i ≥ 1/Σ_{s<p}(10/9)^s.

*(h) Without a Δ-periodic point.* *Types.* Decorate each parent site with its letter and all its future first-child colours (its **type**). Taking μ at an h-start, reading the h-th derivative as parent and keeping the first h future colours at all sites gives consistent, spatially invariant laws (forgetting the last lift amounts to reading Δ at a run start and using Δ̂μ = μ), whose limit is a law on decorated rows; ϖ is its one-site marginal. The future colours at one site, with the word, determine the types throughout the word (the first bit flips across one parent, the next bits are transported across its images, reversibly on finite prefixes); so a type t determines its ordered list of child types and its j-length L_j(t). Write ϱ for the law on decorated rows and t(·) for the type at 0. For Borel sets E of decorated rows, the pointed j-ancestor of a sample of ϱ lies in E with probability q^{−j}∫_E L_j(t) dϱ (the decorated form of (11.28): summing over one generation of children gives q times the decorated child law, by the return map between successive starts one level apart). (1) *No repeated type.* The same type cannot occur at two different depths on one ancestral line: repeating the segment between the occurrences, which is legal since a type determines its children and their types, and comparing the pointed rows one period apart (matching margins grow by at least one per lift because of the forced opposite letters outside each image) gives a Δ-periodic point in Y. So for an atom t of ϖ, disjointness gives ϖ{t}Σ_jL_j(t)/q^j ≤ 1, and L_j(t) ≥ ℓ^Y₋(j) ≥ ℓ₋(j − b_Y) gives (11.18). (2) *Voting.* Let ε_R be the least error in predicting the whole infinite colour string of the central site by one string for each window of radius R (it exists: there are finitely many windows). Expanding the known window and using the one-step predictor of radius Rℓ^Y₋(j) at every descendant of the central site at stage j, corrected by the known index parity, an incorrect majority needs at least ℓ^Y₋(j)/2 errors, whose expected number in the tile is q^je_{Rℓ^Y₋(j)} by decorated counting; a union bound over the stages gives
  ε_R ≤ 2Σ_{j≥0}(q^j/ℓ^Y₋(j))·e_{Rℓ^Y₋(j)}. (11.30)
So for each β > 0, e_R = O(R^{−β}) gives ε_R = O(R^{−β}); then ϖ is purely atomic (the finite lists of predicted types have union of full mass), and (1) gives (11.18). (3) *Many centres.* Let R ≥ 10 and a = ⌊R/10⌋. At each depth 0, …, n − 1 of a decorated terminal site, apply the whole-string predictor to the windows of radius R centred at the offsets −a, …, a from the ancestor. At one depth these windows are distinct (cube-freeness, 2R + 1 ≥ 4a), and each expands to contain all those at the next younger depth (margins R − a gain at least ⌊(R − a)/3⌋ ≥ 2a), hence those at every younger depth. If the same word were correctly decoded twice, its two ordered type lists would be identical, the younger copy would lie inside the expansion of the older, and the nondecreasing self-map sending each index of the younger word to its ancestor index in the older one would have a fixed index, a repeated type on one line, excluded by (1). So there are at most p_Y(2R + 1) successes in the whole array; at each offset at depth j the error probability is at most (ℓ^Y₊(j)/q^j)ε_R, so
  n − p_Y(2R + 1)/(2a + 1) ≤ ε_R·Σ_{j<n}ℓ^Y₊(j)/q^j. (11.31)
Take R = ⌊n^{1/(α_Y+ε)}⌋; by (e) the subtracted term is o(n), and ε_R = O(R^{−β}). Since ℓ₊(j)/q^j is nondecreasing (the two last colours give next lengths summing to three times the common length), ℓ₊(n)/qⁿ ≥ c_εn^{β/(α_Y+ε)} eventually, and ε → 0 gives the first bound in (11.19). Likewise ℓ₋(j)/q^j is nonincreasing from j = 1, and its summability (11.18) gives n·ℓ₋(n)/qⁿ → 0, hence the second bound.

*(i)* is the remark before it: ℓ₋(j)/ℓ₊(j) ≤ ℓ₋(j)/q^j. ∎

### 11.11 Where 1 and 2 enter (version 4)

In §§11.1–11.7 the integers enter through: one forced step at a singleton and two reflected children at a 2, which give the two-way coding and the binary orientation I; three incoming physical labels and the uniform count 3^n; no three consecutive singletons (N_n ≥ (L_n − 2)/3 and L_{j−1}/L_j ≤ 3/4); and the odd sum 1 + 2 = 3 in (11.21) (the alternating sums of a word and its complement add to 0 or ±3), in the fair sign of δ_n and in the reference law (a label of cost k has probability 3^{−k}). A middle child at a triple would break the two-way coding. In §11.2 the odd sum gives the parity rule; over {1, 3} every crossing is a power of C. In §11.10 a singleton can persist while a 2 creates two children; the absence of 111 gives the margin gains in (11.16) and (11.31); the absence of triples makes a symmetric site a singleton and a symmetric gap a 2; and the odd numerator and even denominator of 3/2 give 3I − 2F ≡ I (mod 2) in (11.17). Over {1, 3} the fair mean is 2, the matrix 2I − F need not preserve any nonzero minor modulo 2, the integer obstruction behind Theorem 11(c) and Lemma 11.3, which produces the fork, disappears, and Henry's example (Remark 9.1) is a finite-rule cycle with an empty fork set.

---

## 12. Addendum: the residue W_N, version 5

*[Added in version 5 and refereed separately.]* This section adds necessary properties of the residue W_N of Theorem 28. They come from two further write-ups and one review, each refereed blind once; the referees' repairs are applied (status paragraph of version 5). §12.1 treats a residue without Δ-periodic points on which some Palm-fixed law guesses colours at a power rate, the case of Theorem 29(h): almost all of the ancestor-tilted mass must then sit on types with polynomially long tiles (Theorem 30). §12.2 treats Δ-periodic points. A residue has none of least period 1 or 2, its towers have no long alternating strings of first-child colours, and a reflection filter restricts the possible periodic histories (Theorem 31). For any Δ-periodic point of X, a step between the orbit closures of two consecutive derivatives has a continuous selector exactly when it has no fork, exactly when its input member has a continuous eigenvalue −1 (Theorem 32). §12.3 treats a Palm-fixed law that guesses colours slowly. Its error survives revealing the best c·log₂k phase strings at each height k, at most heights (Theorem 35). The cause is a finite obstruction on the graphs of the phases along one tile (Lemma 12.3, Theorem 34), which also makes the number of legal phase strings at a 2 grow at least like (1/27)·k log₂ k. None of these results excludes W_N.

### 12.0 Standing notation

Throughout §12, unless a statement says otherwise, λ₋ = λ₊, q = 3/2, and Y = Y₀ has properties (i)–(vii) of Theorem 28; we call such a Y a **residue**. The notation 𝔅, rad, A_R, b_Y, α_Y, ℓ^Y₋(j), ℓ^Y₊(j) is that of Theorem 29, and ℓ₋(j), ℓ₊(j) are the extreme lengths of j-fold expansions of a 2 in X (§10), with ℓ₋(0) = ℓ₊(0) = 1. Every Palm-fixed law μ on Y has mean q and support Y (Theorem 28(v)). For such μ:

- The **type** of a site is its letter followed by its infinite string of future first-child colours, written as bits (0 for colour 1, 1 for colour 2). ϱ is the spatially invariant law on decorated rows built from μ in §11.10(h); its row marginal is μ, and ϖ is the law of the type of site 0 under ϱ. For a type t, L_j(t) is the length of its j-fold expansion and Z_j(t) = L_j(t)/q^j. By its construction, ϖ is carried by types realised along towers of lifts inside Y.
- A **key** of depth k is p = (a; b) with a ∈ {1, 2} and b ∈ {0,1}^k. [p] is the set of types beginning with p, ϖ[p] its mass, pz the key extended by the bit z, and L(p) = |W_k(a; b)| (§0.2), the common j-length of the types in [p].
- *The decorated identity, offset form.* For a ϱ-sample, a Borel set E of types and i ≥ 0, the probability that the j-ancestor of site 0 has its type in E and site 0 sits at offset i of that ancestor's j-tile is
  q^{−j}ϖ(E ∩ {L_j > i}). (12.1)
  Summed over i this is the decorated form of (11.28) used in §11.10(h). It follows from it: the j-tile starts whose ancestor has type in E have intensity q^{−j}ϖ(E), each such start with j-length greater than i carries exactly one site at offset i, and by spatial invariance the probability that site 0 is such a site equals their intensity. Read from the ancestor's side, (12.1) says: for every f ≥ 0 on pointed decorated rows,
  E_ϱ Σ_s f(S^s x^{(j)}) = q^j ∫f dϱ, (12.2)
  where x^{(j)} is the j-th descendant row of the sample x (fixed by the types) and s runs over the j-fold descendants of site 0. For f depending on the row only, ∫f dϱ = ∫f dμ.
- e_R = e_R(μ) is as in Theorem 29. It is nonincreasing in R, and it is also the least error in guessing the first bit of the type of site 0 of a ϱ-sample from x[−R, R] (the parent of the Palm experiment has law μ; §11.10(h)). ε_R is the least error in guessing the whole type of site 0 from x[−R, R] (§11.10(h)(2)). μ **guesses fast** if e_R = O(R^{−β}) for some β > 0, and **slowly** otherwise (for every β > 0, limsup_R R^βe_R = ∞).
- By §11.10(h)(1), if Y has no Δ-periodic point, a type cannot occur twice on one ancestral line, and every atom t of ϖ satisfies
  ϖ{t}·Σ_{j≥0}Z_j(t) ≤ 1. (12.3)

### 12.1 Fast guessing forces mass escape

Put Z̄_n = n^{−1}Σ_{j<n}Z_j. By (12.1) with E the set of all types, ∫Z_j dϖ = 1, and Z_j dϖ is the law of the type of the j-ancestor of site 0 of a ϱ-sample: the **ancestor-tilted** law at age j. Z̄_n dϖ is the average of these laws over the ages j < n.

**Theorem 30 (mass escape).** Assume that Y has no Δ-periodic point, let μ be a Palm-fixed law on Y, and suppose p_Y(n) ≤ n^{1+α+o(1)} for some α ≥ 0 (for instance α = α_Y, by Theorem 29(e)). If e_R(μ) = O(R^{−β}) for some β > 0, then for every c with 0 < c < β/α (every c > 0 if α = 0)

  ∫_{Z̄_n > n^c} Z̄_n dϖ → 1, (12.4)
  (1/n)·Σ_{j<n} ∫_{Z_j > n^c} Z_j dϖ → 1, (12.5)

while ϖ{Z̄_n > n^c} ≤ n^{−c}. If α > 0, then

  liminf_n (1/log n)·∫Z̄_n log Z̄_n dϖ ≥ β/α. (12.6)

*Sampling.* ϖ is the type law of the one fixed law μ (a site of a ϱ-sample). (12.4) and (12.6) concern the ancestor-tilted laws Z̄_n dϖ, and (12.5) their versions age by age, as a density statement over the ages j < n with no assertion at every j. Nothing here transfers to a family of laws that changes with the age.

Theorem 29(h) gets (11.19) from the existence of some long tiles; (12.4) says that the long tiles must carry almost all of the ancestor-tilted mass. So fast guessing by μ is excluded as soon as, along some sequence of n, a fixed positive share of the ancestor-tilted mass sits on types with Z̄_n ≤ n^{o(1)}.

*Remark 12.1 (the atomic part).* Under the same hypotheses, but with no assumption on p_Y, ϖ is purely atomic (§11.10(h)(2)), and Z̄_n(t) → 0 at every atom by (12.3). So Z̄_n → 0 in ϖ-probability while ∫Z̄_n dϖ = 1, and ∫min(Z̄_n, 1) dϖ → 0. Hence if ∫min(Z̄_n, 1) dϖ stays bounded away from 0 along a subsequence, μ guesses slowly.

*Proof of Theorem 30.* Let R ≥ 10 and a = ⌊R/10⌋. Under ϱ ⊗ (u uniform on {−a, …, a}) let E be the event that the optimal whole-type predictor of radius R, applied at site u, is wrong; by spatial invariance of ϱ, P(E) = ε_R. Sample a terminal site and consider the array of windows of radius R centred at the offsets u ∈ [−a, a] from its ancestors at the ages j < n. By the argument for (11.31) in §11.10(h)(3), which uses that Y has no Δ-periodic point, at most p_Y(2R + 1) of the n(2a + 1) entries of the array are decoded correctly. By (12.1) the age-j ancestor has the tilted law Z_j dϱ, so the expected number of correct entries is n(2a + 1)·∫1_{E^c}Z̄_n d(ϱ ⊗ unif), with Z̄_n evaluated at the type of site 0. Hence ∫1_{E^c}Z̄_n ≤ p_Y(2R + 1)/(n(2a + 1)), and for every T > 0

  ∫_{Z̄_n ≤ T} Z̄_n dϖ ≤ p_Y(2R + 1)/(n(2a + 1)) + T·ε_R. (12.7)

The same right side bounds (1/n)Σ_{j<n}∫_{Z_j≤T}Z_j dϖ, splitting the failure term at each age separately. By (11.30), e_R = O(R^{−β}) gives ε_R = O(R^{−β}). Given c < β/α, choose ε > 0 with c < β/(α + ε), and put R = ⌊n^{1/(α+ε)}⌋ and T = n^c. The first term of (12.7) is at most n^{(α+o(1))/(α+ε)−1} → 0 and the second is O(n^{c−β/(α+ε)}) → 0. Since ∫Z̄_n dϖ = 1, this proves (12.4) and (12.5), and Markov's inequality gives ϖ{Z̄_n > n^c} ≤ n^{−c}. For (12.6), Z̄_n log Z̄_n ≥ c·log n·Z̄_n on {Z̄_n > n^c} and Z̄_n log Z̄_n ≥ −1/e everywhere; let c ↑ β/α. ∎

The next two statements are weaker in kind (Supporting); they hold for every Palm-fixed law on Y without assuming fast guessing.

**Proposition 12.1 (a two-test obstruction).** Assume that Y has no Δ-periodic point and let μ be a Palm-fixed law on Y. Put d_m = ∫|m^{−1}Σ_{i<m}x_i − q| dμ(x). Then

  Σ_{k≥0}(d_{2^k} + e_{2^k}(μ)) = ∞. (12.8)

The proof uses only that μ is a Palm-fixed law of mean q on X whose support contains no Δ-periodic point; it does not use λ₋ = λ₊. *Sampling:* d_m is a spatial average under μ and e is the Palm error; both are paid through (12.2). So on such a support a law cannot both have dyadically summable spatial fluctuations and guess colours with dyadically summable error.

*Proof.* Suppose both series converge. Fix r and, in a ϱ-sample x, the three adjacent blocks [0, r), [r, 2r), [2r, 3r). For each block let B_j be the length of its j-fold expansion in x^{(j)}, so B₀ = r and B_{j+1} is the sum of the letters of the j-th expanded block. Write A_m(s) = m^{−1}Σ_{l<m}x^{(j)}_{s+l}. Replacing each term x^{(j)}_s − q of B_{j+1} − qB_j by A_m(s) − q changes the sum by at most 2m, since only letters near the two ends are affected. So (12.2), applied to f = |A_m(0) − q| with ∫f dμ = d_m, gives

  E|B_{j+1}/(rq^{j+1}) − B_j/(rq^j)| ≤ q^{−1}[d_m + 2m/(rq^j)]. (12.9)

Take for m the largest power of two m_j at most √(rq^j). Each power of two equals m_j for a bounded number of j, independently of r, and m₀ → ∞ as r → ∞; so the sum over j ≥ 0 of the right side of (12.9) tends to 0 as r → ∞. By Markov's inequality, with probability 1 − o(1) all three ratios B_j/(rq^j) stay in [3/4, 5/4] for every j.
At stage j, guess the next first-child colour of every site of the expanded middle block from its window of radius m_j (for large r it lies inside the three expanded blocks on the event above), correct each guess by the parity of the site's position, and take the majority as the colour of the first run of the next expansion of the middle block. By (12.2) the expected number of wrong guesses at stage j is rq^je_{m_j}. On the event above a wrong majority needs at least 3rq^j/8 of them, so a wrong majority occurs at some stage with probability at most (8/3)Σ_je_{m_j} = o(1). The colour of the first run of the middle block fixes the colours of all runs of the current three-block word, by alternation. So on the intersection of the two events, which has positive probability for large r, the word x[0, 3r) determines every later expansion of the middle block through this simulation, hence the types of its r sites. Some single word w has positive probability of occurring as x[0, 3r) together with this success. The types of the middle sites are then functions of w on an event of positive probability, so by spatial invariance each of them is an atom of ϖ, and (12.3) gives Σ_jL_j(t)/q^j < ∞ for each. So Σ_jB_j/q^j < ∞ for the middle block, while on the event every term is at least 3r/4. This is a contradiction. ∎

**Proposition 12.2 (an L^p version).** Assume that Y has no Δ-periodic point and let μ be a Palm-fixed law on Y. If sup_j ∫Z_j^p dϖ < ∞ for some p > 1, then

  Σ_{k≥0} e_{2^k}(μ)^{1−1/p} = ∞. (12.10)

*Sampling:* the hypothesis bounds moments of the ancestor-tilted densities Z_j under ϖ; the change of measure in the proof is exact.

*Proof.* Let K₀f(t) = q^{−1}Σ_{u∈τt}f(u), summing over the child types u of t with multiplicity. By (12.2) with j = 1, K₀ preserves ∫·dϖ, and K₀^j1 = Z_j. A site has at most two children, so Jensen's inequality gives ‖K₀f‖_p ≤ (4/3)^{1−1/p}‖f‖_p. The averages Z̄_n are bounded in L^p(ϖ); let h be a weak limit of a subsequence. Then h ≥ 0, ∫h dϖ = 1, and K₀h = h, because K₀Z̄_n − Z̄_n = (Z_n − Z₀)/n → 0 in L^p. At an atom t of ϖ, Z̄_n(t) → 0 by (12.3), so h vanishes on the atoms. Fix R and let E_j be the event, on decorated rows, that the majority vote of the proof of (11.30) fails at stage j: every descendant of site 0 at depth j guesses its next colour from its window of radius Rℓ^Y₋(j), each guess is corrected by its parity, and the majority is wrong. A failure needs at least L_j(t)/2 wrong guesses, t the type of site 0, so (12.2) gives ∫_{E_j}Z_j dϱ ≤ 2e_{Rℓ^Y₋(j)}. Since h = K₀^jh, Hölder's inequality for the measure that gives each depth-j descendant of site 0 the weight q^{−j} under ϱ, whose L^p norm of h is ‖h‖_p because K₀ preserves integrals, gives

  ∫_{E_j}h dϱ ≤ ‖h‖_p·(2e_{Rℓ^Y₋(j)})^{1−1/p}.

By Theorem 29(b) and Lemma 9.2, ℓ^Y₋(j) ≥ ℓ₋(j − b_Y) ≥ c₀q^{j/2} for some c₀ > 0 and all j. Since e is nonincreasing, if the series (12.10) converged, then Σ_j∫_{E_j}h dϱ would tend to 0 as R → ∞. For large R the event that every stage succeeds would then have positive h dϱ-mass. On that event the type of site 0 is a function of x[−R, R], because the expansions of the window cover the windows used at every stage (as in the proof of (11.30)). So it takes finitely many values, and one of them would be an atom of ϖ with positive h-mass. This is a contradiction. ∎

### 12.2 Δ-periodic points

*Histories.* Let z ∈ X with Δ^mz = z, put z_k = Δ^kz (k mod m), let c_k = z_k(0), and let o_k be the offset of 0 in the run of z_k that expands site 0 of z_{k+1}, so that 0 ≤ o_k < c_{k+1} and z_k = S^{o_k}E_{c_k−1}z_{k+1}. The cyclic list (c_k, o_k)_{k mod m} is the **history** of z. More generally a two-sided path (x_k)_{k∈ℤ} in X with Δx_{k+1} = x_k has a two-sided history. *Uniqueness:* a two-sided history determines the path. Lifting a factor of x_{k+1} that is known to be correct gives a correct factor of x_k, bordered on each side by one more forced letter, because the runs next to an expanded word have the colours opposite to its end runs. So the known windows grow by at least one letter on each side per lift (§11.10(b) uses the case m = 1).

*Reflections.* Let R(x) = (x_{−i})_{i∈ℤ} and R′(x) = (x_{−1−i})_{i∈ℤ}. R maps X onto X (reversal preserves smoothness), commutes with Δ and with C, and conjugates S to S^{−1}. On the points x with x₋₁ ≠ x₀ (0 is a run start), R′ commutes with Δ: the run of R′x at 0 is the reflection of the run of x ending at −1. On histories, R acts by (c_k, o_k) ↦ (c_k, c_{k+1} − 1 − o_k). When every o_k is 0, so that 0 is a run start of every z_k, R′ acts by (c_k, 0) ↦ (3 − c_k, 0). Both maps send orbit closures to orbit closures. RY is again a residue, since every property in Theorem 28 is preserved by R.

**Theorem 31 (Δ-periodic points of a residue).** Let Y be a residue.
- (a) Y contains no point z with Δ²z = z. So every Δ-periodic point of Y has least Δ-period at least 3. (This does not exclude a T-cycle of two subshifts, which could come from a point of least period 4.)
- (b) There is b′_Y ≥ b_Y, not effective, such that no b′_Y consecutive first-child colours along a tower inside Y are all equal or alternate. Hence p_Y(n) ≤ n^{1+α′_Y+o(1)} with α′_Y = log γ′_Y/log q and γ′_Y = (2^{b′_Y} − 4)^{1/b′_Y}, in addition to the bound of Theorem 29(e).
- (c) (Reflection filter.) Let z ∈ Y with Δ^mz = z, and let p be the length of the T-cycle of the members O(Δ^kz) (Theorem 29(g)). If R, or R′ when every offset of the history is 0, maps the history of z to its rotation by k, then 2k ≡ 0 (mod m), and either k ≡ 0 (mod p), or p ≥ 4 is even and k ≡ p/2 (mod p). In particular, when p = 2 no such history has k odd. Applied to RY, the same excludes, when p = 2, a history whose image under R has all offsets 0 and is mapped by R′ to an odd rotation of itself.

By exact enumeration (Appendix F), the histories of least period m, up to rotation, that R or R′ maps to a nontrivial rotation of themselves number 2, 0, 3, 0, 5, 0, 12 for m = 2, …, 8, always with k = m/2. For odd m the filter is empty, since 2k ≡ 0 (mod m) forces k ≡ 0; for m ≥ 3 it removes only the cycles with p = 2 of a few symmetric histories.

*Proof.* (a) Suppose Δ²z = z with z ∈ Y, and write the history as (c₀, o₀), (c₁, o₁). By Theorem 29(g), the members O(z₀), O(z₁) form a T-cycle of length p = 2 with a free (C-invariant) member; since CY ≠ Y and Y is their union, the other member is not C-invariant. If c₀ = c₁ and o₀ = o₁, the history has period 1, so z₁ = z₀ by uniqueness and Δz = z, which Theorem 29(b) excludes. If c₀ = c₁ = 2 and o₀ ≠ o₁, R maps the history to ((2, o₁), (2, o₀)), the history of z₁, so Rz₀ = z₁ by uniqueness. Otherwise the letters are 1 and 2; say c₀ = 1 and c₁ = 2 (the other order is the same after renaming). Then o₁ < c₀ = 1 forces o₁ = 0. If o₀ = 0, every offset is 0, and R′ maps the history to ((2, 0), (1, 0)), the history of z₁, so R′z₀ = z₁. If o₀ = 1, R maps the history to ((1, 0), (2, 0)): Rz is a point of the residue RY with Δ²Rz = Rz and all offsets 0, and the previous case applies to RY. In the remaining cases ψz₀ = z₁ with ψ ∈ {R, R′}; ψ maps O(z₀) onto O(z₁) and commutes with C, so O(z₀) is C-invariant if and only if O(z₁) is. This contradicts the first sentence.
(b) Suppose towers inside Y contain arbitrarily long strings of alternating first-child colours. Centre such strings at their middle levels and take a limit in the compact set Y. This gives a two-sided path (y_k)_{k∈ℤ} in Y with Δy_{k+1} = y_k, every offset 0 and alternating letters, because these are closed conditions. Its history has period 2, so y₂ = y₀ by uniqueness, and y₀ ∈ Y satisfies Δ²y₀ = y₀, contradicting (a). Together with b_Y this gives b′_Y. In the proof of Theorem 29(e), cut each first-child colour string into blocks of length b′_Y, none constant or alternating; there are at most 2^{b′_Y} − 4 choices per block (b′_Y ≥ 3), and the rest of that proof is unchanged.
(c) Rz₀ (or R′z₀) is Δ^m-periodic, its history is the reflected history, and this equals the history of z_k, so Rz₀ = z_k by uniqueness. Since R commutes with Δ, Rz_j = z_{j+k} for all j. For R′, every z_j and every R′z_j has 0 as a run start, so the commutation holds along the whole tower, and again R′z_j = z_{j+k}. Since R² = R′² = id, z₀ = z_{2k}, so 2k ≡ 0 (mod m), and hence 2k ≡ 0 (mod p) because p divides m. The reflection maps the member O(z_j) onto O(z_{j+k}) and commutes with C. So the indicator of the C-invariant members, a function on ℤ/p, is invariant under adding k, and it is not constant (a free member exists, and not every member is free since CY ≠ Y). With 2k ≡ 0 (mod p) this leaves k ≡ 0, or k ≡ p/2 with p even; an invariant non-constant function on ℤ/2 under adding 1 does not exist, so p ≥ 4 in the second case. ∎

**Theorem 32 (member steps of a Δ-periodic point).** Let z ∈ X with Δ^mz = z, z_k = Δ^kz and Z_k = O(z_k) (indices mod m), so that ΔZ_k = Z_{k+1}. The **step into Z_k** lifts points of Z_{k+1} (its **input member**) into Z_k. Put D_e = {x ∈ Z_{k+1} : E_ex ∈ Z_k} for e ∈ {0, 1} and F_k = D₀ ∩ D₁, the forks of the step. The step is **free** if CZ_k = Z_k.
- (a) For each k the following are equivalent:
  - (1) F_k = ∅;
  - (2) the step has a continuous selector: a continuous β: Z_{k+1} → {0, 1} with E_ex ∈ Z_k if and only if e = β(x);
  - (3) the input member Z_{k+1} carries a continuous β with β∘S = 1 − β (a continuous eigenvalue −1);
  - (4) there is R such that z_{k+1}[t − R, t + R] = z_{k+1}[t′ − R, t′ + R] implies t ≡ t′ (mod 2).

  A free step satisfies none of them.
- (b) Let z lie in a residue Y, and let the T-cycle of Theorem 29(g) have length p, with f free steps, g singular steps (neither free nor with a continuous selector) and s steps with a continuous selector, so that f + g + s = p. The members that carry a continuous eigenvalue −1 are exactly the input members of the s selector steps. Since f ≥ 1 and g ≥ 1 (Theorem 29(g)), at most p − 2 members carry one. For p = 2 none does: if Z₀ is the free member, Z₁ is the input member of the free step and Z₀ that of the singular step.

Part (a) does not use a residue; it holds for the orbit closures of every Δ-periodic point of X. For a spatially minimal input member it contains Lemma 9.4.

*Proof.* (a) D₀ and D₁ are closed, and they cover Z_{k+1}: every x ∈ Z_{k+1} = ΔZ_k is Δy with y ∈ Z_k, and shifting y to the start of its run at 0 gives E_ex ∈ Z_k for some e.
(1 ⇔ 2) If F_k = ∅, D₀ and D₁ are disjoint closed sets covering Z_{k+1}, hence clopen, and β = e on D_e is a continuous selector. A selector excludes forks by definition.
(3 ⇔ 4) Given β, it has a finite radius R, and β(S^tz_{k+1}) = β(z_{k+1}) + t (mod 2), so (4) holds. Conversely, under (4) the function S^tz_{k+1} ↦ t mod 2 is a function of the window of radius R on the dense orbit; every window of Z_{k+1} occurs in z_{k+1}, so it extends continuously to Z_{k+1}, with β∘S = 1 − β.
(not 4 ⇒ not 1) Take t_R ≢ t′_R (mod 2) with equal windows of radius R in z_{k+1}. Along a subsequence S^{t_R}z_{k+1} → x, hence also S^{t′_R}z_{k+1} → x, and the parities of t_R are constant. Shifting z_k to the start of the run expanding site t gives E_{e₀+t mod 2}(S^tz_{k+1}) ∈ Z_k, where e₀ = c_k − 1 (iterate S^{y₀}E_ey = E_{1−e}(Sy)). By continuity of E_e and closedness of Z_k, both E_ex and E_{1−e}x lie in Z_k for some e, so x ∈ F_k.
(not 1 ⇒ not 4) Let x ∈ F_k. Then E_ex = lim S^{u_n}z_k, and since "0 is a run start" is clopen, u_n is eventually the start of some run t_n of z_k, with e₀ + t_n ≡ e (mod 2). Applying Δ, S^{t_n}z_{k+1} → x. Doing the same with 1 − e gives t′_n of the other parity with S^{t′_n}z_{k+1} → x. So windows of every radius agree at positions of opposite parity, and (4) fails.
At a free step, E₁x = CE₀x, so D₀ = D₁ = Z_{k+1} and F_k ≠ ∅.
(b) The steps of the cycle are those of (a), taken modulo p. By (a) a member carries a continuous eigenvalue −1 exactly when the step out of which it is the input has a selector. k ↦ k + 1 is a bijection of ℤ/p, so the number of such members is s = p − f − g ≤ p − 2. For p = 2, s = 0. ∎

### 12.3 Slow guessing

Let μ be a Palm-fixed law on the residue Y. Put m_j = ℓ₋(j) and M_j = ℓ₊(j); under λ₋ = λ₊ both are q^{j+o(j)}, and a tile of a 1 has length at most M_j, since a 1 stays a single letter until it becomes a 2 and ℓ₊ is nondecreasing. A key p = (a; b) of depth k is **legal** if it occurs along a tower inside Y: some x⁽⁰⁾, x⁽¹⁾, … in Y with Δx^{(i+1)} = x^{(i)} have a site of letter a in x⁽⁰⁾ whose first k first-child colours are b. It is **disputed** if d(p) = min{ϖ[p0], ϖ[p1]} > 0. For a list F of k-bit strings put

  B_k(F) = Σ_{b∉F} d(2; b),  Q_k(F) = q^{−k}Σ_{b∉F} L(2; b)·d(2; b),

let B_k[m] and Q_k[m] be their minima over lists with |F| ≤ m (the two optimal lists may differ), and B_k = B_k[0]. Put J(m) = 2^{27m+28}.

*Padded markers.* For a key p = (a; b) of depth k let P₀ be the letter a, marked. For 1 ≤ s ≤ k let P_s be the expansion of P_{s−1} in which the run expanding the marked site has colour 1 + b_s, with one letter added at each end, opposite to the adjacent end run; the marked site of P_s is the first child of the marked site of P_{s−1}. Put P(p) = P_k. In a tower, the runs next to the expansion of a word have the colours opposite to its end runs, so the added letters are the actual neighbouring letters: P(p) is the actual word around the k-tile of every site with key p. Conversely, as for the markers of §9.7, every occurrence of P(p) in a point of X certifies a k-start with key p at its marked position. The added margins have lengths at least 1, 2, 3 after one, two, three steps; three consecutive letters of a smooth word contain a 2, so for k ≥ 3 P(p) extends at least m_{k−3} letters beyond the k-tile on each side.

**Theorem 33 (the exact cost of extra information).** Let μ be a Palm-fixed law on Y.
- (a) A key p is legal if and only if ϖ[p] > 0. So p is disputed if and only if both of its extensions are legal.
- (b) In the Palm experiment (a ϱ-sample; guess the first bit of the type of site 0), let p be the key of depth k of the k-ancestor of site 0, i the offset of site 0 in that ancestor's k-tile, and z the (k + 1)-th bit of the ancestor's type. Then for every key p of depth k, 0 ≤ i < L(p) and z ∈ {0, 1},
  P(p, i, z) = q^{−k}ϖ[pz], (12.11)
  and the bit to be guessed is z ⊕ (i mod 2). Hence Q_k(F) is exactly the least error of a guess that sees (p, i) and receives the answer free whenever the ancestor letter is 1 or b ∈ F.
- (c) For k ≥ 3 and m ≥ 0, with R_k = m_{k−3},
  (m_k/q^k)·B_k[m] ≤ Q_k[m] ≤ e_{R_k}. (12.12)
- (d) For k ≥ 1,
  e_{9M_k} ≤ 3M_k·q^{−k}·B_k. (12.13)
- (e) If λ₋ = λ₊ and μ guesses slowly, then for every δ > 0 there are arbitrarily large H with
  B_H ≥ e^{−δH}. (12.14)

*Sampling.* (12.11) is exact for the Palm experiment. B_k[m] is an unweighted sum over phase strings at a 2 under the type law ϖ, and Q_k[m] is its length-weighted form, which is the error under the Palm experiment.

*Proof.* (a) If p is legal, P(p) is a word of a point of Y, so μ[P(p)] > 0 by full support, and each occurrence of P(p) certifies a site with key p; by (12.1), ϖ[p] > 0. Conversely ϖ is carried by types realised along towers inside Y.
(b) (12.11) is (12.1) with j = k and E = [pz], whose types all have k-length L(p). The colours of consecutive runs alternate, so the run expanding the site at offset i of the tile has colour bit z ⊕ (i mod 2). Given (p, i), the least error at a key (2; b) with b ∉ F is min_z P(p, i, z) = q^{−k}d(p), and summing over the L(p) offsets and the keys gives Q_k(F).
(c) The left inequality holds because L(2; b) ≥ m_k. For the right one, the window of radius R_k around the site at offset i lies inside P(p), so it is a function of (p, i). A window predictor is therefore a predictor from (p, i), and free answers only lower the error.
(d) Partition the sites of the k-th derivative row into blocks, each starting at a 2 and running up to the next 2; since 111 does not occur, the blocks are 2, 21 and 211, and their k-tiles have total length at most 3M_k. The marker of a site lies inside the k-tiles of the seven sites centred at it (§9.7, margins), so a window of radius 9M_k around any site s of the terminal row contains the markers of the tile of s and of the two tiles before it. Every certified k-start is an actual k-start, so this window locates the leading 2 of the block of s and gives its key p and the position of s in the block. Guess the more likely next bit at that 2 and transport it to s by alternation over the known lengths. The guess is wrong only when the bit at the leading 2 is the less likely one. By (12.1), summed over the at most 3M_k positions of a block, the error is at most Σ_p 3M_kq^{−k}d(p) = 3M_kq^{−k}B_k.
(e) Otherwise B_H ≤ e^{−δH} for all large H, and (12.13) gives e_{9M_H} ≤ e^{−δH+o(H)}. For large R take H maximal with 9M_H ≤ R. Then R < 9M_{H+1} ≤ 18M_H, so log R = H log q + o(H), and e_R ≤ e_{9M_H} ≤ R^{−δ/log q+o(1)}: μ guesses fast. ∎

**Lemma 12.3 (graphs of the phases along one tile).** Let H ≥ 4, let p = (2; b) be a key of depth H, and for 3 ≤ j ≤ H − 1 let V_j = W_j(2; b₁…b_j) and k = H − j. Let Γ_j(p) be the graph whose vertices are the k-bit phases at the cuts of V_j, both end cuts included (the phase at cut 0 is b_{j+1}…b_H, and the phase at cut i is g_{V_j[0,i)} of it, §0.3), each **marked** by its first bit. It has one edge t → g_at, labelled a, for each distinct pair (t, a) such that some site of V_j with letter a has entering phase t. An edge labelled 2 is a key (2; t) of depth k at a 2 of V_j.
- (a) If Γ_j(p) has at most m edges labelled 2, it has at most 3m + 3 vertices.
- (b) If X has no LR point, in particular if λ₋ = λ₊, then Γ₃(p), …, Γ_{H−1}(p) are pairwise non-isomorphic, by isomorphisms preserving marks and labels.
- (c) The graphs Γ_j(p) with at most 3m + 3 vertices fall into fewer than J(m) isomorphism types.

*Proof.* (a) At most two 1-sites precede the first 2 (no 111). Every later 1-site lies at distance one or two after the preceding 2, and its entering phase is fixed by that 2's phase and the distance. So the cuts carry at most two phases before the first 2, the phases t, g₂t and g₁g₂t for each 2-edge t, and the phase of the final cut. (V_j contains a 2 for j ≥ 2.)
(c) Apply Lemma 9.9 with Ph the vertex set and D_a the set of entering phases of a-sites. The graph is built from the data (9.8), so the number of types with at most 3m + 3 vertices is below 2^{9(3m+3)+1} = J(m).
(b) *Path maps.* Going from V_j to V_{j+1}, the cut at the start of the run expanding a site has the phase of the old cut with its first bit dropped. So the vertex map is t ↦ tail(t), which depends on the phase alone. The edge (iu, a) maps to the path of a edges u → g_{1+i}u → ⋯ → g_{1+i}^a u, all labelled 1 + i, which the children of any site realising the edge realise in V_{j+1}. Since tail(g_a(iu)) = g_{1+i}^a u, images of consecutive edges are consecutive, even when a vertex is realised at several cuts. Every edge flips the mark, so marks alternate along every path, and the label word of the image of a path w is E_{1+i}(labels of w), with i the mark at the start of w: a genuine one-step expansion.
Suppose Γ_j(p) ≅ Γ_{j′}(p) with j < j′, by an isomorphism φ preserving marks and labels. Then σ = φ∘(composed path maps) is a nonerasing substitution on the finite edge set of Γ_j(p) that maps paths to paths, and by induction the labels of σⁿ(e) spell a tile word W_{np₀}(a; c), with p₀ = j′ − j, a the label of e and some bits c.
*Under λ₋ = λ₊.* Let A be the incidence matrix of σ. The largest row sum of Aⁿ is max_e|σⁿ(e)|. It is at least m_{np₀}, since Γ_j(p) has an edge labelled 2, and at most M_{np₀}, since a tile of a 1 is not longer than one of a 2. So the spectral radius of A is lim_n(max_e|σⁿ(e)|)^{1/n} = q^{p₀} by Theorem 11(b), since λ₋ = λ₊ = 3/2. By Perron–Frobenius it is an eigenvalue of a nonnegative integer matrix, hence an algebraic integer; but 3^{p₀}/2^{p₀} is rational and not an integer. No primitivity, extension to infinite rows or invariant measure is needed, and the tile words need not lie in Y.
*Under the weaker hypothesis that X has no LR point.* The images σⁿ(e) are tile words and some edge has label 2. The argument of (iii) ⟹ (iv) in §9.7, from "The labels along each image σⁿ(v) form a tile word" on (growing and bounded letters, a primitive class under a power of σ, covering by images of short words), applies to σ unchanged; two-sided paths were used there only to obtain a vertex of label 2. It produces a minimal LR subshift whose letter projection is LR and lies in X, because its words are factors of tile words: an LR point of X. By Theorem 11(c), λ₋ = λ₊ implies that X has no LR point. ∎

This relaxation applies to Lemma 12.3(b) and to the parts of Theorem 34 that rest only on it. Theorem 35 and (12.14) still use m_k, M_k = q^{k+o(k)}, that is λ₋ = λ₊.

**Theorem 34 (a finite obstruction, and the number of legal phase strings).** Let μ be a Palm-fixed law on Y.
- (a) For H ≥ 4, m ≥ 0 and lists F_k ⊆ {0,1}^k with |F_k| ≤ m,
  Σ_{j=3}^{H−1}(B_H − q^jB_{H−j}(F_{H−j}))₊ ≤ J(m)·B_H, (12.15)
  hence Σ_{j∈I}q^jB_{H−j}(F_{H−j}) ≥ (|I| − J(m))₊·B_H for every I ⊆ {3, …, H − 1}. (12.16)
- (b) If B_H > 0, then for all but at most 2J(m) indices j ∈ {3, …, H − 1}
  B_{H−j}[m] ≥ ½q^{−j}B_H  and  Q_{H−j}[m] ≥ m_{H−j}e_{9M_H}/(6M_H). (12.17)
- (c) B_H > 0 for every H ≥ 1. Let N_k be the number of legal keys (2; b) of depth k and s_k the number of disputed ones. Then N_{k+1} = N_k + s_k; fewer than J(m) heights k ≥ 1 have s_k ≤ m; for 0 < c < 1/27, at most O(n^{27c}) heights k ≤ n have s_k ≤ c·log₂k; and
  N_k ≥ (1/27 − o(1))·k log₂k. (12.18)

By Theorem 33(a), legal and disputed keys do not depend on μ, so (c) is a statement about Y. It counts phase strings and uses no measure.

*Proof.* *Spreading.* Let p = (2; b) be a key of depth H and t a key of depth H − j, and let n_j(p, t) be the number of sites of V_j = W_j(2; b₁…b_j) whose letter and remaining phase (the phase at the site's cut, of length H − j) form t. The next bit at each such site is the extra bit z of the root, flipped by the parity of a known distance. So for each target bit z′ there is a root extension pz giving z′ at that site, and ϖ[pz] ≥ d(p). The events "the j-ancestor of site 0 has type in [pz] and site 0 sits at a given offset" are disjoint over p and the offset, and (12.1) gives each the probability q^{−j}ϖ[pz]. Hence
  d(t) ≥ q^{−j}·Σ_p n_j(p, t)·d(p), (12.19)
the sum running over the keys (2; b) of depth H. In particular, all keys at the sites of the tile of a disputed key are disputed.
(a) For each p let E_p be the set of j ∈ {3, …, H − 1} such that every edge labelled 2 of Γ_j(p) lies in F_{H−j}. Graphs with j ∈ E_p have at most 3m + 3 vertices (Lemma 12.3(a)) and are pairwise non-isomorphic (Lemma 12.3(b)), so |E_p| < J(m) by Lemma 12.3(c). For j ∉ E_p some 2-site of V_j has its remaining phase outside F_{H−j}, so by (12.19) q^jB_{H−j}(F_{H−j}) ≥ Σ_{p: j∉E_p}d(p) = B_H − Σ_{p: j∈E_p}d(p). Summing the deficits over j gives at most Σ_pd(p)|E_p| ≤ J(m)B_H, which is (12.15), and (12.16) follows.
(b) Apply (12.15) with the optimal list at each height. Fewer than 2J(m) indices have a deficit above ½B_H. At the others, B_{H−j}[m] ≥ ½q^{−j}B_H, and (12.12) and (12.13) give Q_{H−j}[m] ≥ (m_{H−j}/q^{H−j})·½q^{−j}B_H ≥ m_{H−j}e_{9M_H}/(6M_H).
(c) The fork set 𝔅 is nonempty (Theorem 29(a)). Take x ∈ 𝔅 and a 2 of Δ^Hx; the chain Δ^Hx, …, Δx, x, shifted to run starts, is a tower inside Y, which gives a legal key (2; b) of depth H, and the two lifts E₀x, E₁x ∈ Y give both of its extensions. So it is disputed, and B_H > 0 by Theorem 33(a). Every legal key has at least one legal extension (every point of Y has a lift in Y), so N_{k+1} = N_k + s_k. Given K, take H ≥ K + 3 and a disputed key p of depth H. By spreading, the edges labelled 2 of Γ_j(p) are disputed keys of depth k = H − j, so a height k ≤ H − 3 with s_k ≤ m gives a graph Γ_{H−k}(p) with at most 3m + 3 vertices. These graphs are pairwise non-isomorphic, so fewer than J(m) heights k ≤ K have s_k ≤ m, and K is arbitrary. For c < 1/27, the heights k ≤ n with s_k ≤ c·log₂k have s_k ≤ ⌊c·log₂n⌋, so there are fewer than J(⌊c log₂n⌋) = O(n^{27c}) of them. Summing s_k > c·log₂k over the other heights k < n gives N_n ≥ (c − o(1))·n log₂n, and letting c ↑ 1/27 gives (12.18). ∎

Before this, the only lower bound was s_k ≥ 1 (the fork; compare b_Y(h) ≥ h + 1 in the proof of Theorem 29(e)).

**Theorem 35 (slow guessing survives exception lists).** Let μ be a Palm-fixed law on Y that guesses slowly. For each c with 0 < c < 1/27 there are H_i → ∞, ε_i ↓ 0 and sets G_i ⊆ {3, …, H_i} with |G_i|/H_i → 1 such that

  Q_k[⌊c·log₂k⌋] ≥ e^{−ε_ik} for every k ∈ G_i. (12.20)

The same holds with any list budget f(k) ≥ 0 in place of ⌊c·log₂k⌋, provided 2^{27f(k)} = o(k).

In words: give a predictor the exact ancestor key at height k, the offset of the sampled site in its tile, and the correct answer free on every tile of a 1 and on the most helpful ⌊c·log₂k⌋ phase strings at a 2, chosen separately at each height. Its error is still not exponentially small at most heights up to H_i. The sequence H_i may depend on μ. (12.20) holds at a fraction tending to 1 of the heights in [3, H_i]; it does not say that the good heights have natural density one.

*What is new in (12.20).* With an empty list, (12.20) follows from Theorem 33 alone: (12.12), (12.13) and monotonicity of e_R give Q_k[0] ≥ (m_k/q^k)B_k ≥ m_ke_{9M_k}/(3M_k) ≥ (m_k/(3M_k))·e_{9M_H} for every k ≤ H. The content of Theorem 35 is the list budget. A window predictor cannot be given free answers on a list, so (12.13) has no form relative to a list, and the graph count of Lemma 12.3 is needed instead.

*Sampling.* Q_k is the error of the Palm experiment at height k, with the extra information described above (Theorem 33(b)).

*Proof.* Fix θ with 27c < θ < 1. Since μ guesses slowly, there are R → ∞ with −log e_R = o(log R). For each such R take H maximal with 9M_H ≤ R; then R < 18M_H, and e_{9M_H} ≥ e_R ≥ e^{−o(H)}. Put s = ⌊H^θ⌋ and m = ⌊c·log₂H⌋. Split {1, …, H} into consecutive blocks of s heights and use the right end n of each block as the root height. By (12.13) and monotonicity, B_n ≥ q^ne_{9M_H}/(3M_n) > 0. In each block discard its last three heights and the at most 2J(m) exceptional heights of (12.17) at the root n. Over all blocks this discards O((1 + H/s)(3 + J(m))) = O(H^{1−θ+27c}) = o(H) heights. At every remaining height k ≥ 3, (12.17) gives

  Q_k[⌊c·log₂k⌋] ≥ Q_k[m] ≥ m_ke_{9M_H}/(6M_n), (12.21)

with n − k between 3 and s. Put D_H = max_{i≤H}max{|log(m_i/q^i)|, |log(M_i/q^i)|}; λ₋ = λ₊ gives D_H = o(H), even when M_i/m_i is unbounded. The negative logarithm of the right side of (12.21) is at most a_H = log 6 − log e_{9M_H} + s·log q + 2D_H = o(H). Discard also the heights k < √(H·a_H), which costs o(H); at the remaining heights a_H/k ≤ √(a_H/H) → 0. Passing to a subsequence of the values of H gives (12.20). For a budget f, put m = max_{3≤k≤H}f(k); then J(m) = o(H), and s = ⌈√(H·J(m))⌉ makes both s/H and J(m)/s tend to 0. ∎

*Remark 12.2 (width, not depth).* Theorems 34 and 35 constrain the disputes at one height: many disputed phase strings, and a minority mass not carried by any short list. They say nothing about disputes at two consecutive heights along one ancestral line. A type tree whose disputed phase strings at each height lie on different lines, with forced steps between them, meets all the counting constraints above. So Theorem 35 does not exclude a residue with a slowly guessing law.

*Remark 12.3 (a finite model; not used anywhere).* The write-up behind §12.3 also builds, for r ≥ 1 and h = 2r + 2, a finite union of periodic orbits in the full shift {1, 2}^ℤ from an Euler circuit of the graph of the two crossings on h-bit phases, with a single seed 21122 per period. Its retained levels r + 1, …, h have mean exactly 3/2 and least periods proved by counting runs. One fixed word u_h is omitted on every retained level; its derivative v_h occurs on exactly one parent orbit and forces the colour there, and every other parent orbit is a fork. It carries a law μ_h with ‖Δ̂μ_h − μ_h‖_TV = 1/(r + 2), whole-parent error exactly ½ − 2^{−h}/(r + 2), and e_R(μ_h) = ½ for 2R + 1 ≤ r + 1. The models lie outside X and have endpoints, and the omitted word moves with h: every fixed smooth word has positive frequency in all late models, so the limiting law is a full-support Palm-fixed law on X. Its referee checked the case h = 4 by exact computation. The least-period argument closes, for this variant, the gap recorded in Remark 11.3(b).

### 12.4 Where 1 and 2 enter (version 5)

No 111 gives the growing margins behind the uniqueness of histories, the padded markers and their margins, the blocks 2, 21 and 211 of (12.13), and the bound 3m + 3 in Lemma 12.3(a). Runs of length at most 2 give at most two children per site, which bounds K₀ in Proposition 12.2. The odd sum 1 + 2 = 3, through the non-integer mean 3/2, gives the integrality contradiction in Lemma 12.3(b); through Lemma 11.3 it also gives the free and the singular steps of a periodic cycle used in Theorems 31 and 32(b). Reflection commutes with Δ over any alphabet, but the free/non-free split that Theorem 31 contradicts exists only because of that integrality step. The prefix-tree count of Lemma 9.9 uses only that the crossings are automorphisms of the binary tree. Over {1, 3}: the mean 2 is an integer, so Lemma 12.3(b) has nothing to contradict; every crossing is a power of C (Lemma 11.1), so all phase bits flip together; and Henry's cycle (Remark 9.1) has an empty fork set, so it has no disputed key and no free member.

---

## 13. Addendum: the central point and transitivity of residues, version 6

*[Added in version 6 and refereed separately.]* This section adds two groups of results. §13.1 proves that the orbit closure A_K of the centred Kolakoski point is the whole hull if and only if Dekking's conjecture holds (Theorem 36). This closes the caveat at the end of the proof of Theorem 27: condition (c) of that theorem at z_K is equivalent to Dekking's conjecture (Corollary 13.1), and no closure of L(K) under reversal is assumed. A one-ray form (Theorem 36(b)) and an exact reachability form of N (Theorem 37) are also given. §13.2 treats residues, the proper subshifts Y with ΔY = Y that are minimal among closed shift- and Δ-invariant sets. Such a Y is spatially transitive if and only if Y and ΔY share arbitrarily long words, if and only if their common marker depth is infinite (Theorems 38 and 40). Whether every residue is spatially transitive reduces to a worst-case test on single towers of expansions of a 2 (Theorem 39). None of these results proves N, Dekking's conjecture, or the spatial transitivity of a residue.

**Status of version 6 (§13).** *[Added in version 6.]* Theorem 36, Corollary 13.1 and Theorem 37 come from a review of the program, refereed blind once (the review's deductions; the referee wrote out the proofs, which we follow). Theorems 38 and 39 come from one write-up on the residue, and Theorem 40 from a second, each refereed blind once in the parts used here. No step of a stated result was found wrong, and no gap was found in them. Repairs applied: in Theorem 37, the credit (N ⟹ (Reach) is the marker step of Lemma 10.4 and of the proof of Theorem 9(iii); the new content is (Reach) ⟹ N and the joint statement); in Theorem 39, the wording (the statement includes the vacuous case in which N holds and no residue exists, and equal rates are needed only to identify a residue with W_N of Theorem 28). Notation was renamed to avoid clashes with earlier sections (m_Y, H(Y), Q(p), (Reach)). Omitted: the review's other deductions (on bounded distortion and uniform balance under N, on the decoder and entropy bounds of its later sections, and on rays with bounded ranks), which use inputs not proved in this note; and from the write-ups on the residue, everything except the statements below, in particular a gap theorem for a finite graph of loops, a formulation by circular words, and the results conditional on equal rates. Small additions of ours, each one line, are marked "not in the refereed version". The sampling law is stated where one appears. All statements of §13 are topological or worst-case, and none uses a probability.

**Prior art for §13.** z_K is the classical two-sided fixed point built from K (§10.3, prior art). We found no treatment of residues, or of their spatial transitivity, in the literature notes we keep; for version 6 no systematic external search was run.

### 13.0 Notation

- z_K, A_K = O(z_K), R(d), rays, transitions, 𝒪_t(r), "t hits d for r", roots and markers are as in §§10.0–10.3. X_K is as in §0.1, and T, O(·) and the topology on subshifts as in §0.4.
- A **double type** is a letter 2 with an infinite phase string b = b₁b₂… (§0.3); its descendants in generation j ≥ 0 are the letters of the tile word W_j(2; b₁…b_j), and the letter at position p of this word has the phase g_{W_j(2; b₁…b_j)[0,p)}(b_{j+1}b_{j+2}…) (§0.3, phases along lifts). A **double cylinder** of depth k is the set of double types whose phase begins with a fixed w ∈ {0, 1}^k; it is reached at generation j if some descendant in generation j is a letter 2 whose phase begins with w. Generation 0 (the type itself) is allowed.
- A **residue** is a nonempty subshift Y ⊊ X with ΔY = Y that is (S, Δ)-minimal (§11.3): no nonempty closed shift-invariant Y′ ⊊ Y has ΔY′ ⊆ Y′. If N fails, a residue exists (proof of Theorem 28, existence and (i)); under N there is none. Under λ₋ = λ₊ a residue has the properties W_N of Theorem 28.
- A subshift is **spatially transitive** if it has a dense S-orbit. For a residue Y and h ≥ 1 put

  m_Y(h) = sup{|w| : x ∈ Y, w ∈ L(x) ∩ L(Δ^h x)}. (13.1)

  The two occurrences of w may be at arbitrary positions, with no alignment, and the point and both positions may change with the length.

### 13.1 The central point

**Theorem 36 (the central point).** *[Added in version 6 and refereed separately.]*
- (a) A_K = X if and only if Dekking's conjecture holds.
- (b) *One-ray form.* Dekking's conjecture holds if and only if, for every d, there is t such that some member of 𝒪_t(1^∞) begins with 1^d 2 (that is, t hits d for 1^∞).

*Remark.* *[Not in the refereed version; one line.]* In (b) "for every d" and "for unbounded d" are the same: if a member of 𝒪_t(r) begins with 1^d 2, its image under σ lies in 𝒪_{t+1}(r) and begins with 1^{d−1}2.

**Corollary 13.1 (closing the caveat after Theorem 27).** *[Added in version 6 and refereed separately.]* Condition (c) of Theorem 27 at z_K, that is ∪_{n≥0} L(Δⁿz_K) = L(X), holds if and only if Dekking's conjecture holds.

*Proof.* Δz_K = z_K (Lemma 10.3(a)), so ∪_n L(Δⁿz_K) = L(z_K), and L(z_K) = L(X) if and only if A_K = X. Apply Theorem 36(a). ∎

So the parenthetical remark at the end of the proof of Theorem 27 is answered: the equivalence holds, and its proof does not need L(z_K) ⊆ L(K) in advance (under Dekking's conjecture this inclusion follows, since then X_K = X by the proof below).

*Proof of Theorem 36(a).* The forward direction is immediate from z_K[0, ∞) = K (Lemma 10.3(a)): Dekking's conjecture gives L(X) = L(K) ⊆ L(z_K), so A_K = X.

Conversely, assume A_K = X.

*Shifts approaching C z_K.* Then C z_K ∈ A_K, so there are integers n_i with S^{n_i} z_K → C z_K. If the n_i had a bounded subsequence, then S^n z_K = C z_K for one n. If n = 0, this says z_K = C z_K, which is impossible. If n ≠ 0, then S^{2n} z_K = S^n C z_K = C S^n z_K = z_K, and X has no periodic point (Lemma 9.3(a)). So |n_i| → ∞, and a subsequence keeps one sign.

*Reflection.* z_K[−j] = z_K[j] for all j (Lemma 10.3(a)), so C z_K is symmetric too. Hence z_K agrees with C z_K around −n on [−R, R] if and only if it does around n. We may therefore take n_i → +∞. For n_i > R the window [n_i − R, n_i + R] lies in [0, ∞), where z_K agrees with K. So every window of C z_K occurs in K, that is, C z_K ∈ X_K.

*Conclusion.* Δ(C z_K) = Δ z_K = z_K (letter exchange does not change run lengths) and ΔX_K ⊆ X_K (§0.1) give z_K ∈ X_K. X_K is closed and shift-invariant, so A_K ⊆ X_K. If A_K = X, then X_K = X and L(X) = L(X_K) ⊆ L(K) (§0.1): Dekking's conjecture holds. No closure of L(K) under reversal is assumed. ∎

The argument would fail if the approach to C z_K needed windows crossing the centre; it does not, since n_i > R eventually. It gives no estimate for the shift needed to approach C z_K.

*Proof of Theorem 36(b).* The cut of z_K before position 0 is a transition (letters 2, 1; the block 2212 sits on [−2, 1], Lemma 10.3(a)). Since Δz_K = z_K and E₀ z_K = z_K, the constant sequence x_t = z_K is a chain of lifts, and in it the ray of this cut is 1^∞.

*Sufficiency.* If t hits d for 1^∞, then in the constant chain x_t = z_K some transition of row t has a ray beginning with 1^d 2 (§10.1: every member of 𝒪_t(r) is the ray of a transition in row t of any chain of lifts realising r at a transition of row 0). By Lemma 10.3(b), d rows later, that is in z_K itself, the row contains the block of C z_K of radius R(d). If this holds for unbounded d, then C z_K ∈ A_K, and Lemma 10.3(c) gives A_K = X. Theorem 36(a) gives Dekking's conjecture.

*Necessity.* The run left of the centre is z_K[−2, −1] = 22, of length z_K[−1] = 2 and colour 2. In the constant chain this 22 is emitted by the double of the central transition, whose ray 1^∞ has r₀ = r₁, so its right-hand 2 is the root of Lemma 10.2(b), and the root's descendants in row s (again z_K) fill an interval [−N_s, 0) with N_s → ∞ (Lemma 9.2). Fix d and let U_d be the marker for the prefix 1^d 2, enlarged as in §10.2 and in the proof of Theorem 9. The reversal of a smooth word is smooth, so under Dekking's conjecture the reversed marker occurs in K. Since z_K[−j] = z_K[j], the marker then occurs at a fixed place in z_K(−∞, 0). *[Not in the refereed version; one line: to place the occurrence strictly left of 0, apply Dekking's conjecture to a smooth word a·rev(U_d), a ∈ {1, 2}, so that rev(U_d) occurs in K = z_K[0, ∞) starting at a position ≥ 1.]* For s large this fixed occurrence lies inside the root's interval of row s, and, as in the proof of Theorem 9, it certifies a transition of row s − d whose ray begins with 1^d 2 and lies in 𝒪_{s−d}(1^∞) (Lemma 10.2(b)): s − d hits d for 1^∞. ∎

**Theorem 37 (N as reachability).** *[Added in version 6 and refereed separately.]* N holds if and only if

  (Reach) every double type reaches every double cylinder of finite depth at some generation j ≥ 0.

Moreover, under N, for each double cylinder there is H₀ such that every double type reaches it at a generation j ≤ H₀; the bound is uniform over all double types, including phase strings that never occur in K.

*Proof.* *N ⟹ (Reach), with the uniform bound.* Assume N, and fix a double cylinder of depth k, given by w ∈ {0, 1}^k. Realise the key (2; w) at a cut of a chain of lifts in X, and let U be a factor of the row k levels later that contains the complete descendant interval W_k(2; w) of that letter 2, with a collar long enough to decode the k derivatives below it, as for the markers of §10.2 and §9.7; such a padded marker certifies a source 2 with phase beginning w, and its entire descendant interval is contained in U. Enlarge U so that it is longer than every tile W_j(2; ·) with j < k. By Lemma 10.4 there is H₀ such that U is a factor of W_j(2; b) for some j ≤ H₀, for every b; by the choice of length, j ≥ k. Decoding k derivatives inside W_j(2; b) lands in W_{j−k}(2; b), whose positions are the descendants of the root in generation j − k. So the certified 2 is a descendant, of generation j − k ≤ H₀, with phase beginning w. The bound is uniform over all double types. (This is the marker step of Lemma 10.4 and of the proof of Theorem 9(iii).)

*(Reach) ⟹ N.* Suppose Y ≠ X is a nonempty subshift with ΔY ⊆ Y. Then Y* = ∩_n ΔⁿY is nonempty and proper, and ΔY* = Y* by compactness (as in the proof of Theorem 9(iii)). Take a letter 2 in a point of Y* and lift it for ever inside Y* (ΔY* = Y*, Lemma 0.1); this gives a double type b with W_j(2; b₁…b_j) ∈ L(Y*) for every j. By (Reach), for every key (2; w) of depth k some descendant of this double type in some generation j is a 2 with phase beginning w, so W_k(2; w) is a factor of W_{j+k}(2; b₁…b_{j+k}) and lies in L(Y*). So every tile W_h(2; w) lies in L(Y*), and Corollary 0.4(b) gives Y* = X, a contradiction. ∎

### 13.2 Transitivity of residues

**Theorem 38 (an exact test on two rows).** *[Added in version 6 and refereed separately.]* Let Y be a residue and h ≥ 1. The following are equivalent.
- (i) m_Y(h) = ∞.
- (ii) Some spatially transitive Z ⊆ Y has T^h Z = Z.
- (iii) Y is a disjoint union of p relatively clopen spatially transitive subshifts, permuted in one cycle by T, with p | h.

In particular,

  Y is spatially transitive ⟺ m_Y(1) = ∞. (13.2)

Such a cycle, when it exists, is unique, and the lags h ≥ 1 with m_Y(h) = ∞ are exactly the multiples of p, or there are none. The test is unchanged if matches of w ∈ L(x) with words of C·Δ^h x are allowed as well.

*Proof.* In Y × Y consider the closed relation

  R_h = closure of {(a, b) : O(b) = T^h O(a)}.

*R_h has a diagonal point if m_Y(h) = ∞.* R_h is preserved by applying Δ to both coordinates, because O(Δb) = T^{h+1}O(a) = T^h O(Δa), and by arbitrary separate shifts of the two coordinates, since O is shift-invariant. Take x_n ∈ Y and words w_n with |w_n| → ∞ occurring in x_n and in Δ^h x_n. Recentre x_n at the first occurrence and Δ^h x_n at the second; the pair lies in R_h, and its two coordinates agree on windows of growing radius around 0. A limit point gives a diagonal point (z, z) ∈ R_h. Therefore the set of z with (z, z) ∈ R_h is nonempty, closed, shift-invariant and forward Δ-invariant, so it is all of Y by (S, Δ)-minimality.

*(i) ⟹ (ii).* The map O has a dense G_δ set of continuity points. For every finite word w the set U_w = {y ∈ Y : w occurs in y} is open. Remove the boundaries of all these countably many sets; each is closed and nowhere dense, so what remains is a dense G_δ (Baire). At a remaining z every finite list of membership bits "w ∈ L(y)" is locally constant, so O is continuous at z (§0.4: the topology on subshifts is that of agreement of finite languages). At such a z take pairs (a_n, b_n) with O(b_n) = T^h O(a_n) tending to (z, z). Continuity of O at z and continuity of T give T^h O(z) = O(z). So Z = O(z) satisfies (ii). (The closure in R_h matters: O is not continuous everywhere in general.)

*(ii) ⟹ (iii).* Let Z = O(z) and let p be the least period of Z under T. *[Not in the refereed version; one line: p | h, since if h = ap + c with 0 ≤ c < p, then T^c Z = T^c T^{ap} Z = T^h Z = Z, so c = 0.]* The distinct images Z_i = T^i Z, 0 ≤ i < p, are spatially transitive by the orbit identity T^i O(z) = O(Δ^i z). Their union is closed, shift-invariant and mapped onto itself by T, so it is Y by (S, Δ)-minimality. They are incomparable, since iterating an inclusion around a finite cycle forces equality (T preserves inclusion). The union of their pairwise intersections is closed and shift-invariant, and it is forward invariant because T(A ∩ B) ⊆ TA ∩ TB and T permutes the cycle. If it were nonempty it would be Y; but it misses each dense generator Δ^i z of Z_i, since a dense generator of Z_i in Z_j would give Z_i ⊆ Z_j. So it is empty, the Z_i are pairwise disjoint, and, being finitely many closed sets covering Y, they are relatively clopen.

*(iii) ⟹ (i).* A dense generator g of a member Z_i has the same language as its h-th derivative, since Δ^h g generates T^h Z_i = Z_i (p | h). So m_Y(h) = ∞.

*(13.2).* For h = 1, (iii) forces p = 1, so Y = Z₀ is spatially transitive. Conversely, if Y is spatially transitive, Z = Y satisfies (ii) with h = 1, since TY = Y.

*Uniqueness.* A dense generator of a member of one cycle belongs to some member of the other, giving containment in both directions and then equality by incomparability. So the positive lags with unbounded matches are exactly the multiples of p, or there are none. *Complemented matches.* Taking one finite derivative of a complemented match drops the complement (letter exchange does not change run lengths) and retains unbounded length, so allowing matches with C·Δ^h x does not change whether the supremum is infinite. ∎

**Theorem 39 (a worst-case test on single towers).** *[Added in version 6 and refereed separately.]* Every residue is spatially transitive if and only if, for each n, there is H such that every H-fold expansion of one letter 2 has two adjacent stages W_j, W_{j+1} (0 ≤ j < H) that share at least one word of length n. The shared word may depend on the tower.

The statement includes the vacuous case: if N holds, there is no residue and the left side holds. A failure of the test produces a residue that is not spatially transitive. Under λ₋ = λ₊ such a residue is a W_N (Theorem 28); equal rates are needed only for this identification. The test is a worst-case statement over towers; no search or numerical assertion is involved.

*Proof.* *The test implies transitivity.* We show that a residue that is not spatially transitive makes the test fail. If some residue Y is not spatially transitive, then m_Y(1) < ∞ by (13.2), and for n > m_Y(1) it supplies avoiding towers of every height: lift a row of Y through a letter 2 inside Y (ΔY = Y, Lemma 0.1). The stages W_j, W_{j+1} of the expansion are factors of rows y_j and y_{j+1} = a lift of y_j, so a word of length n shared by them would lie in L(y_{j+1}) ∩ L(Δy_{j+1}), contrary to n > m_Y(1). So the test fails at n.

*Transitivity implies the test.* Conversely, suppose the test fails at some n; we produce a residue that is not spatially transitive. For every H there is an H-fold expansion of a 2 with no two adjacent stages sharing an n-word, and this property of a phase string depends only on a finite prefix; König's lemma gives an infinite phase string b with no two adjacent stages W_j(2; b₁…b_j), W_{j+1}(2; b₁…b_{j+1}) sharing an n-word. Realise it in X by lifting any row through a 2 with first-child colours b (Lemma 0.1). At a sufficiently late stage choose an interior site of the tile with at least three letters on either side, and follow its first child for ever. Both margins grow to infinity, since every three letters include a 2 (no 111). A limit y of the late rows, pointed at the followed site, has the property that no word of length n occurs in both Δ^i y and Δ^{i+1} y, for every i ≥ 0: a violation at fixed positions and ages would persist in the approximating tiles, by finite parsing and the growing margins. The set of such y is closed (each condition "w occurs in both" is open), shift-invariant and forward Δ-invariant. It is proper, because the Δ-fixed point z_K (Lemma 10.3(a)) has matches of all lengths. Take an (S, Δ)-minimal subsystem M of it (Zorn's lemma, as in the proof of Theorem 28); ΔM = M by minimality. M is a residue with m_M(1) < n, so it is not spatially transitive by (13.2). Under equal rates Theorem 28 applies to it. ∎

*Remark 13.2 (the test up to length 300; computer-assisted).* *[Added in version 6.4.]* For n ≥ 1 let H(n) be the largest H such that some H-fold expansion of a 2 has no two adjacent stages W_j, W_{j+1} (0 ≤ j < H) with a common word of length n, and H(n) = ∞ if there is no largest one. The test of Theorem 39 says that H(n) < ∞ for every n. An exhaustive search over all colours gives H(n) for n ≤ 300 (`code/adjacent_rows.cpp`, exact; Appendix G). For H ≥ 13 the least n with H(n) = H is

  H: 13 14 15 16 17 18 19 20 21 22 23 24 25
  n: 22 27 33 42 52 63 70 94 104 137 153 198 234

and H(300) = 25. So *every 26-fold expansion of a 2 has two adjacent stages W_j, W_{j+1}, 0 ≤ j ≤ 25, with a common word of length 300.*

(a) *For every x ∈ X there is an i with 0 ≤ i ≤ 25 such that Δ^i x and Δ^{i+1}x have a common word of length 300.* Proof: Δ²⁶x contains a 2. Follow it down to x. Its stage W_j is a factor of Δ^{26−j}x, so the two stages found above are factors of Δ^{26−j}x and Δ^{25−j}x. ∎

(b) *Let Y ⊆ X be a subshift with ΔY = Y. Then some x ∈ Y and its derivative Δx have a common word of length 300*, by (a), since all Δ^i x lie in Y. So m_Y(1) ≥ 300 for every residue Y, transitive or not.

These are worst-case statements, over all expansions and all points. They do not decide the test: for that, H(n) < ∞ is needed for every n, and we know no argument that leads from one n to larger ones. A common word of W_j and W_{j+1}, of length at least 3, gives an expanded and longer common word of W_{j+1} and W_{j+2} if its two occurrences get the same first colour. If they get different colours, the two expansions are complements of each other. Shorter words can still be common to them: the expansions 1221121221 and 2112212112 of 1221121 share 1221. But nothing we know controls their length.

**Markers of phases.** Follow a cut upwards in expansion order: it goes to the cut between the images of its left and right letters, hence to a transition, and its next bit is the colour of the run to the right of that transition, encoded by 0 for 1 and 1 for 2. Repeating this k times gives the k-bit **phase** p of the source cut, ordered from source to terminal; it is the phase at the cut of §0.3. There is an exact marker Q(p) for this phase in the terminal row. Start with the empty word placed at the cut. At each lift, expand the word already retained and adjoin one letter on each side, the immediate neighbours from the two exterior runs. For the first lift this gives the two distinct letters at the transition. The indicated cut stays marked in the interior. If there are a letters of the current marker before that cut, the colour of its first run is the next bit flipped a times. So the construction uses only p. For u nonempty the operation on the retained word is

  P_e(u) = [letter opposite to the first run] · E(u) · [letter opposite to the last run],  |P_e(u)| = 2 + Σ_{a in u} a, (13.3)

where e specifies the colour of the first run of the expansion E(u) of u; for the empty seed the length is 2. Conversely, the two outer singleton runs of an occurrence of Q(p) can be discarded at each differentiation, and the complete inner runs read the preceding word, ending with a transition that specifies the original cut. This recovers p at every occurrence, even when one of the two outer singleton pads is part of a double outside the marker (all runs of E(u) are complete in the ambient row, because both pads are opposite). No collar beyond the displayed marker is needed. Let l(j) and L(j) be the least and the largest length of Q(p) over all j-bit phases p.

For two rows u, v let h(u, v) be the largest k for which some Q(p) with |p| = k occurs in both (∞ allowed). Every smaller height also works, by taking the last bits at the transported cut. For subshifts Z, W define h(Z, W) in the same way on their languages. For a residue Y put

  H(Y) = sup_{x ∈ Y} h(x, Δx). (13.4)

**Theorem 40 (common marker depth).** *[Added in version 6 and refereed separately.]* Let Y be a residue.
- (a) H(Y) < ∞ if and only if m_Y(1) < ∞, and then

  l(H(Y)) ≤ m_Y(1) ≤ L(H(Y) + 1). (13.5)

  Consequently Y is spatially transitive if and only if H(Y) = ∞.
- (b) If TZ′ = Z and TW′ = W, then

  h(Z′, W′) ≤ 1 + h(Z, W), (13.6)

  with equality if CZ′ = Z′ or CW′ = W′. If W′ ⊆ Y is spatially transitive and TW′ = Z′, then h(Z′, W′) ≤ H(Y).

*Proof.* (a) *Lower bound.* If H(Y) is finite it is a supremum of integers, so it is attained: some x ∈ Y and some Q(p) with |p| = H(Y) occur in both x and Δx. So m_Y(1) ≥ |Q(p)| ≥ l(H(Y)).

*Upper bound.* Take an actual common word w of x and Δx. Read w as a list of runs. Retain all complete interior runs and any exterior run of length two, and drop exterior singleton runs; if w is a single run, drop it if it is single and retain it if it is double. This is Dekking's finite derivative D(w) (§0.1), and it gives a common word of the two parents, Δx and Δ²x. Iteration terminates, since a word all of whose runs are singletons loses its ends. The last nonempty word, the seed, has D(seed) = ε, so the seed is one of 1, 2, 12, 21: one letter or a transition. Reversing the reduction, at each step the common word is contained in the padded expansion of its nonempty derivative, with the actual orientation agreed in the two rows (the decomposition w = α·E_γ(D(w))·β is a property of the word, so the offset is the same in both rows), and the retained first letter has the same colour in both copies even when an outer singleton was dropped. If the reduction takes r reverse steps from the seed, the cut before the first retained letter of the seed has r common phase bits, since its descendant offset in every subsequent word is fixed by the deletions; so r ≤ H(Y). A one-letter seed embeds in a transition, and padding the successive images preserves the embedding by choosing the appropriate colour at the new start; an endpoint that becomes interior still has the required opposite neighbour. The resulting padded word is a marker of generation r + 1 ≤ H(Y) + 1 containing w. The largest marker length increases with the generation, so |w| ≤ L(H(Y) + 1). This proves (13.5).

*H(Y) = ∞ ⟹ m_Y(1) = ∞.* Padding adds at least two letters per lift (13.3), so l(j) → ∞ and unbounded H gives unbounded matches. With (13.5) this proves that H(Y) < ∞ if and only if m_Y(1) < ∞, and the last sentence of (a) follows from (13.2).

(b) Differentiating a common marker Q(p) drops its last bit, which gives (13.6). If CZ′ = Z′ or CW′ = W′, lift a maximising common marker, choosing the colour of the free side to agree with the colour on the other side; the expanded and padded copy is a marker one level higher (this also works at height zero), which gives equality. If W′ is spatially transitive and TW′ = Z′, any marker shared by Z′ and W′ occurs in a single dense generator of W′, and Δ of that generator generates Z′, so it occurs in the generator and in its derivative; hence h(Z′, W′) ≤ H(Y) whenever W′ ⊆ Y. ∎

### 13.3 Where 1 and 2 enter (version 6)

No 111 gives the growing margins in the proof of Theorem 39 and, through Lemma 9.2, the growing root interval in Theorem 36(b). Runs of length at most 2 make Dekking's finite derivative the reduction used in Theorem 40, with seeds 1, 2, 12 and 21, and give the padding length 2 + Σu in (13.3). The central block 2212 of z_K (Lemma 10.3) supplies the transition with ray 1^∞ in Theorem 36(b).

---

## Appendix A. Where the integers 1 and 2 enter

The run bound gives the distance-two endpoint move (§2.1), the one- or two-letter runs read by the pullback (§7.1), the four-letter margins (§7.3) and the singleton pads that make U_h read back exactly (§5.2). The invertible map (d₁, d₂) ↦ (d₁ + d₂, d₁) of (0.1) drives q ≤ ½ (§3 (iii)), key forcing and Proposition 2.2. Over {1, 3} the corresponding map is (d₁ + d₂, d₁ + d₂), which is not invertible, and there alternative II holds (Prior art).

In §9 *(version 2)*: the growth estimate (Lemma 9.2) uses that v_i differs from 1 by a zero-one indicator and that equal adjacent pairs cancel; the projection count (Lemma 9.6) and the substitution of §9.7 use that a site has at most two children; the markers of §9.7 and Lemma 9.8 use that only an exterior singleton run can be incomplete; Theorem 5(b) uses q ≤ ½, hence the invertible map (0.1); and Proposition 9.2 and the bias in Theorem 7 use that complementary runs have total length 3 and that the balanced mean 3/2 is not an integer. Over {1, 3} the balanced mean is the integer 2 and this obstruction disappears (Remark 9.1).

## Appendix B. Computation: avoidance pullbacks of short words

*[Not in the refereed version as a claim: the referee of Theorems 1–3 ran this scan, with an extra graph-minimisation step, and reported it as uncertified; it is rerun here without minimisation. No theorem above depends on it.]*

`code/avoidance_scan.py` applies the procedure of §7.1 without tags: G₀ is the automaton of words omitting u anywhere, and G_{r+1} = trim B(G_r). For every smooth word u of length at most 26 (3,810 words) and for the markers U₀, …, U₈ (|U₈| = 129), the graph becomes empty; the largest number of steps is 18 for words of length ≤ 26 and 24 for U₈, and the largest graph has 7,592 and 338,544 vertices respectively (`expected/avoidance_scan.expected`). By the argument of §7.2 (which does not use the tags), emptiness means that every long enough smooth word contains u, hence every point of X contains u. So, *[not in the refereed version]*, **every subshift of X contains every smooth word of length at most 26, and the markers U₀, …, U₈**; in particular d(U_h) = 1 for h ≤ 8. For the words, a certified form up to length 38 is in [word-frequencies](../../density/word-frequencies/NOTE.md), Corollary 1. A proper subshift Y with ΔY ⊆ Y, or a stationary law on proper subshifts, would have to omit only longer words. This says nothing about the limit h → ∞, which is all that Theorem 2 sees. The referee's scan also found the tagged version (u at all four tags) empty for all smooth words of length ≤ 17; that would extend Theorem 3 to every path and M ≤ 8, but it is not rerun here and we make no claim.

## Appendix C. Computation: phase-visit counts

*[Version 2. The program and its outputs come from the write-up of Theorem 6; its referee reran it, matched the stored output byte for byte, and confirmed the values of F_n(2ⁿ) below with an independent program. No theorem depends on it.]*

`code/dnr2.cpp` enumerates all smooth words W of length R (34, 142, 782, 4302, 27706 and 176138 words for R = 8, 16, …, 256) and all entering phases y ∈ {0,1}ⁿ, and computes the quantity F_n(R) of Theorem 4 (the largest number of visits to one phase among the R + 1 cut phases g_{W[0,p)}y; F_n is nondecreasing in R because smooth words extend to the right, so length exactly R suffices). It also prints the least number D_n(R) of distinct phases at the R departure cuts, and a witness for each value.

  n:         3   4   5   6   7   8
  F_n(2ⁿ):   3   3   4   5   7   9
  2^{n/2}:  2.8  4  5.7   8  11.3  16

So F_n(2ⁿ) = 3, 4, 5, 7, 9 for n = 4, …, 8 (and F₃(8) = 3).

`check.sh` reruns n = 3, …, 7 (about two seconds; `expected/phase_visits.expected`); `check.sh --full` adds n = 8 (about a minute on four cores; `expected/phase_visits_n8.expected`). The values lie below 2^{n/2}, but the o(n) term in Theorem 4 is ineffective, so no finite computation bears on its hypothesis; the table is test data.

## Appendix D. Computation: rays and towers

*[Version 3. The programs consolidate the referees' exact checks of §10; no theorem depends on them.]*

`code/rays_and_towers.py` (standard-library Python, deterministic, about twenty-five seconds) checks: formula (10.1) on 3000 random towers of height 9 (0 mismatches); the reflection formula ρ(iu) = i·C·g_i²(u) against the reflected towers for every orientation ray of length at most 12; the first-return recursion (10.10) and L_n(ρv) = L_n(v) on 300 random rays, and, over all rays, the values

  n:      1  2  3  4  5   6   7   8   9   10   11   12   13   14   15    16
  ℓ₋(n):  2  2  3  4  5   7  10  14  21   31   45   66   99  148  221   331
  ℓ₊(n):  2  4  6  9 14  22  33  50  77  116  174  263  396  594  891  1338

with fair mean exactly 2(3/2)^{n−1}; and Theorem 16(b) (the ρ-symmetry of (10.9) and the cylinder form of stationarity in §10.9) as exact rational identities for every word of length at most 10. `check.sh` compares the output with `expected/rays_and_towers.expected`.

`code/near_symmetry.py` (standard-library Python, deterministic, about one second) checks the prefix formulas (10.14) and the invariance of the fifth letter on all prefixes of length 8; on all rays of length 16, the class of every state, the costs and target types of its two edges (Table 10.1), the restriction (10.15) and the lower bounds of Table 10.2 (edges not determined by 16 letters are skipped; all nine classes occur); the three reflection pairings used in the proof of Theorem 20; and, in floating point, the numerical constants of Theorem 18 and the identity behind (10.19). The tables are proved by hand in §10.10; the program confirms them. `check.sh` compares the output with `expected/near_symmetry.expected`.

## Appendix E. Computation: dimension identities, crossing parity and finite orbits

*[Version 4. `code/orbitbound.c` is the program behind the first proof of Theorem 26(d), with the bound 25, rerun by its referee; the program behind the bound 1267 is described in Appendix G; the two Python programs consolidate the referees' exact checks of §11. Theorem 26(d) and Remark 11.2(d) are the only statements of §11 that depend on a computation in this folder; their bound 4096 depends on the computation behind Lemma 2(c) of [parity-columns], which is in that folder and is not rerun here; Theorem 23, the upper bound of Theorem 24(b) and Theorem 24(d) depend on the external computation behind Input (11.0), which is not rerun here (see [DB]).]*

`code/dimension_checks.py` (standard-library Python, deterministic, about one second) checks, in exact rational arithmetic: the tower lengths L_{j+1}(u) by direct run-length expansion against the recursion (10.10), their ρ-invariance and Σ_{|u|=j}L_{j+1}(u) = 2·3^j for j ≤ 12; that the prefix masses (11.4) of β_r have state marginal ν (m ≤ 12); the root split (11.12) for every word, the renewal identity (R) and formula (11.13), and the masses (3/2)·3^{−n} of the two boundary prefixes, for n ≤ 11; and that the two members of a state carry distinct first labels. In floating point it compares (11.6) with a direct computation of H_{β_r}(I | x_m) for m ≤ 12 (agreement to 10⁻¹²). For §11.5 it recomputes, exactly, the eight vertices of the domain of (11.23) and the maxima 5/18 and 53/151 with their maximisers, checks (11.23) on a grid of 25,803 points with three values of r_j, skewed and fair signs (floating point), and brackets the constants E_*, E₀ and the ratio bounds of §11.5 by exact rational arithmetic (using B_* ≤ artanh B_* ≤ B_*/(1 − B_*²)). `check.sh` compares the output with `expected/dimension_checks.expected`.

`code/crossing_parity.py` (standard-library Python, deterministic, about ten seconds) is built only on the recursive definition of the crossings. It checks (11.14) for every W of length at most 4 and every y of length at most 9 (30,660 cases), the {1, 3} formula g_W = C^{|W|} (7,620 cases), the parity rule for every W of length at most 5 and x of length at most 7 (15,810 cases), Υ(1^∞) = 21112112211212… and Υ(21^∞) = 2^∞ on their first 14 letters, the identity g₁(1^m 2y) = 2^m 1 g₂(y), and the shift identity in the proof of Theorem 26(c) on 2,667 random periodic rays; it reruns Theorem 26(d) by brute force for orbits of at most 12 rays (all 8,031 primitive words containing a 2, all pairs (n₀′, p′) tested explicitly, none unresolved), independently of `orbitbound.c`; and it lists the p < 200 for which [1.49992^p, 1.50008^p] contains an integer (exactly 14 ≤ p ≤ 199). `check.sh` compares the output with `expected/crossing_parity.expected`.

`code/orbitbound.c` (C, deterministic; in its comments P denotes the map Υ) implements the search of §11.8: `orbitbound S [LMAX]`, with default LMAX = S + 25. It allocates two buffers of 200 MB and reports any word whose prefixes overflow them as unresolved; none is. Results:

  bound S   Lyndon words with a 2   rotations tried   unresolved   longest prefix used   time
  20              111,012               111,012             0               41            9 s
  22              401,427                  —                0               46           80 s
  24            1,465,019             1,465,026             0               49           11 min

At S = 24 the default LMAX = 49 equals the longest prefix used; every word was nevertheless resolved, so the result stands. `check.sh` reruns S = 20 (`expected/orbitbound_S20.expected`); `check.sh --full` adds S = 24 (`expected/orbitbound_S24.expected`), the run behind the first proof of Theorem 26(d).

## Appendix F. Computation: graph encoding and the reflection filter

*[Added in version 5. Neither program is a step of a proof; both check statements proved in the text.]*

`code/graph_encoding.py` (standard-library Python, deterministic, about four seconds) checks Lemma 9.9 on examples: that the crossings g₁, g₂ are bijections of the k-bit strings for k ≤ 10 and preserve the length of common prefixes for k ≤ 8; and, for 400 random instances (seed 20261221) with phase sets of 2 to 346 elements, that the maps and the graph rebuilt from the data (9.8) alone agree with the maps and the graph computed directly. It also checks Σ_{r≤C}2^{9r} < 2^{9C+1} for C ≤ 40.

`code/reflection_filter.py` (standard-library Python, deterministic, under one second) enumerates the histories (c_k, o_k) of §12.2 with period m ≤ 8, and among the primitive ones, up to rotation, those that R or R′ maps to their rotation by some 0 < k < m. Their numbers are 2, 0, 3, 0, 5, 0, 12 for m = 2, …, 8 (out of 3, 8, 18, 48, 116, 312, 810 primitive histories up to rotation), and every one has k = m/2, as Theorem 31(c) requires (2k ≡ 0 mod m).

`check.sh` runs both and compares their output with `expected/graph_encoding.expected` and `expected/reflection_filter.expected`.

## Appendix G. Computation: the additions of version 6.4

*[Added in version 6.4. All programs are exact and deterministic. The times are for one core.]*

`code/collisions.cpp` and `code/collisions_18k.py` belong to the two remarks after Corollary 8.1 (one depth, h ≤ 8; the alphabets {1, 8k}). They are not used in the proof of the corollary. A few seconds.

*[Added in version 6.6.]* `code/exact_forks.cpp` computes the lists A_j and B_j of Remark 8.2 for one t. Each line of its output has the larger letter, t, j, |A_j|, |B_j| and the first string of A_j. The program stores one string of four, because a flip of one of the last two bits commutes with every crossing. `check.sh` runs t = 1, …, 9 (about one second) and compares with `expected/exact_forks.expected`, which holds the recorded output for t ≤ 13. For larger t compile it with `g++ -O3 -std=c++17` and give t as the argument. The memory grows quickly: t = 13 took 8.4 GB. The counts for t = 14 and 15 come from the second program and are not in this file.

*[Added in version 6.6.]* `code/exact_forks_reversal.cpp` is the second program for Remark 8.2. It uses the same crossing maps, but no lists B_j and no stored images of the crossings. For a string with first bits 11 the row 1 is 22, and the leading 2 must give a string of A_{j−1}; for first bits 01 the row 2 is 21, and the leading 2 must give a string of A_{j−2}. The left end cut of this smaller tile is that of the whole tile, so the phase there is the same. After this one lookup a scan of all cuts of the tile decides. The strings with second bit 0 are obtained from the following lemma. The output has the same form as that of the first program, but |B_j| is computed from |B_{j+1}| = |B_j| + |A_j| and is not a second count. `expected/exact_forks_reversal.expected` holds the recorded output for t = 5, …, 15. For t = 5, …, 13 it is identical with the output of the first program. `check.sh` runs t = 5, …, 9 (about one second) and compares with both files. The run for t = 15 took 24 minutes on one core and 2.0 GB. Neither t = 14 nor t = 15 is rerun by `check.sh`, also not with `--full`.

**Lemma G.1 (reversal).** For a bit string s let Cs be its complement. Let j ≥ 1, let b = (d, x) with d ∈ {0,1}^j and x ∈ {0,1}^{t+1}, and let x′ be the phase of depth t + 1 at the right end cut of row j of W_{j+t+1}(2; b). Let d′_k be the bit for which the last letter of row k is 1 + d′_k, 1 ≤ k ≤ j. Then (d, x) ↦ (d′, Cx′) is an involution of {0,1}^{j+t+1} that maps A_j onto itself. For j ≥ 2, d′₂ = 1 − d₂.

*Proof.* (a) *g_c C g_c = C for c = 1, 2, on strings of every length.* On the empty string this is clear. By the recursion for g_c, g_c C g_c(β, τ) = (1 − β, g_{1+β}^c C g_{1+β}^c τ). By induction on the length g_{1+β} C g_{1+β} = C, and using this c times gives g_{1+β}^c C g_{1+β}^c = C. So the result is (1 − β, Cτ) = C(β, τ).

(b) Let w = w₁…w_L be a row with the phases x₀, …, x_L at its cuts. Read the reversed word with the phase Cx_L at its left end. Then its phase at the k-th cut is Cx_{L−k}. This holds for k = 0, and if it holds for k, the next phase is g_c C x_{L−k} = g_c C g_c x_{L−k−1} = Cx_{L−k−1} with c = w_{L−k}, by (a). So the reversed row has the same phases in the opposite order, with all bits flipped. Two phases agree in the first t bits and differ in the last if and only if their complements do.

(c) The reversal of E_a(v) is E_{a′}(vᴿ), where vᴿ is the reversal of v and a′ is the last letter of E_a(v). Row 0 is the single letter 2. So the reversal of row j is W_j(2; d′), and by (b) (d, x) has a fork at t in row j if and only if (d′, Cx′) has one. Reversing twice gives back the first letters d, and the phase at the left end is then CCx = x. So the map is an involution. Row 1 is a single run and row 2 has exactly two runs, so the last letter of row 2 is not its first, and d′₂ = 1 − d₂. ∎

`code/bispecial_tree.c` walks through the tree T_k of Remark 10.2 up to a height N and prints, for each k ≤ N, the least and largest length, the largest |ω| on T_k and the largest |ω| of a strip of k steps. It is input (I1) of Proposition 10.3. N = 18 takes one second (`check.sh`), N = 22 about one minute (`check.sh --full`; `expected/bispecial_tree_22.expected`). `code/bispecial_range.py` does the arithmetic of Proposition 10.3 from this table, in rational numbers, and prints the ranges 4229, 2977 and 2060. The values F_j and the constants of the two certificates are written into it; they are imported from [TT] and [DB].

`code/closed_ray_sets.cpp` is the search of the second proof of Theorem 26(d) and of Remark 11.2(d).

  closed under   bound M   words visited   longest word
  σ and Υ          400         55,865          26
  σ and R          400         28,231          25
  σ and Υ         1267        325,753          30
  σ and R         1267        164,271          29

`check.sh` reruns M = 400 (about ten seconds), `check.sh --full` reruns M = 1267 (about four minutes). `code/closed_ray_sets.py` is a second program without common code. It computes crossings with formula (11.14) on explicit words, searches by length and uses the opposite order of the two letters; `check.sh` runs it for M = 100.

`code/adjacent_rows.cpp` computes H(n) of Remark 13.2 for all n up to a given bound, with a suffix automaton. `code/adjacent_rows_hash.cpp` does it for one n with a rolling hash and a letter-by-letter comparison of every match. For n = 300 both visit 2,784,653 expansions, and their numbers of expansions at each height agree: 1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16372, 32632, 64544, 125228, 232336, 391414, 551842, 606998, 492082, 218406, 35540, 876 at heights 0, …, 25, and none at height 26. `check.sh` runs both for n = 100 (about five seconds), `check.sh --full` for n = 300 (about sixteen minutes).

## References

- [BK] J. Paglino, *Block discrepancy of the Kolakoski sequence: any o(N) cutting has mean |#2 − #1| at most 84.81 ppm*, kolakoski-results, results/density/block-discrepancy. Inequality (10).
- [BD] V. Berthé, V. Delecroix, *Beyond substitutive dynamical systems: S-adic expansions*, RIMS Kôkyûroku Bessatsu B46 (2014), 81–123; arXiv:1309.3960. Definition 5.1, Theorem 5.2.
- [BS] M. Baake, B. Sing, *Kolakoski-(3,1) is a (deformed) model set*, Canad. Math. Bull. 47 (2004), 168–190; arXiv:math/0206098. Eqs. (2), (5).
- [Ca] A. Carpi, *On repeated factors in C^∞-words*, Inform. Process. Lett. 52 (1994), 289–294. (Cube-freeness of smooth words; cited, not re-checked here.)
- [CH] J. Cassaigne, R. Henry, *The complexity of smooth words over binary alphabets*, arXiv:2603.10733 (preprint, v6). Conjecture 1.16, Theorem 1.23, Conjecture 1.24, Theorem 1.30, Theorem 1.31, Corollary 1.38, Theorem 1.40, Definitions 3.1, 3.9, 3.11, Definition 4.1, Remarks 4.5, 4.7, Proposition 5.1.
- [DB] J. Paglino, *The frequency of 2s in the Kolakoski sequence lies in [0.499975, 0.500025]*, kolakoski-results, results/density/density-bound. Lemma 1, Lemma 2, Theorems A and C (computer-assisted).
- [De95] F. M. Dekking, *What is the long range order in the Kolakoski sequence?*, Report 95-100, TU Delft, 1995; in *The Mathematics of Long-Range Aperiodic Order* (R. V. Moody, ed.), NATO ASI Ser. C 489, Kluwer, 1997, 115–125.
- [Du] R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press, 2019. Ch. 4 (convergence of martingales with bounded increments; Radon–Nikodym derivatives as martingale limits).
- [He] R. Henry, *Complexité et minimalité pour les substitutions et les mots lisses*, PhD thesis, Aix-Marseille Université, 2026; HAL tel-05785290. Prop. 6.1.12, Conjecture 7.0.1 (p. 89), Ex. 7.1.7, Cor. 8.1.4 (p. 110), Theorem 8.1.5 and its proof, Theorem 8.1.6 (p. 110), Lemma 8.2.2 (p. 111), Lemma 8.2.7 (p. 113), Proposition 8.2.8 (p. 113).
- [FH] D.-J. Feng, H. Hu, *Dimension theory of iterated function systems*, Comm. Pure Appl. Math. 62 (2009), 1435–1500.
- [FLR] A.-H. Fan, K.-S. Lau, H. Rao, *Relationships between different dimensions of a measure*, Monatsh. Math. 135 (2002), 191–201.
- [Hu] J. E. Hutchinson, *Fractals and self-similarity*, Indiana Univ. Math. J. 30 (1981), 713–747. §4.4.
- [JMPR] D. Jamet, I. Marcovici, L. Poirier, T. de la Rue, *Frequency of patterns in smooth sequences over the alphabet {1, 3}*, arXiv:2604.11387 (preprint). Definition 2.11, Proposition 2.14.
- [Ka] S. Kakutani, *On equivalence of infinite product measures*, Ann. of Math. 49 (1948), 214–224.
- [Le] G. Letac, *A contraction principle for certain Markov chains and its applications*, Contemp. Math. 50 (1986), 263–273.
- [MWW] A. C. Mitchell, J. J. Walton, M. F. Whittaker, *Self-similarity and chain mixing of the full Kolakoski shift*, arXiv:2611.06878 (preprint, v2). p. 1–2, Theorem A, Lemma 2.3, Proposition 3.1.
- [OM] J. Paglino, *If the Kolakoski sequence misses a phase type, every ergodic law or its derivative has a parity marker*, kolakoski-results, results/structure/omission-markers. §§0–2, Lemma 2.1, Lemma 3.1(c), Theorem C (proof, Steps 1, 2 and 4).
- [parity-columns] J. Paglino, *The first 340 letters of the Kolakoski sequence occur in every long smooth word, and the number of its parity columns*, version 1.1, [structure/parity-columns](../parity-columns/NOTE.md).
- [Sh] B. Shen, *A uniformness conjecture of the Kolakoski sequence, graph connectivity, and correlations*, arXiv:1703.00180 (preprint, v3). Definition 2.2, Theorem 2.3, Proposition 3.5.
- [SH] J. Paglino, *Invariant measures of the smooth Kolakoski hull*, kolakoski-results, results/structure/smooth-hull. §0.
- [TT] J. Paglino, *A growth criterion for smooth tiles that implies Keane's conjecture*, kolakoski-results, results/density/tile-theorem. §4 (the values of F_j, j ≤ 30, by computation).
- [We] W. D. Weakley, *On the number of C^∞-words of each length*, J. Combin. Theory Ser. A 51 (1989), 55–62. Corollary 9 (as restated in [CH, Theorem 1.23]; not read in the original).
