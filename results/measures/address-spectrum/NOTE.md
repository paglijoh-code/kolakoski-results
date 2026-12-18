# The sorted address spectrum of smooth words dilates by the mean letter

**Author:** Johnny Paglino

**Abstract.** Let K = 1,2,2,1,1,2,1,2,2,1,… be the Kolakoski sequence (the sequence equal to its own run-length sequence), and let X be the
shift space of two-sided binary words whose iterated run-length derivatives are all defined and use only the letters 1 and 2. For a
shift-ergodic probability ν on X, record at a random site the *address* of depth m: for the site and each of its first m−1 ancestors in the run-length
hierarchy, whether it is a singleton, the beginning of a double, or the end of a double. Sort the 3^m address probabilities in decreasing order. We prove
(Theorem A) that passing from depth m to depth m+1 *dilates* this sorted list: exactly by the factor 3 if ν is invariant under letter complement,
and, in L¹ of the decreasing rearrangements and with no rate, by the factor b = E_ν[letter at the origin] otherwise. The symmetric case is
essentially known (Dekking, Sing); the asymmetric statement via rearrangement is, as far as we could find, new. As a consequence (Theorem B) for an asymmetric
ergodic law that is its own run-length derivative, *if the rank spread is tight* then the covering rank of the address spectrum grows like b^{m+o(m)},
and in particular the collision probability of n-letter words cannot decay like n^{−s} with s > 1. Theorem B is a conditional framework: it does not decide
whether K has any such fixed law, nor whether K has a letter frequency.

**Status:** Proved; independently refereed (blind); computations rerun (a finite check of the key inequality).

**Disclosure.** This result was discovered with AI research tools, directed by the author. The proof was checked by an independent blind AI referee and all
computations were rerun.

---

## 1. Definitions

**Smooth words.** A two-sided word x ∈ {1,2}^ℤ with infinitely many run boundaries on both sides has a *derivative* x′ ∈ ℕ^ℤ, the sequence of run lengths with the run through the
origin indexed 0. X is the set of x for which all iterated derivatives x^(j) are defined and lie in {1,2}^ℤ ("smooth hull"). Points of X contain no 111 and no 222. C denotes the
complement x ↦ 3−x and S the shift. K is the one-sided Kolakoski word; the note never uses K beyond motivation.

**Addresses.** For x ∈ X and a site, the *digit* at level j is 0 if the level-j letter's run (the level-(j+1) letter containing it) has length 1, 1 if the site is the first of a run of length 2, and 2 if it is the second.
Moving to the run containing the site gives the site at level j+1. The *unlabelled m-address* T_m ∈ {0,1,2}^m of a site is its first m digits; it omits the letter A of the site itself. T_m and C(T_m) coincide: complementing a word leaves addresses unchanged.

For a shift-invariant probability ν on X let b := E_ν[A] ∈ [4/3, 5/3] (no 111, no 222 gives density of 2 between 1/3 and 2/3). Let p_{u,a} := ν(T_m = u, A = a), p_u := p_{u,1} + p_{u,2}, and p_m the list (p_u)_u of unlabelled m-address probabilities.

**The expansion.** Replace each letter a of x by a run of a letters, with colours alternating; sample a site of the result with the usual length weight (a site of the expanded word is a pair: a parent site and an offset in its run). q_{m+1} denotes the list of (m+1)-address probabilities of this sampled site. It does not depend on the colour chosen for the first run.

**Rearrangement and dilation.** For a probability list p, f[p] is the decreasing step function on [0,∞) with unit-width steps whose heights are the sorted probabilities, padded with zeros. For s>0, (D_s f)(x) = s^{-1}f(x/s); D_s is an L¹ isometry and D_sD_t = D_{st}. F_p(x) := ∫₀ˣ f[p] is the mass of the heaviest x cells (with a fractional last cell). For 0<u<1: R_m(u) := min{x : F_{p_m}(x) ≥ u}, the *covering rank*.

---

## 2. Theorem A (dilation)

**Proposition 2.1 (expansion formula).** For every ergodic or merely invariant ν and every address u of length m, the (m+1)-addresses of the expansion are as follows: the parent (u,1) contributes one cell of probability p_{u,1}/b, and the parent (u,2) contributes two cells, each of probability p_{u,2}/b (one per offset). No independence is used. The addresses of the new cells are (offset digit, u).

*Proof.* A parent site is sampled with weight A/b; given the parent, the offset is uniform over the A cells of its run. The new address is (digit of the offset, address of the parent). ∎

(This identity is the Kakutani-tower / induced-system formula; see §5.)

**Lemma 2.2 (address ⇒ tile).** The unlabelled m-address of a site determines, up to complement, the entire m-tile containing it (the run of level m, expanded to level 0), together with the offset of the site inside the tile. Conversely the unlabelled tile (up to C) and the offset determine the address.

*Proof.* The address gives the offsets at levels 0,…,m−1 and the letters at levels 1,…,m (the letter at level j is the run length at level j−1). The level-m letter x_m is a run of x_m equal letters x_{m−1} at level m−1; these are x_m consecutive runs of length x_{m−1} at level m−2 with alternating letters, and the marked run (chosen by the level-(m−1) offset) has the known letter x_{m−2}; descend. Only the level-0 letter is missing, so the tile is known up to C. At m=0 the tile is a single site. The converse is read off. ∎

**Lemma 2.3 (exhaustion).** For ergodic ν the probability that a site lies within R sites of an m-boundary is at most (2R+1)(3/4)^m. Hence the nested tiles exhaust both directions almost surely, and the infinite address determines the pointed word up to C.

*Proof.* The probability that the origin is a run start is 1/E_{ν′}[letter] ≤ 3/4 by Kac's formula, where ν′ = D_*ν is again a shift-invariant measure on the smooth hull and its mean letter is ≥ 4/3 (no 111, no 222). Given a run start, the derivative has law ν′ and the argument iterates. The events "an m-boundary within R" decrease in m. ∎

**Theorem A.** Let ν be a shift-ergodic probability on X, b = E_ν[A].
(i) If C_*ν = ν then b = 3/2 and f[q_{m+1}] = D_3 f[p_m] for every m.
(ii) If C_*ν ≠ ν then ‖f[q_{m+1}] − D_b f[p_m]‖₁ → 0 as m → ∞ (no rate). More precisely ‖f[q_{m+1}] − D_b f[p_m]‖₁ ≤ (6e_m + t_m)/b with e_m, t_m → 0 defined in the proof.

*Proof.* **(i)** Complement preserves addresses, so p_{u,1} = p_{u,2} = p_u/2, and by symmetry b = 3/2. By Proposition 2.1 each cell u of p_m yields three cells of probability p_u/3 each. Hence the sorted list of q_{m+1} is the sorted list of p_m with every cell replaced by three cells of one third the mass: exactly D_3 f[p_m].

**(ii)** *Orientation is eventually determined.* If C_*ν ≠ ν the ergodic measures ν and C_*ν are mutually singular. Take Borel G with ν(G)=1, ν(CG)=0, and G′ = G∖CG. On G′∩{tiles exhaust} the infinite address map is injective (Lemma 2.3), so by the Lusin–Souslin theorem A is measurable with respect to F_∞ = σ(T_m : m ≥ 1) mod ν. By Lévy's 0–1 law, min_a π_{T_m,a} → 0 a.s., where π_{u,a} = p_{u,a}/p_u. Put
 e_m := Σ_u p_u min_a π_{u,a} → 0, (4)
by bounded convergence. This is qualitative.

*Size bias.* Let B_m be the average of the actual letters over the whole m-tile containing the origin. Because the tiles grow on both sides (Lemma 2.3), the two-sided ergodic theorem (splitting at the origin) gives t_m := E_ν|B_m − b| → 0. Within a given tile, the number p_{T_m} is the same at all its offsets: shifting from one offset to another is a measure-preserving bijection between the corresponding address cylinders (Lemma 2.2 and its converse). So, conditionally on the unlabelled tile, the origin is uniform over the offsets and E[A | tile] = E[B_m | tile]. Since p_{T_m} is a function of the tile, the tower property gives, with *all ties grouped by the value of the probability*,
 E[A | p_{T_m}] = E[B_m | p_{T_m}], E|E[A | p_{T_m}] − b| ≤ t_m. (5)
(Conditioning on the entire address in (5) would be wrong; conditioning on the unlabelled tile is finer than the value and gives the same bound.)

*L¹ bound.* By Proposition 2.1, f[q_{m+1}] is the decreasing rearrangement of the step function made of rectangles of height p_{u,a}/b and width a (for a=1 and a=2; the parent (u,2) gives width 2 at height p_{u,2}/b). Replace each rectangle (height p_{u,a}/b, width a) by a rectangle of height p_u/b and width aπ_{u,a}; this preserves its integral. With a common left endpoint the L¹ cost of one replacement is 2a p_uπ_{u,a}(1−π_{u,a})/b, and the total is at most 6e_m/b. Decreasing rearrangement is an L¹ contraction (layer cake: at each height the symmetric difference of two initial intervals is minimal among sets of those lengths), also with zeros and fractional widths.
After replacement the cell u has width E[A | T_m = u] (the sum over a of aπ_{u,a}) at height p_u/b, whereas D_b f[p_m] has width b at height p_u/b. Group cells by tied height z = p_u. The total replacement width at height z is W_z = Σ_{u:p_u=z} E[A | T_m=u]; the target width is b·n_z, n_z the number of such cells. Match as much width as possible at each height, then sort again; the cost is at most
 b^{-1} Σ_{z>0} z |Σ_{u:p_u=z}(E[A | T_m=u] − b)| ≤ t_m/b
by (5). Altogether ‖f[q_{m+1}] − D_b f[p_m]‖₁ ≤ (6e_m + t_m)/b → 0. ∎

*Remark 2.4 (alphabet {1,3}).* The same proof works for the {1,3} smooth words with four address digits: the symmetric dilation is 4, the asymmetric dilation is the letter mean, and 6 is replaced by 8.

*Remark 2.5 (finite samples).* Theorem A concerns the exact invariant law. Exact tie grouping by value is unstable for empirical counts (an edge effect of ±1 splits the offsets of a tile), so no finite-sample version of (5) follows; the check in §6 groups by tile.

**Corollary 2.6 (symmetric chains).** If ν and all its iterated Palm derivatives are C-symmetric, p_m is exactly uniform on 3^m addresses. (By (i) iterated.)

**Corollary 2.7 (fixed chains).** If ν_j is the j-th ergodic derivative of ν_0, put s_j = 3 if ν_j is symmetric and s_j = E_{ν_j}A otherwise. For every fixed k, ‖f[p_{m+k}(ν_0)] − D_{s_1⋯s_k} f[p_m(ν_k)]‖₁ → 0 as m → ∞. (Triangle inequality and Theorem A. It compares different measures; repeating the proof of Theorem B on a nonstationary chain without controlling the change of measure would leave a gap.)

---

## 3. Theorem B (conditional framework: a biased fixed law)

Let ν be ergodic, asymmetric, and a *fixed law*: D_*ν = ν (its run-start derivative measure is ν itself). Then b is also the mean run length. The measures with derivative ν form the convex hull of {ν′, Cν′} for a single ν′; since ν is ergodic it equals ν′ or Cν′, and address laws are C-invariant, so q_{m+1} = p_{m+1}. The m-boundary probability is exactly b^{−m} (Kac at each level, using D_*ν=ν).

Let W_m := log(R_m(v)/R_m(u)) for fixed 0<u<v<1 (natural logarithms). Call (W_m) *tight in density* if for every ε>0 there is C with upper natural density of {m : W_m > C} at most ε.

**Theorem B.** Under these hypotheses, if W_m is tight in density for one fixed interior pair u,v, then m^{-1} log R_m(w) → log b for all u ≤ w ≤ v. In particular the collision probability Σ_{w∈{1,2}^n} ν[w]² of n-letter words is not O(n^{−s}) for any s>1.

*Proof.* (a) *Monotonicity.* F_p(x) = max{Σφp : 0≤φ≤1, Σφ ≤ x}. Passing from the m-address law to the (m+1)-address law (the projection forgetting the last digit), each cylinder has at most three children. Giving each child its parent's φ (width ≤ 3x, same mass) shows R_{m+1}(w) ≤ 3R_m(w); taking on the parent the maximum of φ over its children (width ≤ x, mass at least as large) shows R_m(w) ≤ R_{m+1}(w). So R_m ≤ R_{m+1} ≤ 3R_m.
(b) *Iterating Theorem A.* For fixed h, iterating (ii) with the L¹ isometries gives sup_x |F_{p_{m+h}}(b^h x) − F_{p_m}(x)| → 0. For m large this yields R_{m+h}(u) ≤ b^h R_m(v) and R_{m+h}(v) ≥ b^h R_m(u). So the h-step increase of log R_m(u) is at most h log b + W_m, with the universal cap h log 3; for v the increase is at least h log b − W_m, with floor 0.
(c) *Averaging.* Fix ε and C = C(ε). On good m (W_m ≤ C) use the displayed bounds; on the other m use the universal bounds. Average the h-increments over m ≤ M (h fixed before M → ∞): the sum telescopes to h·log R_M/M + O(h² log 3/M). The upper rate at u is at most log b + C/h + ε log 3, and the lower rate at v at least (1−ε)(log b − C/h). Tightness also gives a good m in [(1−2ε)M, M] for all large M; adjacent increments are bounded by log 3, so limsup W_M/M ≤ 2ε log 3. Let h → ∞, then ε → 0. This proves m^{-1} log R_m(w) → log b.
(d) *Collision.* Suppose Σν[w]² ≤ c·n^{−s} for n-words, s>1, and take 1<g<b, n = ⌊g^m/2⌋. The probability of a tile with fewer than 2n sites is at most 2n·b^{−m} → 0. The heaviest ⌈R_m(u)⌉ cells therefore cover, among long tiles, probability at least u − o(1). Each such cell specifies n letters at the origin or ending there, up to complement; choosing the direction carrying at least half the covered probability, a set of at most 2⌈R_m(u)⌉ ordinary n-words covers probability at least (u−o(1))/2. By Cauchy–Schwarz a set of N words with mass ≥ c′ has N ≥ c′² n^s/c. Hence liminf m^{-1} log R_m(u) ≥ s log g, and taking g close enough to b contradicts the rate log b since s>1. ∎

**Quantitative alternative (no tightness).** If the collision probability is O(n^{−s}), then for every fixed u, v and every finite C,
 lower density of {m : W_m > C} ≥ (s−1) log b / (log 3 − log b). (7)
*Proof.* Use the increment bound on good m and the cap h log 3 on bad m, with h log b + C < h log 3: the lower growth s log g forces a lower density of bad m of at least (s log g − log b − C/h)/(log 3 − log b − C/h) when the numerator is positive. Send h → ∞ and g → b. This needs neither prediction rates nor bounded variance of log probabilities. ∎

**What Theorem B is not.** It does not say that a biased fixed law exists, nor that K has one; the hypotheses (an asymmetric ergodic fixed law with a polynomial collision exponent s>1, and rank tightness) are not known for any word. It replaces a prediction-rate hypothesis from earlier work by a hypothesis on the spread of two ranks; we have no proof of tightness for the relevant laws.

---

## 4. Scope

Nothing in this note proves a density result for K. In particular, an asymmetric but balanced (mean 3/2) ergodic component is allowed by Theorem A(ii); evidence of asymmetry alone is not evidence against Keane's conjecture.
The note omits the K-side window statistics (observable signatures of failure of the frequency conjecture for K): those are conditional on unproved limit statements and are not claimed here.

## 5. Relation to the literature

Cited work (the status of each source is stated, as far as it was read):
- **F. M. Dekking**, *What is the long range order in the Kolakoski sequence?*, Delft Report 95-100 (1995); published in The Mathematics of Long-Range Aperiodic Order (NATO ASI C 489), Kluwer, 1997, 115–125. For Dekking's symmetric measure the cylinder measure is μ[w] = 1/((1+|w^{(n)}|)3^n), and the step p_{w′} = 3p_w appears in his proposition (p. 10): this is the exact per-cylinder scaling behind Theorem A(i).
- **B. Sing**, *More Kolakoski sequences*, arXiv:1009.4061 (2010); Integers 11B (2011), Art. A14, Theorems 3.1–3.2: generalises Dekking's measure to {r,s}; symmetric case only.
- **D. Jamet, I. Marcovici, L. Poirier, T. de la Rue**, *Frequency of patterns in smooth sequences over the alphabet {1,3}*, arXiv:2604.11387 (**preprint**): the tower identity μ(E) = μ_B(E∩B₁) + μ_B(E∩B₃) + μ_B(S⁻¹E∩B₃) + μ_B(S⁻²E∩B₃), 1/μ(B) = μ_B(B₁) + 3μ_B(B₃), is the {1,3} analogue of Proposition 2.1.
- **V. Canterini, A. Siegel**, *Automate des préfixes-suffixes associé à une substitution primitive*, J. Théor. Nombres Bordeaux 13 (2001) (not re-read for this note): for primitive substitutions the cylinder measures scale by the inverse Perron–Frobenius eigenvalue per level, the substitutive analogue of the dilation by b.
- **S. Ferenczi**, *Measure-theoretic complexity of ergodic systems*, Israel J. Math. 100 (1997), 189–207: covering numbers K(n,ε) play the role of R_m. We could not check whether a general lower bound there already implies the collision statement of Theorem B(d) for aperiodic ergodic laws; if so, the novelty of that corollary (not of the rate log b under tightness) would be reduced.

**What is known and what is new.** Proposition 2.1 and the symmetric case Theorem A(i) are direct consequences of known identities (the tower formula and Dekking's computation). What a literature search did not find: passing to the *decreasing rearrangement* of address probabilities; the L¹ dilation in the unlabelled *asymmetric* case through orientation martingales plus the tie-grouped size-bias correction (5); and the relation of rank tightness to covering rank and collision decay (Theorem B). "Not found" is not a priority claim.

## 6. Computation

`code/address_check.py` computes, on empirical windows of K and of the {1,3} control, the left and right sides of ‖f[q_{m+1}] − D_b f[p_m]‖₁ ≤ (2(d+1)e_m + t_m)/b for m ≤ 9, formula (2) by direct count, equal counts over offsets of one tile, and the tile-grouped identity (5). For the control the left side falls from 0.51 (m=1) to 1.0·10⁻⁴ (m=9), below the right side at every m; for K, whose window is symmetric-looking, the left side against D_3 is 0.0003…0.12. Finite samples prove nothing about the limit; this is a sanity check of the inequality. `./check.sh` reruns it (a few seconds) and diffs against `expected/address_check.txt`.
