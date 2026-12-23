# A map of the walls: where attacks on Keane's question have stopped

**Author:** Johnny Paglino

**What this is.** A record of the obstructions that every attack on Keane's question in this project has ended at (does the Kolakoski sequence K have density 1/2?). For each wall it gives a plain statement and an exact one, says why the wall blocks, lists the routes that reached it with the step that failed, and says what a way past would have to supply. It also lists methods imported from other problems that do not transfer, with the step where each fails, the results proved along the way, the conditional reductions that passed a referee, and the open targets stated precisely. It is written so that others can avoid repeating dead ends. **Nothing here proves or disproves Keane's conjecture.** We make no claim that any statement here is new; we did not search the literature for each one.

**Status.** Version 1.2, 23 December 2026. Every claim carries one of five labels: *released* (proved, refereed, and published in this repository, with a link), *refereed* (checked by one independent blind referee, with the referee's repairs applied, but not released), *in-house* (proved in the project's working notes, not refereed), *computed* (a finite computation with code in the project's internal record; not every computation was rerun independently, and partial reruns are marked where known) and *heuristic* (evidence or a reading, not a proof). Full arguments for the unreleased items exist in the project's internal record; they use internal notation and are not published here. The wall names (O8, O13, O14 and so on) are the project's internal labels, kept so that later records can refer to them.

**Disclosure.** This record was produced with AI research tools, directed by the author. Each refereed step was checked by an independent blind AI referee; the referees reran the computations they relied on.

---

## 1. The question and three facts everyone needs

**The question.** K = 1,2,2,1,1,2,1,2,2,1,… is the unique sequence over {1,2} that starts with 1 and equals its own run-length sequence. Keane asked whether the frequency of 2s is 1/2. Write P(n) = K₁+…+K_n (the first n runs of K cover exactly the first P(n) letters), d(n) = #2 − #1 among K₁…K_n, and J for the inverse of P (the parent map). A *smooth* word is one whose iterated run-length words all stay over {1,2}; X is the two-sided shift of smooth sequences.

**Fact 1: the tower, and the expansion identity.** Since K is its own run-length sequence, P(n) = (3n + d(n))/2. Iterating gives the exact identity

  2^T P^T(a) = 3^T a + Σ_{i<T} 3^{T−1−i} 2^i d(P^i a).

So each expansion multiplies length by 3/2 up to a correction, and the corrections are K's own discrepancies at the ancestor positions, entering as "digits" in a mixed 2/3 expansion. Reading this upward, every position of K has a chain of ancestors, one per level, and K is an infinite tower of expansions of itself. Lengths of depth-j blocks ("tiles") grow like (3/2)^j.

**Fact 2: columns are parity histories.** A *cut* i of K carries its next letter K_{i+1} and the parity bits x_j(i) = P^j(i) mod 2, j ≥ 0. The infinite bit string (x_0(i), x_1(i), …) is the *column* of the cut; it is Della Corte's parity history. The column decides how the letter at the cut expands at every later level. Under the natural fair-coin model ν_sym (the symmetric law on X in which every column bit is an independent fair coin) all column statistics are explicit, and its letter density is exactly 1/2. K is one realised path through this tower: its column bits are not random, they are produced by K itself.

**Fact 3: the 1/2 target.** Density 1/2 is the same as mean letter 3/2, the same as length growth exactly 3/2 per expansion, the same as all limit laws of K's prefixes being the fair model at the level of letter frequency. Averaged versions of this are easy or known: for typical (Haar-random) column data, balance holds (*in-house*, §2.1). The question is about the one column process that K actually realises. Almost every wall below is a form of the gap between "true for typical columns" and "true for K's columns".

**The {1,3} control.** The sequence over {1,3} built by the same self-reading rule has a genuinely biased, regular structure (its growth rate, the real root of x³ − 2x² − 1, is a Pisot number). Any argument that would also rule out bias for the {1,3} sequence is wrong. Many routes below were killed by this test alone.

**A second control, {1,8}.** Over {1,b} with b divisible by 8 there is a smooth sequence, equal to its second run-length sequence, that is morphic and in which b has a uniform frequency below 1/2 (0.46496… for b = 8) (released: [mixed alphabets](../../results/relatives/mixed-alphabets/NOTE.md), Theorem 1). So an argument that all smooth words are balanced, or that no smooth sequence is morphic, is wrong if it works for every pair of letters with a + b odd. The example is not the sequence over {1,8} that equals its own run-length sequence. The routes below have not been tested against it one by one.

## 2. The walls

Seven walls matter now. They are not independent: O8 and O14 are the two halves of the "realised digits" problem, coherence at unbounded depth and the Chvátal–Nilsson barrier are two faces of "finite data cannot decide", Barrier U is a logical filter on any proof, and Walls 1 and 2 are the two halves of an older spectral reduction.

| Wall | One line | Kind | Open target (§6) |
|---|---|---|---|
| O8 | K's columns must carry information; no tool bounds it below | missing input | 1, 2, 3 |
| O14 | a measurable lock is not a lock predictable at a rate | missing rate | 4 |
| Coherence | finite-depth and linear data are matched by fake models | no-go for a class of arguments | 9, 10 |
| O13 | finite-depth certificates gain constants, not factors | no-go for a class of arguments | 5 |
| Barrier U | sparse-edit-stable arguments prove the stronger U | filter | 6 |
| Wall 1 | uniform gap of an infinite-state automaton group | missing theorem | 7 |
| Wall 2 | worst-case separation of one orbit | missing theorem | 8 |

**How to use this map.** Before starting an attack, name the wall it avoids and say why. An attack that reaches one of these walls with a renamed hypothesis is a restatement. In this project, a useful check was to translate a new lemma back into discrepancy language before counting it as progress: several reductions came back to the original problem in new coordinates (§5).

### 2.1 O8: realised digits are not free digits

**Plain statement.** Every known tool for problems mixing base 2 and base 3 (Collatz, Mahler's 3/2 problem, rational base 3/2, Thue–Morse in base 3/2) uses digits that are free, random, or a function of a bounded amount of data. K's digits are none of these. To prove Keane one must show that the information K actually puts into its columns behaves like the fair model at least in some averaged way; no tool gives any positive lower bound on it.

**Exact statement.**
- In the expansion identity, the digits are the realised discrepancies d(P^i a), which are unbounded (released: [range theorem](../../results/discrepancy/range-theorem/NOTE.md)); the largest digit at level k grows like (3/2)^k. The set of realised digit strings is sparse and not a product set. *(in-house; the sparsity figures are computed)*
- The 2-adic class of a position carries one bit of its column: H(col_k | M mod 2^k) = k − 1 for depth-k columns. All the remaining 2-adic information sits in the heights. *(computed)*
- A sharpening, Theorem M: every length-N prefix cylinder of the generalised family has Haar mass ≥ c·N^{−α}, α = log 2/log 1.5, so an averaged √N law in L^p with p > 2α ≈ 3.42 (p = 4 suffices) would give a worst-case bound O(N^0.93) for every member of the family, hence Keane with a rate. Second and third moments are too weak. *(in-house)*

**Why it blocks.** Averages over phases are under control (for Haar-typical phase sequences, (2/3)^n times the depth-n discrepancy tends to 0 almost surely; *in-house*), but they say nothing about the single phase sequence K realises. Every route that needs "the actual columns carry enough information" needs a lower bound that no current method supplies.

**Routes that reached it.**
- Entropy of ancestor histories: the released [entropy bound](../../results/entropy/entropy-bound/NOTE.md) gives at least 9.87 bits per 18 levels (computer-assisted). For predictions that may use the exact starting cut, no bound above 10.54 bits is possible; for the joint law no upper bound is claimed. That such bounds do not see the density is an *in-house* reading.
- Exact returns at integer cuts: the live case is escape, where the needed statement is an equidistribution of Keane strength *(refereed)*.
- Phase-key flatness: Keane reduces to realised phase keys being over-occupied by at most poly(s); that is a pointwise form of Keane *(refereed)*.
- Collision codes of return-word cycle parities: the statistic reads Haar-uniform on K and on biased controls alike, so it cannot be tested *(refereed)*.
- Return times at two depths: needs a positive joint return fraction at two separated depths; data are exactly Poisson, about e^{−2} *(refereed reduction; data computed)*.
- Matching and neutral deletion: each needs a lower bound on a backward-step frequency or the existence of long near-mirrors in K *(refereed reductions)*.
- Multiscale score test (§5): the hypothesis is O8 in "last-phase ambiguity" form *(refereed)*.
- Tao's Collatz method: fails at its first step (§3).

**What a way past must supply.** A proof, from the run rule, that K's actual columns carry a positive amount of information at the last phase at every scale (or at a positive fraction of scales). Concrete forms: the collision exponent β₂ of realised parity columns exceeds 1.00027 (this alone would give non-morphicity; *in-house*), or the multiscale score Z of §5 escapes every threshold with positive probability (*refereed* reduction to 25(1−θ) ppm).

### 2.2 O14: a split is not a prediction

**Plain statement.** If K were biased, its limit law would be *split*: the hidden letter at each level would be a measurable function of the derived sequence above it (an L² eigenvalue −1 of the parity cocycle). Every argument that turns this into a contradiction needs the function to be *predictable from finite windows at a rate*. Measurability gives no rate.

**Exact statement.**
- A biased fixed law of the run-length derivative is split: lift letters are measurable functions of the derived point; a lift letter is determined exactly when the level above is locked, and is a fair coin when it is free *(in-house)*.
- On every biased ergodic derivative chain the pattern locked–free–free is impossible, so the free share of levels is at most 1/2 + O(1/k), and this is sharp *(refereed)*.
- A pair-mass inequality converts a factor-frequency exponent β into a prediction rate only if β > 1 + 1.71·s, s the share of free levels; with the bound above the threshold is about β > 1.855 plus a level-uniform polynomial lock-prediction rate and further uniformity along the chain *(in-house)*. K's measured exponent is about 2.48–2.70 *(computed)*.
- Interior majority voting: prediction errors stay bounded at all depths if the one-level error decays like n^{−τ} with τ > τ₀ (τ₀ ≈ 0.0028 with Chvátal's constants); no rate at all is known *(refereed, small gaps)*.

**Why it blocks.** Complexity-collapse and eigenvalue arguments all run "predictable at a rate ⇒ low complexity or a continuous eigenvalue ⇒ contradiction". Without the rate they stop at the first step.

**Routes that reached it.**
- Complexity collapse for split fixed points: needs the rate *(in-house)*.
- Forcing the amplification of locks through mod-2^r clocks: counting gives a *lower* bound on predictor error (an anti-rate); a rate τ > 1.855 alone would bound one class of lock runs, but every class of biased chain still needs a rate *(in-house; scripts computed)*.
- Eigenvalue criteria for −1 (Bressaud–Durand–Maass and relatives): the only criterion without finite rank is an equivalence with "tile parity signs converge almost everywhere", a restatement; the summable forms need tower masses bounded below and properness, both of which fail for K *(in-house)*.
- Contiguity of length-tilted laws at depths m and 2m: the weakest known hypothesis for a near-linear dictionary, but it relocates O14 to a cross-depth integrability statement *(in-house; one proposition checked by a non-blind referee, so treat as unrefereed)*.
- Reflection: a counterexample must be split with a reflection-symmetric predictor; this restricts only reversible measures *(in-house)*.

**What a way past must supply.** Either a level-uniform rate at which locked letters become predictable from finite windows, or an argument that does not need one. The multiscale score test (§5) removes O14 entirely, but it pays for this in O8 *(refereed)*.

### 2.3 Coherence at unbounded depth

**Plain statement.** Every property of K that can be checked at a bounded depth, or that is linear in the slack, also holds in fake models that agree with K's self-reading up to any depth fixed in advance and are biased (or fail the target). So a proof must use the exact run rule at every depth simultaneously.

**Exact statement.**
- A countable returning tower exists that satisfies every measure-theoretic property used by the biased-component programme, and every finite marked count table to any resolution fixed in advance; it breaks only the exact parent–child order at sparse steps *(in-house; see the [biased-component record](../biased-component/NOTE.md), §5b)*.
- Single-scale pumping models satisfy every depth-local, slack-linear or finite-smoothness property of the seed and still violate the tile-correlation lemma; the correlation is discontinuous at the renormalisation fixed point under vanishing defect *(in-house; computed)*.
- No identity of bounded depth in the group algebra proves a spectral gap: relations of depth ≤ k vanish under the k-fold wreath recursion *(in-house)*.
- The periodic word (112122)^∞ is balanced, invariant under complement-reversal, has nonzero four-letter irreversibility, and is smooth only to depth 2 *(in-house; outside the refereed part of that note)*.
- Morphic/non-morphic pairs with identical relaxed self-reading data exist at every finite specification *(refereed)*.

**Why it blocks.** Any argument that reads finitely many levels, or a linear functional of them, cannot distinguish K from these models.

**Routes that reached it.** The tile-moment line (correlation lemma, renormalisation), the reflection/irreversibility line (§5), the record and lifting steps of the biased-component programme, the morphic no-go round (shape-exact substitution schemes in the certified band that are not K; *in-house*), and every positivity certificate for Wall 1.

**What a way past must supply.** A non-linear statement about all scales at once that uses exact self-reading at every depth and fails on the countable tower model. No candidate is known.

### 2.4 The Chvátal–Nilsson barrier (finite-depth certificates)

**Plain statement.** The best density bounds (Chvátal, Nilsson, and ours) come from computing over all smooth words to a finite depth d. At every finite depth, biased hierarchies exist, so such computations can only shrink the interval, never close it. Using K's own nesting gains a constant number of levels, not a factor tending to 0.

**Exact statement.**
- Finite positive biased column hierarchies exist (±1 ppm to depth 24); the admissible bias shrinks by about 0.78 per level *(refereed)*.
- Tower telescoping floor: let U(d) be the largest excess that one circulation on the depth-d graph can give to every row at once. Every certificate built from nested tower windows (any number of tied windows, two-sided bounds, the relation P(m) = 3m/2 − x(m), or any linear constraint satisfied by a constant-excess tower) proves at best U(d) *(in-house)*. Numerically U(d) is 0.5–0.6 of Chvátal's g_d with no trend for d ≤ 19 *(computed, exact rational witnesses)*.
- Deviation budget: X is uniquely ergodic iff E(d, M) → 0 for every M, where E(d, M) is the largest relative deviation of a depth-M column mass from its fair value over invariant measures on depth-d smooth words; it is a maximum cycle ratio on a 2^d-vertex graph, and for M = 0 it is Chvátal's sequence *(in-house)*. It decays by about √(2/3) per level for M = 0–3, d ≤ 23, with no plateau *(computed; rerun to d = 16, the deeper values from a single run)*.

**Why it blocks.** A finite certificate is a statement about all smooth words to depth d, and fake towers to depth d are biased. For M = 0, decay to 0 means u_d → 1/2, and this is equivalent to uniform balance of all smooth words (released: [passage-complete](../../results/density/passage-complete/NOTE.md), Corollary 2). It is open, and Chvátal's Conjecture 1 would imply it.

**What the passage test can reach** (released: [passage-complete](../../results/density/passage-complete/NOTE.md)). Let β\* be the limsup of |#2 − #1|/length over long smooth words. With one counted row the test closes for every β > β\* and for no β < β\*, at every fixed number of levels, and the graph bounds, read as imbalances, decrease to β\*. With r ≥ 2 counted rows the constant may depend on the sign counted, and lies between β\*/(2^r − 1) and β\*. So more levels change the work, not the constant. Over {1,2} the test closes at β = 0 for no choice. Whether β\* = 0 is open (target 6), and no rate is known.

**Routes that reached it.** The density bound (released: [25 ppm](../../results/density/density-bound/NOTE.md)) and block discrepancy (released: [84.81 ppm](../../results/density/block-discrepancy/NOTE.md)) are this method; nested-row and parse-bit linear programs (gain about 2 levels); multiscale certificates (optimum equals Chvátal's graph method); a Howard policy on the column graph (reproduces g_d); avoidance certificates (survivors are bounded by L_j ≈ b^j); constructing a second invariant measure from alternating chains (they converge to the fair model; *in-house*).

**What a way past must supply.** Non-linear information: letter order inside windows, non-nested windows, or joint type statistics across levels; or a proof that the depth-d budget tends to 0. The released [tile criterion](../../results/density/tile-theorem/NOTE.md) states one sufficient rate: maximal tile discrepancy F_j = o(1.49992^j). The data grow like 1.25^j *(computed, j ≤ 30)*.

### 2.5 Barrier U (sparse edits)

**Plain statement.** If an argument works for every word with runs of length at most 2 that reads itself correctly off a density-zero set, it proves a much stronger statement U: every smooth word is uniformly balanced. U is open and stronger than Keane. So a proof of Keane alone must use exact identities that fail for some of these words.

**Exact statement.** U (every invariant measure on X has mean letter 3/2) is equivalent to Z (every {1,2}-word whose runs have length at most 2 and which reads itself correctly off a density-zero set has mean 3/2) (released: [barrier theorem](../../results/structure/barrier-theorem/NOTE.md)). Arguments valid for all these words (alternation, inclusion of derived languages, derivative identities) prove U *(refereed)*. Arguments tolerating 60 unprotected sites per root row, even with exact links at unbounded depth, must exclude regular biased fixed laws globally *(refereed)*.

**Why it blocks.** It is a filter. A route that passes it is not refuted; a route that fails it is a route to U, which nobody expects to be easier.

**Routes that reached it.** The route through alternation and derivative identities; return-growth certificates (an O(log N)-edit instance); cancellation across separated intervals (stable under sparse edits); uniform growth bounds in the contiguity climb (vacuous unless they already exclude bias); packing-ratio and martingale routes, which give uniform balance *(all refereed or in-house as listed in §5)*.

**What a way past must supply.** Either a proof of U, or an argument that uses an exact identity of K which fails for some of these words.

### 2.6 Wall 1: a uniform spectral gap for an automaton group

**Plain statement.** One older route rewrites density 1/2 as two statements about measures on columns: a "smooth half" (a natural stationary law λ on the binary tree boundary is absolutely continuous with respect to the uniform measure U) and a "singular half" (eigenmeasures are balanced). The smooth half needs a uniform spectral gap for the level Schreier graphs of an explicit self-similar group. Nobody knows how to prove gaps for groups of this kind.

**Exact statement.** Let Γ = ⟨a, b⟩ act on the binary tree, a the root swap and b = (ab, ab²). (H): the level Schreier graphs of Γ have a spectral gap uniform in the level. (H) is equivalent to sup_L ‖A^{τ_L}‖ < 3 for one explicit ±1-signed cubic operator on level L−1 *(in-house; reduction rechecked independently)*. The data plateau at ‖A^{τ_L}‖/3 = 0.9557 ± 0.0002 for L = 16–26 *(computed)*. The reduction "density 1/2 ⟸ smooth half + singular half, smooth half ⟸ a k-step gap (G_k)" is *in-house*; (H) is a necessary condition for (G_k), not a sufficient one.

**Why it blocks.**
- The section of b is infinite-state, and section weights grow by 2.85–2.94 per level: no finite nucleus.
- Γ maps onto Z, so it has no property (T); characters block every group-algebra or one-step sum-of-squares certificate.
- Any proof must use the measure U itself, not only the algebra (an explicit covariant representation has the wrong eigenvalues).
- Each level is a prescribed signed 2-lift of the previous one; every 2-lift theorem *chooses* the signing.
- The closure of Γ is not p-adic analytic (Hausdorff dimension 1/6), so arithmetic and Bourgain–Gamburd methods do not apply.
- No bounded-depth certificate exists (§2.3). A proposed further obstruction: shortest negative cycles through almost every vertex are unbounded, so linear-programming lower bounds on the frustration tend to 0 *(in-house)*.

All six items are *in-house* (the section-weight growth rates are *computed*; the last item is a proposed obstruction).

**Routes that reached it.** Sum-of-squares certificates (characters, non-algebraicity, depth); Bilu–Linial and Marcus–Spielman–Srivastava signings (choose the signing); Lindenstrauss–Varjú (their missing piece is exactly the k-step gap); Abért–Elek (normal chains give only an equivalent form); arithmetic expanders (Bellaterra, Aleshin: finite-state); local quartic certificates (any that works proves (H)); the tile-moment correlation lemma (its restricted gap is Wall 1, and even Wall 1 would not give it); signed Cheeger constants (Wall 1 ⟺ inf h_m > 0, equal to the frustration on Γ for m ≤ 6). All *in-house*.

**What a way past must supply.** A gap argument that uses U, the specific signing, and relations of unbounded depth. Note that the energy target of the cocycle line is *not* shown to need Wall 1: a gapless odometer model satisfies it *(in-house; see the [energy record](../energy-line/NOTE.md))*.

### 2.7 Wall 2: Sep-K (worst-case separation of realised digits)

**Plain statement.** The singular half of the reduction in §2.6 needs one orbit of a three-map semigroup on the binary tree to separate with bounded multiplicity: no more than K different words of length n should send a deep cylinder to the same cylinder. This is a tree analogue of Hochman's exponential separation, but in the worst case over K's realised digits, with no heights to separate them.

**Exact statement.** Let S_n(m) be the largest number of words w ∈ {a,b,c}^n whose branch maps Φ_w send the cylinder [1^m] to the same cylinder. Sep-K: S_n(m) ≤ K for all n ≤ m. It suffices that S_m(m) = o((9/8)^m); this gives u_m = q[1^m] = O(θ^m), θ < 3/4, for every eigenmeasure q, which gives the singular half *(in-house)*. Equivalently, a worst-case decorrelation of the digits e_k in the congruence 3^{m−2}Δ₀ ≡ −Σ 2^{k+1}3^{m−3−k}e_k (mod 2^{m−1}). Data: S_m(m) ≤ 4 for m ≤ 16 *(computed, cross-checked implementations)*.

**Why it blocks.** Block large deviations fail because the bits look independent from depth about 6 on; an L² gap gives L^∞ only with the wrong constant (√(2/3) > 1/√2); a dual Frostman argument moves the slack onto the eigenmeasure. Even for the automatic binary digit sum, "for every shift" statements (Cusick's conjecture) are at the frontier, and Sep-K asks for the same with self-generated digits.

**Routes that reached it.** Collision energy (equivalent to a weak Sep-K); eigenmeasure LP supersolutions (rates rise with m); worst-window renormalisation (binomial extremes); self-reading certificates without groups (the O13 floor). All *in-house*.

**What a way past must supply.** A worst-case separation statement for realised digits, proved without heights or randomness.

## 3. Imported methods that do not transfer

The common failure: each method needs the level-j digit to be a function of bounded data (a 2-adic class, a bounded alphabet, a readable phase), or needs random or product digits, or a finite-state structure. K fails this as badly as possible (§2.1). All rows are *in-house* readings (unrefereed) unless marked.

| Method | What it needs | Where it fails for K |
|---|---|---|
| Tao, almost all Collatz orbits (arXiv:1909.03562) | Prop 1.9: the first n digits of a sampled point follow the model law, from free 2-adic equidistribution of integers | Its K-version at depth 1 is already Keane in logarithmic density. Later steps have K-analogues (stabilisation ≈ a cross-depth contiguity; offset separation reduces to a local column separation (LC), held by the data with a wide margin), but nothing replaces Prop 1.9 |
| Terras / residue classes | a block of digits fixes the point mod 2^k | the column fixes only one 2-adic bit: H(col_k \| M mod 2^k) = k − 1 *(computed)* |
| Rational base 3/2 (Akiyama–Frougny–Sakarovitch; Marsault–Sakarovitch) | a label word of length k fixes the node mod 2^k (one lemma gives all their structure) | on K's tree a depth-k subtree type fixes only M mod 2; with heights added the lemma holds, and that is the range theorem's key lemma. Along one branch the heights are unbounded |
| Mahler 3/2, Z-numbers, Flatto–Lagarias–Pollington | bounded digit alphabet, single orbit | digits are unbounded heights; the model map ⌈3m/2⌉ is trivial; nothing about counts over a realised digit set |
| Thue–Morse in base 3/2 (arXiv:2602.21895) | digits a function of a 2-adic class | same failure; it supplied a Walsh pairing identity on the column group, which needs free digits |
| Cobham, Durand, automatic and morphic tools | K morphic (a finite substitution) | K is morphic iff it has a parity lock (released: [parity lock](../../results/structure/parity-lock-morphicity/NOTE.md)); any lock has length ≥ 22,701,074 (released) |
| Ergodic and entropy tools (Hochman, Shmerkin, entropy increase, dimension) | act on the forward stationary measure, or need positive entropy and an affine structure | the target concerns backward eigenmeasures; the column change of variables is not affine for any group law; lower bounds for the entropy of ancestor histories do not see the density (§2.1) |
| Rudolph-type ×2×3 rigidity | a second commuting action, positive entropy | no second commuting action, and every invariant measure on the smooth shift has zero entropy; the {1,3} analogue is a counterexample to the soft statement |
| 2-lifts and spectral tools (Bilu–Linial, Marcus–Spielman–Srivastava) | freedom to choose the signing | K's signing is prescribed (§2.6) |
| Strong ergodicity, (τ), Abért–Elek (arXiv:1005.3188) | a property (T) or (τ) source, or arithmetic structure | gives only an equivalent form of (H); Γ has no (T) |
| Arithmetic expanders (Bellaterra, Aleshin) | finite-state automata over an arithmetic base | Γ is infinite-state and not arithmetic |
| Lindenstrauss–Varjú | Euclidean Fourier analysis for the gap | the missing piece is exactly the k-step gap of §2.6 |
| Eigenvalue criteria for substitutive and S-adic systems (arXiv:0801.4619, 1208.3348, 1504.00067) | tower masses bounded below, properness | K's hierarchy has 2^{n+1} types and is not proper; the surviving iff-form restates the split question (§2.2) |
| S-adic unique ergodicity; cumulative matching of Arbulú–Durand–Espinoza (arXiv:2307.10663) | products of positive matrices; or a non-summable common part | complementary matching on K's blocks vanishes for all gaps n < 3m, so it survives only with geometric depth gaps, as a scale-free matching statement *(computed, rigorous for m ≤ 6)* |
| Cocycles, skew products and energy (Schmidt essential values, Ioana superrigidity, odometers) | ergodic single transformations, germ cocycles, nonnegative certificates | the cocycle is not a germ cocycle; no nonnegative certificate exists; the line converts its target to power-saving L² discrepancy of the expansion words and stops (see the [energy record](../energy-line/NOTE.md)) |
| Signed Cheeger inequalities (Atay–Liu, arXiv:1411.3530) | lower bounds on frustration | equivalent to Wall 1; cycle-packing lower bounds tend to 0 |
| Kesten–Stigum, cascades, quenched local limit theorems | independence across levels, or aperiodicity | no fresh randomness per level; aperiodicity is the target |
| Bratteli / AF models and dimension groups | a faithful positive model | the naive AF model has spurious states; freeness and no finite factors are already known (Cassaigne–Henry; Mitchell–Walton–Whittaker) |

## 4. What is proved on the way

**Strongest unconditional numbers.**
- Density of 2s in [0.499975, 0.500025], i.e. within 25 ppm of 1/2 (released: [density bound](../../results/density/density-bound/NOTE.md); computer-assisted).
- Any cutting of [1, N] into o(N) blocks has total |#2 − #1| at most 84.81·10⁻⁶·N asymptotically (released: [block discrepancy](../../results/density/block-discrepancy/NOTE.md)).
- The discrepancy is unbounded: its range exceeds log₂log₂N/6150 (released: [range theorem](../../results/discrepancy/range-theorem/NOTE.md)).
- Any parity lock (equivalently, any morphic presentation of K) has length at least 22,701,074 (released: [parity lock](../../results/structure/parity-lock-morphicity/NOTE.md)). In the same note (data, two independent program sets): among the first 2^28 cuts every pair of a letter and a column of length ≤ 22 occurs, and at least 116,051,921 distinct columns occur, so a morphic K would have at least that many parity columns.
- The variance of the discrepancy over the first Y positions, averaged over Y ≤ N with weights 1/Y, is at least log₂log₂N/30000 (released: [mean square](../../results/discrepancy/mean-square/NOTE.md)).
- Every smooth word of length at most 38 occurs in K, and its lower and upper frequency are within 16 % of Dekking's value (released: [word frequencies](../../results/density/word-frequencies/NOTE.md); computer-assisted).

**Other released results that bear on the walls.**
- [Barrier theorem](../../results/structure/barrier-theorem/NOTE.md) (Barrier U, §2.5).
- [Tile criterion](../../results/density/tile-theorem/NOTE.md): F_j = o(1.49992^j) implies Keane (§2.4).
- [Entropy bound](../../results/entropy/entropy-bound/NOTE.md): at least 9.87 bits per 18 levels in ancestor histories (§2.1).
- [No affine trend](../../results/discrepancy/no-affine-trend/NOTE.md) and [fit-error rate](../../results/discrepancy/fit-error-rate/NOTE.md): fluctuation results; they cannot exclude a wrong density.
- [Information gap](../../results/entropy/information-gap/NOTE.md): a nonergodic symmetric fixed measure would have linearly growing mutual information.
- [Biased fixed laws](../../results/measures/biased-fixed-laws/NOTE.md) and [Hellinger–Markov](../../results/probability/hellinger-markov/NOTE.md): the framework of the biased-component programme.
- [Finite changes](../../results/structure/finite-changes/NOTE.md) and [marked repetitions](../../results/structure/marked-repetitions/NOTE.md): rigidity of smooth words (128 finite-difference pairs; equal columns at least 10 apart, and at least 16 by a computer search).
- [Prefix returns](../../results/returns/prefix-returns/NOTE.md), [packing ratio](../../results/returns/packing-ratio/NOTE.md), [address spectrum](../../results/measures/address-spectrum/NOTE.md), [reversal obstruction](../../results/structure/reversal-obstruction/NOTE.md), [sibling sequences](../../results/relatives/sibling-sequences/NOTE.md).
- [One height](../../results/structure/one-height/NOTE.md): U holds if and only if liminf δ_m = 0, where δ_m is the largest |#2 − #1|/length among the m-fold expansions of a 2 (§2.5).
- [Rate and morphicity](../../results/structure/rate-and-morphicity/NOTE.md), [one mean](../../results/structure/one-mean/NOTE.md) and [local comparison](../../results/structure/local-comparison/NOTE.md): what would follow from a rate at which the biases of the two sides of a cut approach each other. No rate is proved.
- [Odometer dichotomy](../../results/structure/odometer-dichotomy/NOTE.md): either some ergodic law on the smooth sequences is invariant under exchange of the letters, or every ergodic law has the 2-adic odometer as a factor (§2.2).

**Tools that worked and may be useful elsewhere.** No Pisot number lies in [1.499, 1.501] (known, via Hare–Mossinghoff; used in the released [fit-error-rate](../../results/discrepancy/fit-error-rate/NOTE.md) note); the exact identity P(n) = (3n + d(n))/2 and its iterate; the locked–free–free exclusion *(refereed)*; certified dual linear programs on the column graph (the 25 ppm and 84.81 ppm results).

## 5. Conditional reductions that passed a referee

Each line gives the reduction, its status, the hypothesis it needs, and the wall that hypothesis is.

| Reduction | Status | Hypothesis | Wall |
|---|---|---|---|
| Tile criterion: F_j = o(1.49992^j) ⇒ every invariant measure on X is balanced, so Keane | released ([tile theorem](../../results/density/tile-theorem/NOTE.md)) | a sub-1.5 growth rate for maximal smooth-tile discrepancy | O13 (it implies U, so also Barrier U) |
| Multiscale score test: frequency error ≤ 25·E(1 − Z/T)₊ + 56.40/√T ppm; Z → ∞ in probability ⇒ Keane; a θ-fraction of passing paths ⇒ 25(1−θ) ppm | refereed, not released | the score Z (accumulated last-phase ambiguity in K's columns, harmonically weighted over scales) escapes every threshold, or does so with probability θ | O8 in last-phase form; O14 is removed. Gives partial credit, which no earlier route did |
| Rate-free test: if positive mass passes every fixed-depth complementary-coverage test, the fair model is an ergodic component of a prefix limit and 1/2 is an accumulation value of the frequency; if the newest row passes with probability → 1 for every prefix limit, Keane | refereed, not released | coverage of K's columns at every fixed depth | O8 (ergodicity of the fair model); the newest-row form is component symmetry, stronger than Keane |
| Keane ⟺ the 1212/2121 orientation current (Pomeau's four-letter irreversibility indicator) vanishes on the prefix limits of an explicit smooth sequence Z = IK; all smooth measures balanced ⟺ all have zero indicator | released ([smooth hull](../../results/structure/smooth-hull/NOTE.md), (1.4) and Theorem 1.6) | vanishing of a third-order time-reversal statistic | an equivalence, not a narrowing; any proof needs unbounded depth (coherence) |
| Locked–free–free is impossible on a biased ergodic chain; free share ≤ 1/2 + O(1/k) | refereed | — | sharpens O14; does not remove the rate |
| Two fair-model statements, (H1) a growth bound V_i ≤ ρ^{i+o(i)} on level fluctuations, ρ < 9/4, and (H2) subexponential multiplicities, exclude bias | refereed | (H1), (H2) | (H1) implies Wall 1; (H2) is O8 |
| Phase-key reduction: Keane ⇐ realised phase keys over-occupied by at most poly(s) on typical ancestries | refereed | (C), a pointwise flatness of realised keys | O8; fails for {1,3}, stronger than Keane |
| Regular bias ⇒ finitely many linked trajectories cover 1 − ε; any positive diffuse fraction of block sums excludes regular bias | refereed | aperiodicity in measure of K's block sums | O8 (averaged) |
| Two-depth long returns ⇒ 3/2 is an accumulation slope, and K is not morphic | refereed | positive joint return fraction at two separated depths | O8 in return-time form |
| A cancellation inequality across separated intervals, \|ΣY\|/N ≤ exp(−Σa_j) + 3H_J/2N | refereed | a constant-mode loss bound | O8 and Barrier U (stable under sparse edits) |
| The biased-component chain (ten steps) | refereed step by step; see the [biased-component record](../biased-component/NOTE.md) | a regular biased slope | ends at coherence at unbounded depth |

Unrefereed reductions recorded for completeness: the energy target ⟺ a scalar resolvent bound (R); (R) ⟸ a long-interval charge-parity bound, and separately (R) ⟸ an even–odd match bound, which restates power-saving L² discrepancy *(in-house; [energy record](../energy-line/NOTE.md))*; Tao-type offset separation ⟸ local column separation (LC) *(in-house)*; a fourth-moment criterion liminf (12/17)^m F_m = 0 ⇒ balance under a canonical trace, with the threshold raised to about 1.4999 by a known uniform density bound *(in-house)*.

## 6. Open targets, each mapped to its wall

1. **Last-phase information (O8).** Show that the multiscale score Z of §5 tends to infinity in probability along K, or that a fixed fraction θ > 0 of paths escapes every threshold (the latter gives 25(1−θ) ppm). For the θ-form it suffices that κ ≳ 1/log s on a fixed fraction of site–scale samples; the fair-coin model gives κ of order (9/8)^s *(refereed)*.
2. **Collision exponent (O8).** Prove β₂ > 1.00027 for the collision decay of K's realised parity columns (this would give non-morphicity; *in-house* reduction). Data: β₂ ≈ 2.70.
3. **Local column separation (O8).** limsup_n (1/n)·E log₂|F_n| < about 0.0825 for K's local column fibres *(in-house reduction; data show a loss of 0.0002–0.002 per level)*.
4. **Lock-prediction rate (O14).** On every biased ergodic derivative chain, a level-uniform polynomial rate of predicting locked letters from finite windows; combined with a frequency exponent β > 1.855 it excludes bias *(in-house)*.
5. **Depth budget (O13).** Show E(d, M) → 0 for every M (for M = 0 this is u_d → 1/2, which is equivalent to target 6 and would follow from Chvátal's Conjecture 1), or F_j = o(1.49992^j) for smooth tiles.
6. **Uniform balance U (Barrier U).** Every invariant measure on the smooth shift has mean 3/2; equivalently every approximate self-reader is balanced.
7. **Wall 1.** sup_L ‖A^{τ_L}‖/3 < 1 for the signed cubic operators of Γ.
8. **Wall 2.** S_m(m) = o((9/8)^m) for the three-map semigroup.
9. **Power-saving L² discrepancy (coherence at unbounded depth; energy line).** Stationary mean-square window discrepancy of the expansion words at most H^{1+δ} with δ < 0.445 (K's data look square-root) *(in-house)*.
10. **The biased-component programme's last step (coherence).** A uniform estimate of a frequency realised at one exact ray; see section 5 of the [biased-component record](../biased-component/NOTE.md).
11. **Non-morphicity (I).** K has no parity lock. Keane implies (I) (released: [parity lock](../../results/structure/parity-lock-morphicity/NOTE.md), Appendix A). Whether (I) implies Keane is open. It does if 2 has a uniform frequency in K ([finitely many subsystems](../../results/structure/finitely-many-subsystems/NOTE.md), Theorem 8), or under a rate of cancellation at one cut ([rate and morphicity](../../results/structure/rate-and-morphicity/NOTE.md), Theorem 1); neither hypothesis is known.

## References
- V. Chvátal, Notes on the Kolakoski sequence, DIMACS Technical Report 93-84 (1993).
- J. Cassaigne, R. Henry, The complexity of smooth words over binary alphabets, preprint arXiv:2603.10733.
- A. Della Corte, Kolakoski sequence: links between recurrence, symmetry and limit density, arXiv:2002.08306 (parity histories).
- T. Tao, Almost all orbits of the Collatz map attain almost bounded values, Forum Math. Pi 10 (2022) e12, arXiv:1909.03562.
- S. Akiyama, C. Frougny, J. Sakarovitch, Powers of rationals modulo 1 and rational base number systems, Israel J. Math. 168 (2008); S. Akiyama, V. Marsault, J. Sakarovitch, arXiv:1706.08266; V. Marsault, J. Sakarovitch, arXiv:1403.5190.
- X. Bressaud, F. Durand, A. Maass, arXiv:0801.4619.
- M. Abért, G. Elek, Dynamical properties of profinite actions, Ergodic Theory Dynam. Systems (2012), arXiv:1005.3188.
- Y. Bilu, N. Linial, Constructing expander graphs by 2-lifts and discrepancy vs. spectral gap, Combinatorica (2006), arXiv:math/0312022.
- F. Atay, S. Liu, arXiv:1411.3530.
- F. Arbulú, F. Durand, B. Espinoza, arXiv:2307.10663.
- Y. Pomeau, J. Physique 43 (1982) 859.
- The released results of this repository linked above.
