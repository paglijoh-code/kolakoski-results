# Kolakoski results

Verified results on the Kolakoski sequence K = 1, 2, 2, 1, 1, 2, 1, 2, 2, 1, … (the unique sequence over {1, 2},
starting with 1, that equals its own run-length sequence). Most of them bear on Keane's question: does K have
density 1/2? That question remains open.

**Author:** Johnny Paglino.

**How these results were made.** Every result here was discovered with AI research tools, directed by the author.
Each proof was checked by an independent blind AI referee. Every computation was rerun, and each folder's
`check.sh` reproduces it. Each public note was checked line by line against the refereed version, with every
referee repair applied; anything added for readability that the referee did not see is marked in the note. Treat
the notes as preprints: corrections are welcome as GitHub issues.

**Layout.** Each `results/<topic>/<result>/` folder holds:
- `NOTE.md`, a standalone statement and proof;
- `code/` and `check.sh`, if the result is computer-assisted;
- `CHANGELOG.md`.

Conditional records of unfinished lines of attack live separately in `programme/` (see the end of this page); they
are not results.

## Results, in order of importance


### Headline results

Start here. Each one stands alone.

1. **[The discrepancy of K is unbounded](results/discrepancy/range-theorem/NOTE.md)**: The difference between the number of 2s and 1s among K's first N terms is unbounded; its range exceeds log₂log₂N / 6150. The first unconditional growth result of this kind for K.
2. **[Density of 2s within 25 ppm of 1/2](results/density/density-bound/NOTE.md)**: 0.499975 ≤ liminf ≤ limsup ≤ 0.500025 for the frequency of 2s (computer-assisted). Improves the best previously published bound.
3. **[Parity lock is equivalent to morphicity](results/structure/parity-lock-morphicity/NOTE.md)**: K is morphic exactly when every long enough factor occurs at only one parity. Otherwise there are infinitely many branching pasts and the factor complexity is at least 8n. Version 2: a factor of length 22,701,073 occurs at both parities, so any lock has length at least 22,701,074 (computer-assisted). Version 3: if K is not morphic, its factor complexity is at least 2.46·n ln n for large n.
4. **[MacAulay's conjecture on run-length decoding groups](results/structure/macaulay-conjecture/NOTE.md)**: For every n and every letter pair p, q with p + q odd, the group of n-fold iterated run-length decoding equals MacAulay's explicit recursive group, which proves Conjecture 1 of arXiv:2605.14234. Hence its order is 2^⌈(2ⁿ+3n)/6⌉, and the first-level stabiliser is a fibre product over a dihedral group. The pair 1, 2 is the Kolakoski case.

### Major results

Solid results about K, each with its own note.

5. **[An entropy lower bound for K's ancestor histories](results/entropy/entropy-bound/NOTE.md)**: The joint law of K's ancestor-history labels has Rényi-3 (so Shannon) entropy at least 9.87 bits per observation. We know of no earlier entropy lower bound for K.
6. **[No affine trend fits K's prefix sums](results/discrepancy/no-affine-trend/NOTE.md)**: For every real β, P(n) − βn is unbounded.
7. **[The mean square of the discrepancy is unbounded](results/discrepancy/mean-square/NOTE.md)**: The variance of (number of 2s − number of 1s) over the first Y positions, averaged over Y ≤ N with weights 1/Y, is at least log₂log₂N / 30000 for every N ≥ 2. The range theorem bounds extreme values; this bounds an average of squares. Lengths Y with large variance occur in long enough windows at every scale.
8. **[Exact prefix returns](results/returns/prefix-returns/NOTE.md)**: An exact formula for the prefix-return function R(n), with R(n) > 1.25·10⁸·n for n > 99,667, and ice(K) = 16/9.
9. **[A barrier theorem for self-reading proofs](results/structure/barrier-theorem/NOTE.md)**: Uniform balance of all smooth words is equivalent to balance of every word that reads itself correctly off a density-zero set. Any proof that uses only edit-stable consequences of self-reading proves the stronger statement.
10. **[Block discrepancy at most 85 ppm](results/density/block-discrepancy/NOTE.md)**: For any cutting of [1, N] into o(N) consecutive blocks, the total block imbalance Σ|#2 − #1| is at most 84.81·10⁻⁶·N asymptotically (v2; v1 had 87.92).
11. **[Fit-error rate for K's prefix sums](results/discrepancy/fit-error-rate/NOTE.md)**: The best affine fit to K's prefix sums has error at least ⌊(log₂N)^0.58488⌋·|b − 3/2| for every slope b simultaneously (uses a preprint result of Cassaigne and Henry).
12. **[Long complementary factor pairs would make K non-morphic](results/structure/reversal-obstruction/NOTE.md)**: If K has only V parity columns (equivalently, K is morphic), it has no factor pair w, CRw with |w| ≥ 4^(V+1) and no pair w, Cw with |w| ≥ 2^(V+2). One long pair per length would make K non-morphic; the special case of complement-closure was known.
13. **[Finite changes in the smooth shift](results/structure/finite-changes/NOTE.md)**: Exactly 128 pairs of two-sided smooth words differ at finitely many sites (272 if the tails may shift); every difference spans at most 25 sites and changes at most 9. For factors of K: long equal flanks around a difference force the centres onto this finite list. If K is morphic its hull holds at most 3 of the 128.
14. **[Marked repetitions in smooth words](results/structure/marked-repetitions/NOTE.md)**: Columns are Della Corte's parity histories. Two cuts of K (or of any two-sided smooth word) with equal columns are at least 10 apart, and at least 16 apart by an exhaustive computer search; no marked square occurs; marked repeats obey an explicit gap bound; and different parallel words never nearly contain one another after expansion. Partial steps towards Della Corte's open conjectures.
15. **[Invariant measures of the smooth Kolakoski hull](results/structure/smooth-hull/NOTE.md)**: An involution turns Keane's question into the vanishing of Pomeau's time-reversal indicator along an explicit smooth sequence. The note also gives an exact discrepancy transfer under the derivative and shows that every ergodic measure on the smooth hull other than Dekking's is singular to it. Dekking's measure has no type-0 mass in its decomposition, the hull has one ergodic measure or infinitely many, and lift types obey an A1 → P dichotomy. These are structural results; none of them bounds the density.
16. **[The Kolakoski run-length decoding group](results/structure/group-structure/NOTE.md)**: G contains Z², so it is not virtually free; its first-level stabiliser is the full fibre product of two copies of G over D∞ × C₃; G is weakly regular branch over K₀ = H′; and the last-bit-odd level module is two copies of one absolutely irreducible representation. Version 2 adds harmonic cocycles on these modules: an exact dimension law 2^(n−2−d) for the lifted commutator equations, a sign line at full depth, a proof that bounded depth cannot single out the sign class, and an equivalence between fixed-window angle bounds and a uniform spectral gap. Version 3 adds amenability bounds: every proper quotient is virtually abelian, so G is just non-amenable if it is non-amenable; return probabilities are at most exp(−cn^{0.613}); κ_G < 0.1074; and an amenable twin group has a conjugate closure, so closure-only arguments cannot prove non-amenability.
17. **[A zero-or-one-half dichotomy for four guesses](results/density/four-guess-dichotomy/NOTE.md)**: Hide three phase bits of an old ancestor tile and allow four guesses. Either the miss rate is 1/2 for every fixed selector, or some fixed selector of positive mass predicts almost perfectly; the first case holds exactly when K is generic for Dekking's measure and that measure is ergodic. A charge-weighted version of the same finite test would imply Keane's conjecture. Both tests are open for K.
18. **[If K misses a phase type, every ergodic law has a parity marker](results/structure/omission-markers/NOTE.md)**: If K misses a typed key of depth h (which happens if Dekking's conjecture fails), every factor of K has rank at most 2^h − 2. Then every ergodic law on K's hull, or its derivative, has a parity marker, every minimal subsystem carries a continuous parity lock at one of two adjacent levels, and a unique minimal subsystem forces K to be morphic.
19. **[A self-reader barrier for Dekking's conjecture](results/structure/self-reader-barrier/NOTE.md)**: Self-readers over {1, 2, 1+2^s} that agree with K on any prefix, follow K's crossing rule to any fixed depth, use the third value arbitrarily rarely and can have polynomial complexity, yet have linearly many cuts of each next letter on one parity ray at every depth. So a subexponential opposite-seed bound for K (which would give Dekking's conjecture) must use that K's run values are exactly 1 and 2. Also: first returns at depth ≥ 2 are square-free; the largest phase fibre is O(m log N). Version 2 adds a self-reader of the same kind with a prescribed small permanent bias on every interval, so a tile-variance condition for Keane's conjecture cannot be proved from these shared properties either.
20. **[A zero-one law for opposite-parity repeats, and Dekking's conjecture](results/structure/dekking-zero-one/NOTE.md)**: For the single-double score Γ (how often one chain of descendants of a 2 sees its radius-M block at the opposite parity, in the worst orientation), Γ ∈ {0, 1}. Γ = 1 exactly when the only derivative-stationary law on subshifts of the smooth hull is the point mass at the whole hull, a condition between minimality of the hull and Dekking's conjecture, and it implies Dekking's conjecture. Also: an equivalent test with one prescribed marker word per scale; Γ-type density one certified for radii M ≤ 4; and a second criterion, Dekking's conjecture follows if smooth words of length 2^n revisit every n-bit phase fewer than 2^{(1/2−δ)n} times for infinitely many n. Version 2 adds complexity and periodic criteria: if Γ = 0, some minimal subshift of the hull has complexity at most s^1.99 while the hull has at least s^2.5, giving a finite stack test; the hull has a linearly recurrent point iff a finite cyclic graph condition holds; uniform balance excludes every proper minimal derivative-periodic subshift; and the hull is minimal iff no minimal subshift has a continuous eigenvalue −1. Version 3 adds growth rates and palindromes: minimality and related properties become one hitting problem for two maps on binary rays; the hull is minimal iff every minimal subshift has arbitrarily long palindromes; the shortest and longest expansions of a 2 grow at rates λ₋ ≤ 3/2 ≤ λ₊, and λ₋ = λ₊ (open, with exact reformulations including a self-similar measure with exact overlaps) would exclude every proper minimal derivative-periodic subshift; the equivalent entropy inequality is proved for symmetric, regular and low-order Markov laws. Version 4 adds entropy, dimension and the residue of N: the margin of the entropy inequality is an information-dimension deficit minus a relative entropy; λ₊ = 3/2 iff the minimal local exponent of the tower-length measure ν is log 2, and with a published computer-assisted passage bound, 0 ≤ log 2 − d(ν) ≤ 3.48·10⁻¹⁰; every finite orbit of the hitting maps forces eventually periodic parities and has at least 25 rays (exact computation); N holds iff every Palm-fixed law has full support; under equal rates N fails exactly when a minimal derivative-invariant residue exists, and that residue has no centred point, bounded palindromes, infinite polynomial moments of its forcing radius and an error floor; and Weakley's ordering conjecture implies a bounded length ratio. Version 5 sharpens Theorem 7 (with no linearly recurrent point, the number of phase keys at height h grows at least like (1/9)·log₂ h, replacing log h/log log h), corrects one sentence of its proof, and adds necessary properties of the residue: under fast colour guessing almost all of the ancestor-weighted mass escapes to polynomially long tiles; a residue has no derivative-periodic point of period 1 or 2; a continuous colour selector on a periodic cycle is equivalent to a continuous eigenvalue −1; and under slow guessing the error survives revealing the best (1/27)·log₂ k phase strings per height, with at least (1/27 − o(1))·k·log₂ k phase strings occurring at a 2. Version 6 adds the central point and transitivity of residues: the orbit closure of the centred Kolakoski point is the whole hull if and only if Dekking's conjecture holds (which closes a caveat left in version 5, with no reversal assumption); N holds if and only if every letter 2, with any phase string, has descendants of every prescribed finite phase type; and a residue is spatially transitive if and only if it shares arbitrarily long words with its derivative, with a worst-case test on single towers for all residues at once.

### Supporting and technical results

Conditional criteria, frameworks, a general probability tool, and results about relatives of K.

21. **[Weighted Hellinger variation forces Markov marginals to converge](results/probability/hellinger-markov/NOTE.md)**: A general Markov-chain theorem found in this project: if Σ s·D_s < ∞ (D_s the squared Hellinger distance of consecutive marginals), the marginals converge in total variation to an invariant law, with a maximal inequality; the weight is sharp. The Fejér weight and the case of a known invariant law were known.
22. **[Information gap for a nonergodic symmetric measure](results/entropy/information-gap/NOTE.md)**: If the symmetric fixed measure were nonergodic, the mutual information would grow at least linearly (≥ 0.4591 n). Also an exact formula for the reverse branch entropy.
23. **[Address spectra dilate by 3](results/measures/address-spectrum/NOTE.md)**: For complement-symmetric ergodic laws the sorted address spectrum dilates by exactly 3.
24. **[Packing ratio of returns](results/returns/packing-ratio/NOTE.md)**: Almost surely r = R = C/c with R > 4.1029. Every double has ratio at least 3.0144 (computer-assisted). An exponential alternative, and A > 7/2.
25. **[A tile-discrepancy criterion for Keane's conjecture](results/density/tile-theorem/NOTE.md)**: If the maximal smooth-tile discrepancy satisfies F_j = o(1.49992^j), then K has density 1/2. Exact C₃₃ = 2.05022.
26. **[When a regular biased fixed law exists](results/measures/biased-fixed-laws/NOTE.md)**: A regular biased fixed law exists if and only if some double root satisfies three explicit conditions; includes a three-edge lemma. This is a conditional framework.
27. **[Sturmian and tier-3 sibling sequences](results/relatives/sibling-sequences/NOTE.md)**: 63 relatives of K (8 Sturmian, 55 tier-3) satisfy the inheritance hypothesis.
28. **[A three-letter self-reader with a measurable but not continuous lock](results/relatives/self-reader-control/NOTE.md)**: A computable word over {5, 10, 15} that equals its own run-length sequence, with zero entropy and a measurable parity lock but no marker. The phenomenon is known for other zero-entropy systems; this is a literal self-reader. It shows that exact self-reading plus a measurable lock does not force a continuous lock, so a proof for K must use more (for K the run colour is forced).
29. **[Does K contain every smooth word? Reductions to opposite-seed counts](results/structure/dekking-chain/NOTE.md)**: If K misses a typed phase key, some key multiplicity grows exponentially in the depth. That multiplicity equals, up to a factor linear in the depth, the number of cuts that share all phases but continue with different letters. So a subexponential bound for this count, or for an equivalent determinant sum, would show that every smooth word is a factor of K. No such bound is known.
30. **[Conditional criteria for Keane's question](results/measures/keane-criteria/NOTE.md)**: An explicit inequality for the fair expansion that makes Dekking's measure ergodic; that measure is ergodic exactly when a positive mass of its components is reversible; and tests, by counting switches of a hidden phase bit, for every smooth word to occur in K and for density 1/2. None of the hypotheses is known to hold for K.
31. **[The contact set of the minimal tile-length problem](results/returns/contact-set/NOTE.md)**: Among all colour choices, which expansions of a 2 stay shortest? Candidates for the limit ("contacts") must begin, up to reflection, with one of three 8-letter words; the natural self-similar candidate is excluded; and the normalised minimum satisfies c_* < 0.4988177962 (computer-assisted). Whether c_* > 0, and whether there are finitely many contacts, is open.
32. **[Balance along one tower of the Kolakoski recursion](results/measures/one-ray/NOTE.md)**: Fix one infinite choice of colours (a ray) and expand a 2 for ever. For almost every ray, under a length-weighted law, every long prefix of a row has nearly the same balance as the whole row. If full rows are balanced on every ray, the shortest and longest expansions grow at the same rate 3/2. K is one exceptional ray, so this does not settle Keane's question; over {1, 3} the same prefix statement holds while balance fails for almost every ray.

## Research programme (conditional)

Records of lines of attack that have not (yet) produced a result: what a counterexample would have to look like,
what is proved along the way, the dead ends with their reasons, and the open steps. Nothing in this section proves
or disproves Keane's conjecture. Published so that others need not repeat the computation.

- **[The biased-component programme](programme/biased-component/NOTE.md)**: the structure a regular failure of
  Keane would need, step by step with referee status; the morphic case under a parity lock; seven dead ends;
  tools; five open steps. Frozen 19 December 2026; the final version records why every route ends at the same step.
- **[A map of the walls](programme/walls/NOTE.md)**: the obstructions every attack in this project has ended at, each
  stated plainly and exactly, with the routes that reached it and what a way past would need; imported methods that do
  not transfer to K, and the step where each fails; refereed conditional reductions and open targets, each mapped to its
  wall.
- **[The tile-energy programme](programme/energy-line/NOTE.md)**: Keane's question as a growth rate for the energy of
  tile discrepancies, followed through five reformulations back to the original cancellation problem. Unrefereed;
  frozen 20 December 2026.
## Citing

Cite a result as: Johnny Paglino, "<title>", kolakoski-results, <folder>, version <tag>,
https://github.com/paglijoh-code/kolakoski-results.

## Licence

Text: CC BY 4.0 (`LICENSE-text`). Code: MIT (`LICENSE-code`).
