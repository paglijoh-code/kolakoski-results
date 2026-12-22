# Kolakoski results

Verified results on the Kolakoski sequence K = 1, 2, 2, 1, 1, 2, 1, 2, 2, 1, … (the unique sequence over {1, 2},
starting with 1, that equals its own run-length sequence). Most of them bear on Keane's question: does K have
density 1/2? That question remains open.

**Author:** Johnny Paglino.

**How these results were made.** Every result here was discovered with AI research tools, directed by the author.
The proofs were checked by independent blind AI referees, and the computations were rerun. Each note says in its
status paragraph what was refereed, and marks what is only sketched, what is imported from elsewhere, and what was
added for readability without a referee seeing it. Each computer-assisted folder has a `check.sh`. Where the full
computation is long, `check.sh` runs a reduced version; the folder's `README.md` or the script says which, and the
outputs of the full runs are in the folder. Treat the notes as preprints: corrections are welcome as GitHub issues.

**Layout.** Each `results/<topic>/<result>/` folder holds:
- `NOTE.md`, the statement and proof, with the results it imports named;
- `code/` and `check.sh`, if the result is computer-assisted;
- `CHANGELOG.md`.

Conditional records of unfinished work live separately in `programme/` (see the end of this page); they are not results.

## Results, in order of importance


### Headline results

Start here. Each one stands alone.

1. **[The discrepancy of K is unbounded](results/discrepancy/range-theorem/NOTE.md)**: The difference between the number of 2s and 1s among K's first N terms is unbounded; its range exceeds log₂log₂N / 6150. To our knowledge the first unconditional growth result of this kind for K; a preprint by C. Liu and C. Liu, dated two days later, shows (with no stated rate for the range) that large local differences occur at a positive proportion of all places.
2. **[Density of 2s within 25 ppm of 1/2](results/density/density-bound/NOTE.md)**: 0.499975 ≤ liminf ≤ limsup ≤ 0.500025 for the frequency of 2s (computer-assisted). Improves the best previously published bound.
3. **[Parity lock is equivalent to morphicity](results/structure/parity-lock-morphicity/NOTE.md)**: K is morphic exactly when every long enough factor occurs at only one parity (a lock). If K is not morphic, it has infinitely many branching pasts and factor complexity more than n log₂n − 2.028n for every n, and at least 2.46·n ln n for large n (the second uses a published computer-assisted frequency bound). Whether or not K is morphic, the complexity is at least 8n − O(1) (computer-assisted). Any lock has length at least 22,701,074 (computer-assisted). If some tail of K is built by periodic filling (a Toeplitz sequence), then K is morphic.
4. **[MacAulay's conjecture on run-length decoding groups](results/structure/macaulay-conjecture/NOTE.md)**: For every n and every letter pair p, q with p + q odd, the group of n-fold iterated run-length decoding equals MacAulay's explicit recursive group, which proves Conjecture 1 of arXiv:2605.14234. Hence its order is 2^⌈(2ⁿ+3n)/6⌉. The proof uses MacAulay's inclusion and order formula. Moreover the closures of these groups for all pairs are conjugate to one closed group, which has a dense, finitely generated, amenable subgroup. The pair 1, 2 is the Kolakoski case.

### Major results

Solid results about K, each with its own note.

5. **[An entropy lower bound for K's ancestor histories](results/entropy/entropy-bound/NOTE.md)**: Take a uniformly chosen site among the first N letters and record a finite label of its ancestor at every 18th level. The joint law of these labels has Rényi-3 (so Shannon) entropy at least 9.87 bits per observation, up to an additive constant (computer-assisted; uses results 2 and 10). We know of no earlier entropy lower bound of this kind for K.
6. **[No affine trend fits K, not even locally](results/discrepancy/no-affine-trend/NOTE.md)**: P(n) is the sum of K's first n terms. For every M there is an L such that, for every line, P drifts more than M from its slope within L steps, from a positive proportion of starts. Counts of words of length ≤ 3 do the same. P's mean log-drift (starts i ≤ N weighted by 1/i) also diverges, even with refitted slopes. At slope 3/2, the first statement and an upper-limit form of the last are Liu and Liu's.
7. **[A growth rate for the mean square of the discrepancy](results/discrepancy/mean-square/NOTE.md)**: The variance of (number of 2s − number of 1s) over the first Y positions, averaged over Y ≤ N with weights 1/Y, is at least log₂log₂N / 30000 for every N ≥ 2. The range theorem bounds extreme values; this bounds an average of squares. That the average is unbounded, without a rate, is also proved in result 6. Lengths Y with large variance occur in long enough windows at every scale.
8. **[Exact prefix returns](results/returns/prefix-returns/NOTE.md)**: An exact formula for the prefix-return function R(n), with R(n) > 1.25·10⁸·n for n > 99,667 (computer-assisted: a scan of 7·10⁸ cuts and a separate bound on the prefix sums), and ice(K) = 16/9.
9. **[A barrier theorem for self-reading proofs](results/structure/barrier-theorem/NOTE.md)**: Uniform balance of all smooth words is equivalent to balance of every word over {1, 2} that has no run longer than 2 and reads itself correctly off a density-zero set. So any argument for the balance of K that applies to all such words proves the stronger statement.
10. **[Block discrepancy at most 85 ppm](results/density/block-discrepancy/NOTE.md)**: For any cutting of [1, N] into o(N) consecutive blocks, the total block imbalance Σ|#2 − #1| is at most (84.81·10⁻⁶ + o(1))·N (computer-assisted: the search behind result 2 and a sign certificate; v2; v1 had 87.92).
11. **[Fit-error rate for K's prefix sums](results/discrepancy/fit-error-rate/NOTE.md)**: Let P(x) be the sum of K's first x terms and t = ⌊(log₂N)^0.58488⌋. For all large N and every slope b at once, the range (maximum minus minimum) of P(x) − bx over 0 ≤ x ≤ N is at least t·|b − 3/2|. So the best line of slope b, with its intercept fitted, has maximum error at least t·|b − 3/2|/2. With the slope fitted as well, the error still tends to infinity. (Uses a preprint of Cassaigne and Henry, including its computer-assisted frequency bound.)
12. **[Long complementary factor pairs would make K non-morphic](results/structure/reversal-obstruction/NOTE.md)**: Write C for exchanging 1 and 2 and R for reversal. If K has finitely many parity columns, say V (equivalently, K is morphic), it has no factor pair w, CRw with |w| ≥ 4^(V+1) and no pair w, Cw with |w| ≥ 2^(V+2). So one pair of either kind at each of infinitely many lengths would make K non-morphic. If the factors of K are closed under C, or under CR, this also follows from known results.
13. **[Finite changes in the smooth shift](results/structure/finite-changes/NOTE.md)**: Up to a common translation, exactly 128 unordered pairs of distinct two-sided smooth words differ at only finitely many sites. Each of these differences spans at most 25 sites and changes at most 9. If the right tails may agree after a shift, there are 272 pairs in all (computer-assisted enumeration). For factors of K: long equal flanks around a difference force the centres onto this finite list. If K is morphic its hull holds at most 3 of the 128.
14. **[Marked repetitions in smooth words](results/structure/marked-repetitions/NOTE.md)**: Columns are Della Corte's parity histories. Two cuts of K (or of any two-sided smooth word) with equal columns are at least 10 apart, and at least 16 apart by an exhaustive computer search; no marked square occurs; marked repeats obey an explicit gap bound; and if two different words of equal length at least 5 have equal columns at both ends, then after any number of expansions no factor common to both, columns included, leaves at most two letters uncovered at each end. Partial steps towards Della Corte's open conjectures.
15. **[Invariant measures of the smooth Kolakoski hull](results/structure/smooth-hull/NOTE.md)**: An involution turns Keane's question into the vanishing of Pomeau's time-reversal indicator along an explicit smooth sequence. The note also gives an exact discrepancy transfer under the derivative and shows that every ergodic measure on the smooth hull other than Dekking's is singular to it. In the ergodic decomposition of Dekking's measure, the type-0 laws other than that measure itself have total mass zero. The hull has one ergodic measure or infinitely many. None of these results bounds the density.
16. **[The Kolakoski run-length decoding group](results/structure/group-structure/NOTE.md)**: G contains Z², so it is not virtually free, and it is weakly regular branch. Whether it is amenable is open; if it is not, it is just non-amenable, since every proper quotient is virtually abelian. The note also gives explicit bounds on the return probabilities of the simple random walk (independent steps, each of A, A⁻¹, B, B⁻¹ with probability 1/4) and an exact dimension law for the harmonic cocycles on its level modules.
17. **[A zero-or-one-half dichotomy for four guesses](results/density/four-guess-dichotomy/NOTE.md)**: Sample a site uniformly in a late row of K, hide three phase bits of an ancestor tile and allow four guesses. Either the miss rate is 1/2 for every fixed selector (row limit first, then depth), or for every ε > 0 some selector of positive mass has miss rate at most ε along a sequence of rows. The first holds exactly when Dekking's measure is ergodic and K is generic for it. This is open; a charge-weighted version implies Keane's conjecture.
18. **[If K misses a phase type, every ergodic law or its derivative has a parity marker](results/structure/omission-markers/NOTE.md)**: If K misses a typed key of depth h (which happens if Dekking's conjecture fails), every factor of K has rank at most 2^h − 2. Then every ergodic shift-invariant law on K's hull, or its derivative, has a parity marker, every minimal subsystem carries a continuous parity lock at one of two adjacent levels, and a unique minimal subsystem forces K to be morphic (the last step by entry 3).
19. **[A self-reader barrier for Dekking's conjecture](results/structure/self-reader-barrier/NOTE.md)**: Self-readers over {1, 2, 1+2^s} can agree with K on any prefix and share many of its structural properties, yet in every late row linearly many cuts of each seed share one parity ray, at every depth. Others have a small permanent bias. So a proof of Dekking's or Keane's conjecture by these routes must use a property that fails for these words; the only clause of K's rule they break is that every odd run value is 1.
20. **[A zero-one law for opposite-parity repeats, and Dekking's conjecture](results/structure/dekking-zero-one/NOTE.md)**: Expand a 2 again and again with adversarial colours, and score how often a block around a path of descendants recurs at the opposite parity. The guaranteed score Γ is either 0 or 1. Γ = 1 would imply Dekking's conjecture (every smooth word occurs in K); no converse is known, and which value holds is open. Later sections reformulate the question through complexity, palindromes, growth rates and entropy, and describe what a counterexample would look like.
21. **[Over two odd letters there are more smooth words than conjectured](results/relatives/odd-alphabet-complexity/NOTE.md)**: Cassaigne and Henry, following Sing, conjecture that the number p(n) of smooth words of length n over {a,b} has order n^ρ, ρ = log(a+b)/log((a+b)/2). For a and b both odd this fails: p(n)/n^ρ → ∞, and over {1,3}, where ρ = 2, p(n) ≥ n^2.0025/130. The proof uses their tree of bispecial words. Over even alphabets the conjecture is their theorem; over {1,2} and other mixed alphabets it stays open, so nothing follows for K.

### Supporting and technical results

Conditional criteria, frameworks, a general probability tool, and results about relatives of K.

22. **[Weighted Hellinger variation forces Markov marginals to converge](results/probability/hellinger-markov/NOTE.md)**: A general Markov-chain theorem found in this project: if Σ s·D_s < ∞ (D_s the squared Hellinger distance of consecutive marginals), the marginals converge in total variation to an invariant law, with a maximal inequality; the weight is sharp. The Fejér weight and the case of a known invariant law were known.
23. **[Information gap for a nonergodic symmetric measure](results/entropy/information-gap/NOTE.md)**: If the symmetric fixed measure were nonergodic, the mutual information would grow at least linearly (≥ 0.4591 n). Also an exact formula for the reverse branch entropy.
24. **[Address spectra dilate by 3](results/measures/address-spectrum/NOTE.md)**: For complement-symmetric ergodic laws the sorted address spectrum dilates by exactly 3.
25. **[Packing ratio of returns](results/returns/packing-ratio/NOTE.md)**: Almost surely r = R = C/c with R > 4.1029. Every double has ratio at least 3.0144 (computer-assisted). An exponential alternative, and A > 7/2.
26. **[A tile-discrepancy criterion for Keane's conjecture](results/density/tile-theorem/NOTE.md)**: If the maximal smooth-tile discrepancy satisfies F_j = o(1.49992^j), then K has density 1/2. Exact C₃₃ = 2.05022.
27. **[When a regular biased fixed law exists](results/measures/biased-fixed-laws/NOTE.md)**: A regular biased fixed law exists if and only if some double root satisfies three explicit conditions; includes a three-edge lemma. This is a conditional framework.
28. **[Sturmian and tier-3 sibling sequences](results/relatives/sibling-sequences/NOTE.md)**: 63 relatives of K (8 Sturmian, 55 tier-3) satisfy the inheritance hypothesis.
29. **[A three-letter self-reader with a measurable but not continuous lock](results/relatives/self-reader-control/NOTE.md)**: A computable word over {5, 10, 15} that equals its own run-length sequence, with zero entropy and a measurable parity lock but no marker. The phenomenon is known for other zero-entropy systems; this is a literal self-reader. It shows that exact self-reading plus a measurable lock does not force a continuous lock, so a proof for K must use more (for K the run colour is forced).
30. **[Does K contain every smooth word? Reductions to opposite-seed counts](results/structure/dekking-chain/NOTE.md)**: If K misses a typed phase key, some key multiplicity grows exponentially in the depth. That multiplicity equals, up to a factor linear in the depth, the number of cuts that share all phases but continue with different letters. So a subexponential bound for this count, or for an equivalent determinant sum, would show that every smooth word is a factor of K. No such bound is known.
31. **[Conditional criteria for Keane's question](results/measures/keane-criteria/NOTE.md)**: An explicit inequality for the fair expansion that makes Dekking's measure ergodic; that measure is ergodic exactly when a positive mass of its components is reversible; and tests, by counting switches of a hidden phase bit, for every smooth word to occur in K and for density 1/2. None of the hypotheses is known to hold for K.
32. **[The contact set of the minimal tile-length problem](results/returns/contact-set/NOTE.md)**: Among all colour choices, which expansions of a 2 stay shortest? Candidates for the limit ("contacts") must begin, up to reflection, with one of three 8-letter words; the natural self-similar candidate is excluded; and the normalised minimum satisfies c_* < 0.4988177962 (computer-assisted). Whether c_* > 0, and whether there are finitely many contacts, is open.
33. **[Balance along one tower of the Kolakoski recursion](results/measures/one-ray/NOTE.md)**: Fix one infinite choice of colours (a ray) and expand a 2 for ever. For almost every ray, under a length-weighted law, every long prefix of a row has nearly the same balance as the whole row. If full rows are balanced on every ray, the shortest and longest expansions grow at the same rate 3/2. K is one exceptional ray, so this does not settle Keane's question; over {1, 3} the same prefix statement holds while balance fails for almost every ray.
34. **[The size of windows under Dekking's law](results/measures/dekking-law/NOTE.md)**: Dekking's law μ on the smooth sequences gives the window x₋ₙ…xₙ of a typical x probability n^(−e+o(1)), 2.7095 < e < 2.7096. How often does this window occur in x itself? Either μ is ergodic and the frequency has the same exponent e, or it is not and the exponent is below 1.8624; which holds is open. Also exact results on matches between independent samples and on minimal forbidden words. Nothing follows for K.
35. **[A long smooth word has at most three predecessors of each length](results/structure/three-predecessors/NOTE.md)**: If v is smooth and |v| ≥ C·n^1.26, at most three words u of length n make uv smooth, and three is best possible. The bound also holds for factors of K. This is proved by hand; a published computer-assisted frequency bound lowers the exponent to 1.00027. Consequences: a count of follower sets, and the number of bits needed to decide whether two words concatenate. Nothing follows for the density or recurrence of K.
36. **[Distal factors of finite covers of the smooth Kolakoski shift](results/structure/finite-covers/NOTE.md)**: Take m copies of the full Kolakoski shift and let the shift permute the sheets continuously. Every minimal distal factor of the result is a finite cycle, of order dividing m, and the largest order is read from one explicit finite graph. The graph method works over run lengths p, p+1 and fails when they differ by 2 or more. Nothing follows for K itself, its density, or Dekking's conjecture.

## Research programme (conditional)

Records of approaches that have not (yet) produced a result: what a counterexample would have to look like,
what is proved along the way, the dead ends with their reasons, and the open steps. Nothing in this section proves
or disproves Keane's conjecture. Published so that others need not repeat the computation.

- **[The biased-component programme](programme/biased-component/NOTE.md)**: the structure a regular failure of
  Keane would need, step by step with referee status; the morphic case under a parity lock; seven dead ends;
  tools; five open steps. Frozen 19 December 2026; the final version records why every route ends at the same step.
- **[A map of the walls](programme/walls/NOTE.md)**: the obstructions every approach in this project has ended at, each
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
