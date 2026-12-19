# The biased-component programme for Keane's question: a conditional record

**Author:** Johnny Paglino

**What this is.** A record of one line of attack on Keane's question (does the Kolakoski sequence K have density 1/2?), written so that others can see what has been tried, what is proved along the way, what fails and why, and what is still open. Everything below is **conditional**. It describes the structure that a counterexample to Keane would have to have; the hope is that this structure is eventually shown to be impossible. **No step here proves or disproves Keane's conjecture, and no exit of the programme has been reached.** We make no claim that any statement here is new; we did not search the literature for each one.

**Standing hypotheses.** Steps 2–10 work inside a returning component: a double type e passing (R), (S), (M), with equal means in all residues and 1.499 ≤ b ≤ 1.501 (assumed for an abstract component; true for K's slopes by Chvátal's bounds).

**Status.** Version 5, 19 December 2026. Each step marked *refereed* was checked by one independent blind referee, and the referee's repairs are included in the statement. Steps marked *unrefereed* are reported only as claims. Full proofs exist as the project's refereed working notes; they are long and use internal notation, and cleaned versions will be added to this folder in later versions. Where a step was released as a standalone result, it is linked.

**Disclosure.** This record was produced with AI research tools, directed by the author. Each refereed step was checked by an independent blind AI referee; the referees reran the computations they relied on.

---

## 1. The setting in one page

**Run expansion.** K is the unique sequence over {1,2} starting with 1 that equals its own run-length sequence. Reading run lengths is the *derivative*; its inverse, writing a run of length x_i for each letter x_i with alternating letters, is the *run expansion* τ. A word is *smooth* if all its iterated derivatives are words over {1,2}.

**Slopes and regularity.** The *slope* b of a stretch of K is its letter sum per letter; density 1/2 means b = 3/2. Since K is its own run-length sequence, one expansion multiplies length by about b. A *biased slope* is a limit slope b ≠ 3/2 of K's prefixes. It is *regular* if the window errors of the letter averages are summable on dyadic scales (or, alternatively, a weighted square version of this, see §2, step 1). *Exit 5* of the programme is the statement that **K has no regular biased slope**; it would not settle Keane by itself, but it removes every regular way of failing.

**Types and the tower.** A *full type* at a cut is the letter there together with the infinite ray of future first colours; it determines how the letter expands forever. Expanding a word level by level gives a tower; a biased law of K would give a stationary law on this tower.

**Three lengths.** For a word W: H(W) = |W| (its length), S(W) = sum of its letters = |τW|, and the *geometric length* L(W) = lim b^{−n}|τ^n W|. All three are additive, and L(τW) = bL(W). A *strong pair* is two genuine words (occurring with positive probability) with equal H and equal S but different L; t denotes the difference of their geometric lengths.

**The odd control.** The sequence over {1,3} built by the same self-reading rule genuinely has a biased, regular structure (its growth rate, the real root of x³ − 2x² − 1 ≈ 2.2056, is a Pisot number). Almost every structural statement below also holds for it. **Any argument that would also rule out the {1,3} sequence is wrong.** Each step below records where the {1,3} case differs.

**The other exit.** *(I)*: K has infinitely many parity columns, equivalently K is not morphic ([released](../../results/structure/parity-lock-morphicity/NOTE.md)).

## 2. The reduction chain

| Step | Statement (conditional on a regular biased slope b ≠ 3/2 unless said) | Status |
|---|---|---|
| 1 | A regular biased slope gives an exact fixed law of the run-length derivative; such a law exists **iff** some double type e satisfies three explicit root tests (R), (S), (V) (the "only if" direction uses an imported proposition, see the released note). Under a weighted square variant (W) of regularity, no mass escapes (via a Markov-chain criterion), so the slope's prefix laws are carried by finitely many derivative cycles, and their fixed law has a double type passing (R), (S), (V) and a finite-mean return test (M). | refereed; the criterion and the Markov-chain theorem are released as [biased-fixed-laws](../../results/measures/biased-fixed-laws/NOTE.md) and [hellinger-markov](../../results/probability/hellinger-markov/NOTE.md); the passage from K's slope to a fixed law and the (W) decomposition are in refereed working notes, not yet released |
| 2 | Inside a recurrent component with mean in [1.499, 1.501], in each residue the letter sum, or the number of boundaries one period up, over a lag **disperses** (which one may depend on the residue; the letter sum itself for period one or a finite type graph): it cannot concentrate on finitely many values. Proof idea: concentration would make the growth rate a Pisot number, and there is no Pisot number in that band. | refereed |
| 3 | **Permanent separation.** There are synchronized words of equal length whose geometric lengths differ by arbitrarily much, in any prescribed context (in at least half the residues; all of them for period one or a finite type graph). The {1,3} control cannot do this (its geometric discrepancy is bounded; unrefereed remark). | refereed |
| 4 | **Decoding obstruction.** Pairs equal now can have parent lengths differing by more than any C at each of J earlier levels, and re-parsing changes this by at most 128. So "decode a minimal pair one level up and get a smaller one" fails. | refereed |
| 5 | A minimal pair with two equalities that can be decoded one level up (common letters before and after) leaves exactly one branch: parents with equal parity weights but lengths differing by 2d ≠ 0. That branch passes every forward congruence test (shown with genuine returns joined at one context, with local legality and no sixth powers; these joined products are not shown to occur in the component). **Forward identities alone cannot kill it.** | refereed |
| 6 | **Finite return scheme** (an extra hypothesis): if the returns form a finite primitive substitution, there is a **legal shortening**: when the boundary state repeats at two well-separated levels, both words can be replaced by shorter genuine words with the same differences of H and S and the same t. With one expanding complex pair of conjugates (all other conjugates, and the rational remainders of H and S, contracting), every shortest strong pair has \|t\| ≍ h^a (h its length, a < 1 fixed), and repairing its parent with boundedly many edits must touch a fixed fraction of it (in deep enough sections). Strong pairs do exist in that case. | refereed |
| 7 | **Countable tower** (no finiteness): a *common-copy move* shortens every strong comparison from almost every pair of starting points, keeping every difference; the exceptional starts have summable probability. A deterministic *crossed exchange* (move one start and the other end by the same amount) uses the {1,2} rule and restricts shortest pairs among loops at a common ray (and, after a last-offset repair, pairs at depth 0). Under a delayed common recurrence (D) of return lengths, with no unit-modulus eigenvalue, the clean complex spectrum and (V), a version of step 6's size law holds, c·h^{a−κ} ≤ \|t\| ≤ C·h^{a+κ}, for comparisons whose endpoints lie in a set of large measure. | refereed (gap: inside sections of depth n ≥ 1 the crossed exchange is not shown to keep the new start in the section; at depth 0 it needs the last-offset repair. Closed in a smaller positive section, see step 10) |
| 8 | **Exchanges between coincident rays** (countable, deterministic, no probability). Where the ancestor paths of a start and of the opposite end meet the same ray, the paths below can be swapped; this moves the two endpoints by equal amounts in opposite directions and keeps every difference. If any finite combination of such swaps shortens a loop comparison of length h, a successful one can be certified by checking the two rows within distance C(1+h)^γ of the four endpoints, γ = log(5/3)/log(4/3). Swaps on the two diagonals can cancel substantially only inside a repetition W Q W with a short gap Q. For a minimal pair placed with its starts as close as possible, the whole span is *unbordered* (no proper prefix equals a suffix with the same marks), and so are its run ancestors. Consequence: in any residue where step 3 applies without exception, there are arbitrarily long unbordered loops whose equal-length prefix and suffix differ in geometric length by arbitrarily much, and which none of these swaps shortens. | refereed (one inequality's justification repaired; conclusions unchanged) |
| 9 | **Crossed exchanges settled; records.** For two loops of equal length at one ray, any finite sequence of the step 8 swaps (and of literal crossed exchanges) shortens the pair exactly when a nonempty start of one word equals an end of the other, i.e. when UV or VU is bordered; repeated deletion always ends at the same reduced pair. So swaps cannot dispose of a pair that fails this simple test. Mixed-alphabet facts: two distinct cuts with the same full ray are at least 10 sites apart (a finite exhaustive computation gives 16); two different equal-length words with matching end rays never have one almost entirely inside the other after any number of expansions, and every common block leaves margins growing exponentially with depth. Taking pairs with the largest geometric difference among all of length ≤ h (*records*): they satisfy strict sign tests on every split, and the geometric difference is bounded whenever a single common block in some future expansion covers the shorter of the two expanded words up to a remainder that stays bounded after scaling by (3/4)^depth, so along records that remainder must grow without bound. | refereed (one wording repair) |
| 10 | **Where a record pair first splits.** Expand a record pair repeatedly and look for the first depth at which a boundary of the canonical self-non-overlapping block decomposition falls between the two arm lengths. If that happens at a bounded depth along a family of records, the parent letter counts of certain matched pieces must differ by growing multiples of one fixed vector supported on six types at a single ray, every other type count cancelling exactly, and that same difference must be produced by genuine loops arbitrarily many levels higher. Pure counting (formal circulations) cannot rule this out; genuine words might. If no split ever occurs, one central block must cover the ends of both words at every depth. Also: an exact test for when step 7's crossed exchange stays inside a deep section; it reduces to one label check, which often fails on K, and passes automatically in a smaller section where the root starts a run. | refereed. The smaller run-start section was later shown to be positive and to support the step 7 results (common-copy bound and the two-count returns), with the crossed exchange legal there; in the original section one label check remains |

**Where it stops.** A shortest strong pair may live on the exceptional set of step 7: rare at every depth, but not shown to be absent (strong pairs become rarer with depth, while their existence at each depth is exactly the statement that the rare event has positive probability). Step 8 turns this into a concrete target: a bound, independent of length, on the geometric asymmetry of the unbordered resisting loops of step 8 would contradict step 8 and so exclude the component. No such bound is known, and the referee saw no sign that it is easier than the original question; it is a correct reformulation, not yet progress toward an exit. Step 9 shows the swap side is finished, and leaves two concrete ways to finish: force some record to fail one of its strict sign tests, or show records admit a bounded number of common blocks with controlled end rays. Step 10 splits the question by the depth at which records first split: at bounded depth the obstruction is one explicit count difference that genuine words would have to lift through every height; at unbounded depth a single central block must persist. Neither branch is closed.

## 3. Dead ends, with reasons

These are routes that look natural and are now known not to work as stated.

1. **Free backward descent of a minimal pair.** Decoding a minimal equal-length pair one level up does not give a shorter pair: parent lengths can differ by arbitrarily much, robustly under re-parsing (step 4).
2. **Forward congruences on the branch left by step 5.** Formal products of genuine returns satisfy every forward test, including the next double-cancellation congruence, at every level (step 5). A contradiction must use where words occur, not only their forward arithmetic.
3. **Bounded-piece simulation in the real-secondary regime** costs exponentially many pieces; but this restricts constructions, it does not refute the regime.
4. **Almost-sure shortening.** Shortening typical pairs (step 7) does not by itself reach a shortest pair, which may sit on a null-looking set. Minimal objects need deterministic operations.
5. **Scalar growth data cannot force finiteness.** An explicit countable tower satisfies all the scalar root tests (R), (S), (M), (V) with every moment, yet no return length sequence obeys a linear recurrence. Any proof that a biased component has a finite (or delayed-finite) return structure must use the alternating run rule itself.
6. **Using the finite-flank theorem directly against forced sign patterns** fails (in the real-secondary regime of a finite return scheme): the sign patterns coexist with overlapping witnesses whose common flanks are bounded by a sublinear power of the span, and the finite-flank theorem (from the finite-changes note) needs both flanks long, while the bound here is on the shorter flank.
7. **Numerical searches for a surviving seed.** No circular seed of length ≤ 30 survives the signed deterministic expansion past 23 steps (survival halves per step); consistent with Keane, but no theorem follows.

## 4. Tools that work (and may be useful elsewhere)

- **The geometric length L** and its additivity; the clocks (H after j expansions) and exact prefix exchanges at matched offsets.
- **No Pisot number in [1.499, 1.501]**, used repeatedly to force dispersion and to exclude degenerate spectra.
- **Legal shortening by repeated boundary state** (finite scheme; step 6).
- **Common-copy move** (countable; step 7): two starts sitting in the same copy of a root block jump to a later copy of it; the removed prefixes differ in spelling but have the same length at every expansion depth.
- **Crossed exchange** (countable, deterministic): uses that a single letter and three following letters (not all equal) from the same ray expand so that all but the last site of the first appears at the start of the second, a property of {1,2} that fails for {1,3} (3 and 111 expand to lengths 9 and 7 with a common prefix of only 4).
- **Finite changes theorem** ([released](../../results/structure/finite-changes/NOTE.md)): only 128 pairs of two-sided smooth words differ at finitely many sites.
- **Ten-site separation of equal rays** (step 9): a short case check using the {1,2} run rule; it fails for {1,3}, where all cuts of one parity share a ray.
- **No marked squares** (step 8): in a smooth two-sided row, no word together with its full marks (the ray of future colours at each cut) is a square. This follows from Carpi's bound on squares and makes the displacements at successive contacts superincreasing.
- **Hellinger criterion for Markov marginals** ([released](../../results/probability/hellinger-markov/NOTE.md)).

## 5. Open steps, in order

1. **Show genuine loops cannot lift step 10's six-type difference through every height** (any such argument must use the {1,2} rule: the corresponding count algebra for {1,3} also has nonzero solutions), and handle the unbounded-depth branch; or **force a record (step 9) to fail one of its strict sign tests**, or bound the geometric asymmetry of the unbordered resisting loops of step 8, or find a deterministic shortening inside deep sections valid at every start (the crossed exchange preserves cut rays but not the section's distinguished lift). Either reaches a shortest pair; typical-pair arguments cannot.
2. **A lower bound on the probability of a minimal pair's cylinder**, or a reason a minimal pair must contain a common-copy opportunity below its own scale.
3. **Force a finite-rank recurrence of return lengths, or its delayed form (D), from the run rule.** Dead end 5 shows the scalar data cannot.
4. **Rule out the clean complex and the real-secondary spectra** for a mixed component; in the clean complex case, rule out shortest pairs with \|t\| ≍ h^a.
5. **The morphic case** (see the section below). Show that every cycle of minimal components under a parity lock has period 1 or equal means, so that step 6's tools apply, or exclude the remaining spectral types directly.

## 5a. The morphic case (a parallel line)

K is morphic exactly when it has a finite *parity lock*: some length h such that every factor of length h occurs at positions of only one parity ([released](../../results/structure/parity-lock-morphicity/NOTE.md)); so excluding a lock is exit (I). Assuming such a lock, a refereed note shows:

- K is the letter image of the fixed point of an explicit substitution on a finite set of types (letter, parity column), given by two closed formulas; a lock exists exactly when one explicit walk on columns has a finite orbit.
- The growth rate ρ = lim P^j(N)^{1/j} of the run-length map exists, is an algebraic integer within 2.5·10⁻⁵ of 3/2 (by the released density bound) but not equal to it, and has degree at least 7: for its minimal polynomial f of degree D, 2^D f(3/2) is an odd integer, while one of its factors, 3 − 2ρ, is tiny. So if the frequency of 2s exists, it is ρ − 1, irrational, and not 1/2 (this consequence was already in the project's notes).
- K is recurrent exactly when the type matrix has trace 3 (one explicit third self-reproducing type occurs); in that case the types obey an exact mirror law.
- The tools of step 6 apply when the cycles of minimal components carrying the top growth rate are homogeneous (equal mean at every step of the cycle). This is automatic for cycles of period 1 and open for period ≥ 2.

No contradiction was found. The spectral types not yet excluded are: Salem, one expanding complex pair, one real expanding conjugate, several expanding conjugates, mixed unit-circle cases, a non-semisimple top eigenvalue, and inhomogeneous cycles. The same structure exists for the {1,3} sequence (with a Pisot rate of degree 3), so any contradiction must use the {1,2} alphabet.

## 6. The {1,3} control at each step

| Step | Holds for {1,3}? | Why the {1,2} case differs |
|---|---|---|
| 1 | yes | the criterion is alphabet-free; its three-edge lemma is {1,2}-specific (see row 7) |
| 2 | no | {1,3}'s rate is Pisot; letter sums concentrate there (unrefereed remark) |
| 3 | no | {1,3} has bounded geometric discrepancy (unrefereed remark) |
| 4 | no | the 128 re-parsing bound uses runs of length ≤ 2 |
| 5 | yes | actual {1,3} pairs with equal length and sum and unequal parents exist; the cancellation congruences fail with runs of length 3 |
| 6 | legal shortening applies; the size law is empty | its Pisot unit has a contracting complex pair: no exponent a |
| 7 | the common-copy move works (author's remark); the crossed exchange fails | one-site prefix agreement fails for runs of length 3 |
| 8 | no | {1,3} has a marked square (3131, at index 9), so the separation law behind step 8 fails |
| 9 | the border test holds (it is alphabet-free); the mixed facts fail | in {1,3} equal rays occur two sites apart, and distinct words can be almost contained in one another |
| 10 | the count algebra has a nonzero kernel of the same kind | the six-type support at one ray and the turn and no-triple arguments are {1,2}-specific |

## 7. Unrefereed material and computations

Several further claims from the same rounds were not refereed and are not used above (for example a spectral existence theorem, finite generation of the return module, the last step of an extremum obstruction for unequal growth rates). Numerical pilots (seed survival, two-window coverage, ancestor self-match) all behaved as for independent random types; they are consistent with Keane and are not used as premises.

## References
- V. Chvátal, Notes on the Kolakoski sequence, DIMACS Technical Report 93-84 (1993) (density of 2s between 0.49916 and 0.50084).
- A. Carpi, On repeated factors in C^∞-words, Inform. Process. Lett. 52 (1994), 289–294 (used in step 5: no squares longer than 54 and no cubes in smooth words).
- F. Beukers, *Irrationality and Transcendence* (lecture notes), §5.2, Theorem 5.2.3 and Corollary 5.2.4 (the Baker–Wüstholz consequence used in step 6's cost bound).
- The released results of this repository linked above.
