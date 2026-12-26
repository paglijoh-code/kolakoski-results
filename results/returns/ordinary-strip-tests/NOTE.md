# Recurrence tests from one ordinary copy of an expanded interval

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** Ordinary later copies covering two, three or four expansions from arbitrarily large starts characterize three marked-supply or recurrence properties. A one-expansion test when cut 3 lacks supply identifies the possible roots and implies eventual equality of the finite-occurrence and singleton counts.

**Status.** The multiple-expansion tests were checked by hand. The one-expansion results are conditional on the stated supply hypotheses and use finite root and boundary tests. An independent blind AI reader checked the assembled arguments. The finite separation test was repeated with two programs.

**Disclosure.** These results were discovered with AI research tools, directed by the author.

---

## What the copies test

A later copy means a single strictly later occurrence at an arbitrary distance. No starting history is required to agree in the test itself. Fixed offsets at the right end of a multiple-expansion interval do not change the corresponding equivalence.

For the one-expansion statements let A mean that some initial segment of the history at cut 3 has no later occurrence. The endpoint tests are statements about actual words in K under A.

## Decoding two, three or four expansions

K=122112… is its own list of run lengths. P sums through site x,
λ(x)=P(x)−1, ρ(x)=P(x)+1. Powers denote iteration. The mark at x
is the parity list of x,P(x),P²(x),… . The cut interval [x,y] means
the word K(x,y] on sites x+1 through y. It has supply if for each
finite r it has a copy starting at a cut z>x with the first r bits
of the marks at z and x equal. The cut may vary with r. For x=y
only the bits matter.

Let Rₘ mean that **for arbitrarily large cuts x**, K(x,Pᵐ(x)] has
a later copy. No bound on the shift, parity test or second return
is required. Write H=K₃K₄… .

**Claim.** Each row is an equivalence.

| Test | Necessary and sufficient condition |
|---|---|
| R₂ | [5,5] has supply |
| R₃ | [4,5] has supply |
| R₄ | H is recurrent, meaning each of its words occurs arbitrarily late |

The answers stay the same with λᵐ(x) in place of Pᵐ(x), or with
Pᵐ(x)+L for any fixed positive integer L. The last row leaves open
the distinction between recurrence of H and Dekking's conjecture.

### Removing a level

Pad [u,v] to [λ(u),ρ(v)]. This displays the last letter of run u,
the complete runs u+1 through v and the first letter of run v+1.
The first and last changes in a later copy locate the corresponding
run boundaries. For an empty parent the changes coincide. Read
complete runs to recover the parent word. The first colour gives
the parity of u. Starts stay ordered since λ is strictly increasing.

Thus a later copy with r matching bits at the padded start corresponds
to a later parent copy with r+1 matching bits. Indeed the mark at P(u)
drops the first bit of the mark at u. Crossing the common first
letter from λ(u) to P(u) preserves precision. In general crossing
letter e flips the first bit i and acts on the tail by crossing 1+i
exactly e times by the run rule. This is bijective at each finite
precision by induction. Conversely the first parent bit selects
the colours in padding. Crossing a common prefix also gives supply
on every subinterval of a supplied interval.

Take a later copy of [x,y] with x≥2 and y−x≥2. Put

    λ(u) ≤ x < λ(u+1),       ρ(v−1) < y ≤ ρ(v).

If x≠λ(u) then x=P(u) and the word starts with a double.
Its preceding letter is forced to be opposite at both occurrences.
If y≠ρ(v) then y=P(v) and the final double similarly forces the
next letter. Hence the copy extends at the same shift to the full
padded interval, even for a single double. We have u≥2 and u≤v
since ρ(u−1)≤λ(u)+1<y. The crossing rule preserves any already
matched bits through extension.

Repeat with the recovered parent until its width is zero or one.
The width decreases strictly. Padding adds two sites and at most
two forced extensions were used. If both were used then at least
one complete run was double and contributed a further site.
Thus we get [a,b] with a≥2, b≤a+1, and a later copy matching at
least j bits for j levels removed. The original interval lies in
[λʲ(a),ρʲ(b)]. This whole interval has a later copy by expanding
the match. Its length is at most 3·2ʲ−2 since one step takes
length d to at most 2d+2. Thus j grows without bound with the
original length.

### Which starting intervals reach that far?

Use copies ending at λᵐ(x), the weakest test. Their lengths tend
to infinity with x since the number of twos through x does.
Necessarily

    λʲ⁺ᵐ(a) ≤ λᵐ(x) ≤ ρʲ(b).

Follow the gap from b to λᵐ(a), applying ρ at the left and λ at
the right. While positive it changes from width d with e twos to
d+e−2. Expand in alternating colours starting with 1 for an even
left cut, 2 for an odd one, then strip a site from each end.
Width at least six stays at least six because there is no 111.
Such a gap precludes the display at every depth. For a fixed a
the hardest b to exclude is a+1.

For m≥2 and a≥8 the gap is at least seven since λ²(8)=16
and λ is strictly increasing on integers. For m=2 and a=7 the
smallest gap is (8,13], word 21221, which grows to six. For a=6
it is (7,11], handled below. For m=3 and a=5 the smallest gap
is (6,11], word 12212, which grows to six. For m=3 and [4,4],
or m=4 and [3,4], the gap is (4,8]. Here is the trace including
(7,11].

| Left cut | Word |
|---|---|
| 4 | 1212 |
| 7 | 2212 |
| 11 | 21121 |
| 18 | 21211 |
| 28 | 12112 |
| 43 | 22121 |

The last word grows to six. The first 28 letters are
1221121221221121122121121221. Increasing m or reducing b
only makes the inequality harder by monotonicity. For m=4 and
a=4, λ⁴(4)=11 leaves at least six even for b=5.

Thus R₄ requires a=2. Then λʲ(a)=2 so arbitrarily long prefixes
of H have later copies. The shifts are unbounded along a subsequence
or one fixed shift gives a period. Either gives recurrence of H.
The same conclusion holds whenever a=2 occurs at unbounded depth
in the other tests. Recurrence supplies any fixed interval starting
at cut ≥2 by copying its padded images and decoding.

Otherwise take a fixed surviving pair at unbounded depths, possible
because the list is finite. It has supply. For R₃ it starts at 3
or is [4,5]. Padding [3,3] gives [4,6], so [4,5] has supply in
both cases. For R₂ a start at 4 pads to cover cut 5, a start at 3
has just been treated, and a start at 5 suffices directly.

### Returning the ordinary words

For m=2 use [5,5]. For m=3 use [4,5]. In both cases the gap from
b to λᵐ(a) is (5,8]. Its successive positive words are 212, 212,
121, 11 at left cuts 5, 8, 13, 21. Next the endpoints agree.
Thereafter the surplus ρʲ(b)−λʲ⁺ᵐ(a) grows by at least two per
step. Since P increases by at most two per step on integers,
Pᵐ(x)−λᵐ(x)≤2ᵐ−1 by induction. Hence for x=λʲ(a) and any fixed L
the interval [x,Pᵐ(x)+L] lies inside the padded image for every
sufficiently large j. Supply gives its later copy and x tends to
infinity. For m=4 recurrence of H gives the copies directly. □

**Comparison.** See
[the padded-band and decoding lemmas](../cut-three-marked-defects/NOTE.md)
and the bare-cut-5 classification.
The one-expansion test below
also uses forced double extensions. No occurrence in the three tests
above is asserted.

## One expansion when cut 3 lacks supply

Use K=122112…, P(x) the sum through x, T(x)=P(x)−x the number of twos, λ=P−1 and ρ=P+1. A means some finite prefix of the sequence of parities of Pⁱ(3), i≥0, occurs at no later cut. As in [The three cases when cut 5 has supply](../one-defect/NOTE.md#when-the-empty-cut-5-has-supply), a cut interval [x,z] representing sites x+1 through z has supply if at each finite precision its word has a later copy matching the parities at x to that precision. Roots are maximal supplied intervals of width zero or one among starts ≥4. Let L(x) be the maximal length with an ordinary strictly later copy at cut x, allowing infinity.

Set α=log(4/3)/log(5/3). Under A these are equivalent.

1. For unbounded x the ordinary word K(x,P(x)−3] has a later copy.
2. liminf as x→∞ of max(0,T(x)−L(x))/x^α is zero.
3. Bare cut 5 has supply or at least one root is in the eight-row list in [`root-test.md`](root-test.md).
4. For unbounded x there are supplied intervals [x,z] with z−P(x) tending to positive infinity.

Thus outside (3) there is a constant c>0 with **L(x)≤T(x)−c x^α for all sufficiently large x**. No count hypothesis or bound on defects.

By [The three cases when cut 5 has supply](../one-defect/NOTE.md#when-the-empty-cut-5-has-supply) cut-5 supply gives a chain whose successive intervals eventually overlap. The same holds for each listed root by the recorded traces. Once they meet, the spacing from one end to the next start decreases by at least two at each step. Thus (3)⇒(4)⇒(1)⇒(2).

### Recovering supply from (2)

Choose repeated intervals [x,z] with g=λ(x)−z=o(x^α) along the subsequence, cropping at P(x) if necessary. While x≥72 and z−x≥2, extend one letter at each end that has a double. The later copy shares those letters as triples are impossible. The outermost pairs now change. The extended interval is [λ(u),ρ(v)] for a parent [u,v], possibly empty. The changes identify the last site of run u and first of run v+1. The later copy decodes to a strictly later copy with one extra parity bit by [the padded-band and decoding lemmas](../cut-three-marked-defects/NOTE.md). Transport over a forced letter uses the bijective column walk. P(u) is x or x+1, hence u<x. After t steps the parent copy agrees through t bits.

For parent spacing h=λ(u)−v, the spacing of its padded image is P(λ(u))−P(v)−2. The actual child's spacing is at least as large by containment. For h≥9 this is at least 8+(4/3)(h−8) by absence of 111. Also x≤P(u)≤(5/3)u+2 since 222 is absent. Thus from any depth-t ancestor with start a and spacing h≥9 the original test satisfies

    g ≥ 8+(4/3)^t(h−8),     x+3 ≤ (5/3)^t(a+3).

Stopping at width ≤1 with a≥72 would give h−8≥floor(a/3)−10, a fixed positive fraction of a+3. This contradicts the little-oh estimate since (5/3)^α=4/3 and α<1.

Thus eventually we stop at 36≤a<72 and t tends to infinity. Fix a on a subsequence. If the endpoints are unbounded, crop to λ(a) on a further subsequence to obtain a supplied interval meeting its own padded image. Otherwise fix the interval [a,b] on a subsequence. It has supply by unbounded precision. Its padded images contain the original tests at their respective depths. Its spacings to its own next image never reach nine. Indeed if they did at a fixed age j, monotonicity and the same spacing estimate would give g≥8+(4/3)^(t−j) for t≥j, contradicting the start bound with fixed a.

By the [maximal interval argument](../signed-gaps/NOTE.md#maximal-intervals-and-signed-gaps), this supplied interval lies in a maximal one descending from a root. Only the order and padding steps there are needed. They apply to later copies because the pad map preserves strict start order. Containment persists and only decreases spacing to the next image. Hence the root's positive spacings are bounded too, allowing a finite initial segment. If bare cut 5 lacks supply, cut 4 does also by padding. The [`root-test.md`](root-test.md) then proves (3). □

### Singleton count

Outside (3), for some c′>0 and all large n, all n-words at cuts x≥0 with T(x)≤n+c′ n^α occur just once. For x≥n take c′<c, and for large x<n use L(x)≤T(x)≤x. Each remaining fixed cut has bounded L by the recurrent-suffix obstruction under A (otherwise prefixes at that cut copy arbitrarily deep pads of 3, which decode to forbidden later matches). An earlier copy would itself have a later copy with the same inequality by monotonicity. Hence U(n), the singleton count, is at least the site of the (floor(n+c′ n^α)+1)-st two. No frequency is assumed.

## A bound on the number of roots

Assume A and any equivalent return condition in [One expansion when cut 3 lacks supply](#one-expansion-when-cut-3-lacks-supply). Use the same conventions. Let R count roots. A short defect is a located interval starting at a cut ≥4, of width two or three, lacking supply although each single end deletion has supply. Consecutive maximal intervals make contact when the next start is at or before the preceding end. No assumption on F, U, the number of short defects or the number of roots.

**Claim.** There are at most five roots. Their number is exactly the number of short defects. All sufficiently late pairs of consecutive maximal intervals make contact.

If bare 5 has supply, [The three cases when cut 5 has supply](../one-defect/NOTE.md#when-the-empty-cut-5-has-supply) gives one root and one defect. Otherwise cut 4 also lacks supply. Choose the earliest maximal root J among the eight of [`root-test.md`](root-test.md). Write x for [x,x], x+ for [x,x+1], and T for padding. The possible earlier roots are exhausted by 10 before 11+, since 6+ and 9+ have equal exterior letters and starts are distinct. In that exceptional case the image [14,16] of 10 lies between J=[11,12] and TJ=[16,20], leaving spacings 2 and 0. Every other intervening entry must be a root by order reflection. In each layer between TⁱJ and Tⁱ⁺¹J the images of the previous layer are supplemented only by roots. This covers all later starts.

### Counting insertions

Consider a strip between prescribed entries. Its width is the right entry's starting cut minus the left entry's ending cut. A nonpositive strip admits no root between its entries by strict endpoint order. If inserting any roots into a strip, consider all insertions in that layer at once. Every residual spacing is nonnegative. Each singleton spends one unit of width. Each empty root requires positive spacing on both sides.

A positive spacing of width w gives an image strip of width the sum of its letters minus two. This does not exceed w for w≤3 since 222 is absent. Width four occurs only on an unsplit primary strip, whose widths never increase by [`exceptional.jsonl`](../meeting-defects/expected/exceptional.jsonl), since splitting width four leaves only spacings ≤3.

A strip of positive width d≤4 so obtained allows at most d roots inserted in the present and all later layers combined, counting only its descendants. Prove this backwards from any finite horizon. With no insertion use nonincrease and induction. Otherwise write s for the number of inserted singletons, h for empty roots. For the positive residual widths w we have s+Σw=d. If none are positive h=0. Otherwise h is at most the number of positive residual widths minus one, since an empty root needs one on each side.

Each positive residual w budgets at most w further insertions by induction after padding. Width one saves one, since its image has nonpositive width. Width two saves at least one unless the letters are 22. Thus the savings pay for h whenever at most one residual is ≥2. The only other case is two residuals of width two. They cannot both be 22 since there is no singleton between them and 222 is absent. One saving covers h≤1. This proves the uniform bound and hence the assertion for all layers.

The initial widths in the eight-row order are 2,2,1,3,2,4,3,4. Add one for J. In the earlier-root exception count 10 and J plus at most two insertions in width two. Thus R≤5. Once primary strips have nonpositive width, all consecutive spacings within them are nonpositive by endpoint order. Since R is finite, padding eventually advances R indices and the R tail edge classes all contact. Each comes from a distinct short defect and conversely by the [contact descent](../signed-gaps/NOTE.md#failures-and-adjacent-pairs) (a contact of width ≤−2 has adjacent parents, with nonpositive spacing). This correspondence uses no quiet-gap or count estimate. □

## From one later witness to arbitrarily late witnesses

Assume A and any equivalent return condition in [One expansion when cut 3 lacks supply](#one-expansion-when-cut-3-lacks-supply), with its notation. In particular one can assume just that K(x,P(x)−3] has a later ordinary copy at unbounded x. No count or defect premise is required.

**Claim.** Every supplied interval at cuts ≥4 has arbitrarily late witnesses at each finite precision. Permitting earlier witnesses in addition to later ones makes no difference to supply. For all sufficiently large lengths, every word that occurs twice occurs infinitely often. The exact formula below counts the exceptions to recurrence.

### A finite separation test

The bare-5 branch is covered by [The three cases when cut 5 has supply](../one-defect/NOTE.md#when-the-empty-cut-5-has-supply) and [Earlier witnesses in the cut 5 case](../meeting-defects/NOTE.md#the-first-three-chains). Otherwise take any maximal root J=[a,a+d] among the eight of [Early exceptions for the eight other seeds](../meeting-defects/NOTE.md#the-other-eight-chains), available by the one-expansion test. Its iterates U_i=[l_i,r_i] under padding T:[a,b]↦[P(a)−1,P(b)+1] have arbitrarily late marked copies by the early-exception table. Every other root [t,t+h] has t≥6, h=0 or 1, and cannot lie in a U_i by maximality.

For fixed J,h take the pool of all t≥6 with [t,t+h] not contained in any U_i. Include 6 through a−1, and for every i include

    max(l_i,r_i−h+1) ≤ t < l_{i+1}.

Indeed the last start l_i≤t gives the largest possible right endpoint. Stop after testing the first r_i≥l_{i+1}, since then no further gap needs testing. For t<y in this same pool test only pairs with equal parity, equal word of width h, and both exterior letters different, comparing sites t with y and t+h+1 with y+h+1. The [`pairs18.py`](code/pairs18.py) and [`pairs18.jsonl`](expected/pairs18.jsonl) show that every such pair differs in the first eleven parity bits. Each record lists the seed by endpoints, h, the full pool and tests [t,y,i,Pⁱ(t),Pⁱ(y)] at first difference i indexed from zero.

Across the sixteen pools 136 pairs remain after filtering, with repetitions across pools counted. The largest separating iterate is 11218 for t=12,y=196 at i=10 in the width-zero pool for J=[9,9]. K is generated by writing runs through a fixed 65536-site prefix, using one-based indexing. A null index would signal an unresolved comparison and none occurs. Run from this directory

    bash check.sh

Expected SHA256 of the JSONL is ecf20d122d1aa2b1089f864b35019f3df95791406ceb69d7f8368c64697ea13f.

### From a single copy to arbitrarily late copies

All sufficiently precise witnesses of a secondary root reverse both exterior letters. Otherwise arbitrarily high precisions with a common exterior on one side would supply the extension, by bijective transport over an identical letter on the left or directly on the right. Thus at precision at least eleven and sufficiently high for that root the later witness y is outside the pool. Its interval lies in a U_i and has arbitrarily late witnesses at the same precision. This proves the upgrade for every root and hence, by padding and restriction, for every supplied interval. The eleven bits only separate the filtered pairs. They do not give a universal precision forcing reversal.

As in the [earlier-witness argument](../meeting-defects/NOTE.md#earlier-exact-matches), earlier-only supply implies an earlier exact witness by finiteness. Cuts 0 through 3 are excluded by A. At any earlier cut ≥4 the interval has forward supply using the given copy. The upgrade then provides arbitrarily late witnesses for the given copy too.

### Ordinary counts

Write [a_i,b_i] for the complete ordered list of maximal intervals. By [A bound on the number of roots](#a-bound-on-the-number-of-roots) there are finitely many roots and every sufficiently late join is a contact. Each of the finitely many tail classes of contacts evolves by padding. At the initial short defect, some finite precision excludes every later copy of its middle with both exterior letters. A later copy of a descendant defect decodes its padded middle. On each side, equality of the exterior letter with the adjacent pad letter identifies a double run and hence recovers the parent flank. Thus enough successive decodings would violate that excluded precision. Eventually the sites a_{i+1} through b_i+1 have no later ordinary copy. Take i₀ after which this holds throughout. For a_i≤x<a_{i+1} the word from x through b_i has arbitrarily late copies, and extending to b_i+1 would copy that obstruction. For the finitely many earlier cuts the ordinary return lengths are bounded under A by the same recurrent-suffix obstruction as in the one-expansion test.

Hence for large n a word at any cut either recurs arbitrarily late or has no later copy. The latter cannot have an earlier copy either since that copy would have a later one. Writing F and U for counts of words occurring finitely often (at least once) and exactly once, respectively, gives

    F(n) = U(n) = a_{i₀} + Σ_{i≥i₀} min(a_{i+1}−a_i, max(0,a_{i+1}+n−1−b_i)).

Indeed the term counts cuts x in the range with x+n>b_i. The sum is finite, since overlaps in every tail class grow without bound. The formula has no assertion of linear growth or an effective i₀.

## Reproduction

Run [check.sh](check.sh) to repeat the finite pair-separation table with both programs. The [root test](root-test.md) is a separate argument with a finite initial table.
