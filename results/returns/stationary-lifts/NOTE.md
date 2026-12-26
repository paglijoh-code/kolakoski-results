# Stationary expansion paths and uniform choices of lifts

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** A stationary law with finite expected logarithm of the radius excluding letter exchange exists exactly when there is a periodic path avoiding exchange at every phase. A separate compact-family criterion gives either exact copies or a bounded wait between possible first disagreements for all sufficiently long words in a subfamily.

**Status.** The criteria are proved. Whether their hypotheses hold for K remains open.

**Disclosure.** Developed with AI research tools directed by the author. The component proofs received independent hand review.

K=122112… lists its own run lengths. P(x) is the sum through
site x. C(x) is the list of parities of x,P(x),P²(x),… .
In a two-sided row the marked cut is just before site 0.
Use the patch of radius r on sites −r through r−1, with r
sites on either side. An occurrence centred at cut x in K uses
sites x−r+1 through x+r.

Let X be the two-sided limit hull of K, consisting of the rows
whose patches at every radius occur arbitrarily late in K.
Let J exchange 1 and 2. A **lift** replaces the letters of
a row by runs of those lengths, of alternating colours. Run 0
begins at site 0. There are two choices, according to its colour.
Use the same convention on a patch with the cut at its centre.
A **path** is a sequence y₀,y₁,… in X with each row a lift of
its predecessor. A stationary law is a Borel probability on
paths invariant under dropping the first row. No invariance
under horizontal translation is assumed.

For y∈X let r_X(y) be the least positive radius at which the
patch of Jy does not occur arbitrarily late in K, or infinity
if none. Define r_K(y) similarly with “does not occur anywhere
in K”. The first threshold can be smaller.

**Claim.** These existence statements are equivalent.

1. There is a stationary path law with finite expectation of
   log r_X(y₀).
2. There is such a law with finite expectation of log r_K(y₀).
3. There is a periodic path with Jy_i outside X at every phase.
4. For some R≥3 there is a nonempty finite cycle of radius-R
   patches W₀,…,W_{p−1}. One occurs in K. None of the exchanged
   patches occurs anywhere in K. At each step some lift of W_i
   has central radius-R patch W_{i+1}, with cyclic indices.

Moreover every law in 1 is concentrated on periodic paths.
In 4 each W_i occurs arbitrarily late in K. All its occurrences
have the very same whole history at their central cuts, periodic
with period p (not necessarily least). The existence statements
are not established here.

## From a law to a periodic path

Clearly 2 implies 1. Work under 1. The thresholds are measurable
by their finite patch tests. Put c=6/5. By stationarity

    Σ_{i≥1} Pr(log r_X(y_i) > i log c) ≤ E[log r_X(y₀)]/log c.

Indeed for any nonnegative value u at most u/log c positive
integers i satisfy u>i log c. By the first Borel–Cantelli lemma
almost surely there is a finite integer R≥3 depending on the
path with r_X(y_i)≤R c^i for every i≥0. Each individual
threshold is finite almost surely.

Every h≥3 consecutive letters of any row in X have sum at least
h+⌊h/3⌋≥ch by absence of 111. The last inequality follows
directly for h=3,4,5 and by adding threes thereafter. Thus if
two paths agree initially on radius R, and the first path
satisfies the threshold bound, their rows at i agree on each
side for at least R c^i sites. In fact, given agreement at i,
the next lifts agree or are exchanged on the expanded patch,
which has at least R c^{i+1} sites on each side. Exchange
would put the forbidden patch of Jy_{i+1} into a row in X.

By Poincaré recurrence for the stationary law, almost every
path returns arbitrarily late to every finite cylinder containing
it. This holds simultaneously since there is a countable
cylinder basis. Fix such a path with the threshold bound, and
choose p>0 returning its initial radius-R patch in row zero.
The paths starting at 0 and p thus agree at level n on radii
tending to infinity. For any i and any fixed radius, take
arbitrarily late returns n of the original path matching rows
i and i+p simultaneously at that radius. Rows n+i and n+i+p
agree there for large n. Hence rows i and i+p agree there.
This proves periodicity. Finiteness of the thresholds gives
3. Conversely the uniform law on the phases of a path in 3
satisfies 1.

## A finite cycle and its actual occurrences

For any row z outside X some centred patch has finitely many
occurrences in K. A larger radius exceeding all those centre
cuts excludes even these positions. Thus in 3 all r_K(y_i)
are finite. The uniform law on the phases satisfies 2, and a
common R≥3 covering these finitely many thresholds gives 4 by
restriction. The expanded radius-R patch covers that radius.

Now assume 4. An occurrence of W_i centred at cut x expands
in K centred at P(x). Its central radius-R subpatch must be
W_{i+1} since the only alternative is the forbidden exchange.
The two expansions have distinct letters at site 0, so the
colour at that site is determined. It is 1 for even x and
2 for odd x by the run rule. Iterating gives the stated
periodic history, the same at every occurrence of W_i. Since
x≥R≥3 implies P(x)>x, the one occurrence propagates to all
phases and visits them arbitrarily late. These conclusions
include the original cut in K at every step.

To recover 3 directly, start at an occurrence of W₀ and take
two-sided limits of the K rows centred at P^{np+i}(x) for
i=0,…,p−1 as n tends to infinity. These limits exist without
passing to a subsequence. Indeed the centre colours of the
lifts have period p. Starting at x and P^p(x) the same patch
of radius R is therefore expanded identically for any number
j of steps, with agreeing radii at least R c^j. Consequently
successive terms at any fixed phase agree on every fixed
radius eventually. The centres escape, so all limiting rows
belong to X. Each step remains a lift, since every finite
output patch is determined by a finite input patch and the
colour at site 0. The last phase lifts to the first. The
forbidden exchanged patches persist, proving 3. □

A cycle here concerns pointed rows. No spatial minimality is assumed. The finite list in condition 4 requires absolute absence of each exchanged patch, so checking the list in a finite prefix does not certify the condition.

## A separate test for uniform return behaviour

Keep the same hull and lifts. This part uses a family closed under every allowed lift, without assuming a stationary law with a finite logarithmic moment. Compare [the compact family criterion](../../structure/lift-path-returns/NOTE.md#returning-to-a-compact-family-by-bounded-shifts).

An exact copy at cut a of
a word at cut x repeats the word and has C(a)=C(x). A split
at t repeats the word, agrees on the first t bits and differs
at bit t, indexed from zero.

The hull X is compact and invariant under shifts in both directions.
For b=0,1 the lift E_b(y) of a row y puts a run of length y_0
and colour 1+b starting at site zero, continuing both ways by
runs of alternating colours of lengths given by y. A bit is
allowed at y if this lift belongs to X. Each y∈X has at least
one allowed bit. Take occurrences of its growing centred windows
at cuts tending to infinity of the same parity. Expand at those
cuts, using that the run after cut P(x) has colour 1+(x mod 2).
The expanded windows grow on both sides, giving the lift in X.

Suppose a nonempty compact shift-invariant family Y⊆X contains
every allowed lift of every one of its rows. Suppose also that
the set of its rows with both bits allowed is relatively open
in Y. No finiteness of the set of spatial minimal systems is
assumed.

**Claim.** There is a nonempty compact shift-invariant subfamily
V⊆Y, integers A≥3, L≥1, and one of the following alternatives
holding uniformly. They apply to every actual occurrence at
a cut x≥A in K of any word W of V of length at least L.

* There are arbitrarily late exact copies of W at x.
* There exists a single B≥1 such that in every interval of B
  consecutive nonnegative heights some t admits arbitrarily
  late copies of W splitting at t from this occurrence at x.

In either case all these occurrences have arbitrarily late
copies through every finite precision. Such occurrences exist
for every sufficiently long word of V by V⊆X. We have not
proved existence of Y.

### One alternative for the entire subfamily

Choose V minimal by inclusion among nonempty closed shift-invariant
subsets of Y closed under all allowed lifts. Intersections of
nested families retain these properties by compactness. The set
of allowed bits is locally constant in V. Indeed each single-bit
domain is closed by continuity and closedness of X. Its complement
is the other domain minus the relatively open set where both
are allowed, so is closed too.

Consider infinite paths y₀,y₁,… in V by allowed lifts. The
points y₀ having a path with only one allowed bit at every
level form a closed set, by compactness of this path space
and local constancy. The set is closed under all allowed lifts
since the first lift is unique there. It is also shift invariant.
Moving one site along y changes the starting colour of a lift
and translates its mark by the length of that run. The reverse
move is the inverse operation. Hence the allowed sets before
and after any translation correspond bijectively and the lifts
are translates. Carry the translation forward along the path.

By minimality either this set is all of V, in which case every
row has only one bit allowed, or it is empty. In the latter
case some B bounds the wait for two choices along **every**
path. Otherwise paths avoiding two choices through longer and
longer initial segments have a limit avoiding them forever.
Restart at any level to get a two-choice step in every B
successive steps.

### A finite window suffices for the actual orientation

There are R≥1 and A≥3 with the following property. Whenever
a patch y_{−R}…y_{R−1} of y∈V occurs about a cut x≥A in K,
the parity of x is allowed at y. If this failed, choose
counterexamples with radii and cuts tending to infinity.
Pass to a limiting row in V and one common parity b. The
parity remains forbidden by local constancy. But the actual
expanded patches converge at P(x) to E_b of that limiting row,
putting this lift in X, a contradiction.

Set L=2R. At an occurrence W starting at x≥A use the interior
cut x+R. The property just proved means that the actual parity
at x selects an allowed lift on **any** extension y∈V of W
with W beginning at zero. Indeed shifting R letters changes
the bit by R modulo two. No choice of extension can invalidate
the test.

### Padding and keeping the marked cut

Represent the given occurrence by cuts [l,r]=[x,x+|W|], and
mark c=x in this interval. Expand [l,r] to

    [P(l)−1, P(r)+1],       c ↦ P(c).

This adds the last site of run l and the first of run r+1
to the complete runs of W. Their colours are opposite to
the respective end runs. The expanded word belongs to V by
the allowed lift property, with the mark at the indicated
boundary. Indeed one can follow one full row of V throughout,
retaining the mark at zero and the growing patch about it.
For an interior mark use the parity at the left cut translated
to the mark by the number of sites between them. The left
cut never decreases and lengths increase. Thus the same test
at distance R from the left cut applies at every stage. The
sequence of full rows with the moving mark is a path as above.
At stage i the bit used at the mark is bit i of C(x).

Conversely an occurrence of such a padded word decodes the
preceding word and mark. The first and last changes exhibit
the interior complete runs. Reading their lengths gives the
preceding word in K. The offset of the old mark counts whole
runs from the first change. The colour after the mark gives
the old marked parity, including when the mark is the left
endpoint of the old word. At a fixed finite number of stages
the recovered cuts escape to infinity as the copies do, since
P(q)≤2q and all the offsets in these fixed words are fixed.
Successive decoding therefore recovers all chosen bits in
their order, from the original mark outward.

### The two cases

If there is just one choice everywhere in V, every sufficiently
late occurrence of a given W uses the same bit on a common
extension in V. Pad and repeat on the same lifted extension.
Thus the full histories agree. There are arbitrarily late
occurrences of W.

Otherwise fix any step t with two choices in the path from
this occurrence. Keep the first t steps and use the other
lift of the **same** full row at step t, retaining the pads.
The resulting word of V occurs arbitrarily late in K.
Decoding t+1 times gives arbitrarily late copies of W with
exactly that first disagreement. The uniform B from the path
argument finishes the proof. □

## What recurrence of the tail would give

Write H=K₃K₄… . By [Theorem D](../../structure/three-predecessors/NOTE.md#1-results), recurrence of H implies that K contains every smooth word or some M≥3 has C(M)=C(2). Either case gives the occurrence conclusion of the second test for all words starting after any cut x≥2.

In the first case the hull consists of all two-sided smooth rows, by [Lemma 1 and the extension argument](../../structure/three-predecessors/NOTE.md#2-facts-about-the-two-languages). Indeed any finite window can be extended to the left before seeking a copy in K. Both lifts of every smooth row are allowed. Start with a two-sided extension of W and prescribe the first t bits of C(x), then change the next bit. Framing and decoding as above give arbitrarily late copies splitting at t, for every t. Thus B=1 works.

In the second case apply the [exact return argument at cut 2](../extension-tables/NOTE.md#what-recurrence-of-h-supplies). The growing pads of cuts 2 and M agree with their full histories. The first stays anchored at 2 on the left and the other escapes, so each fixed word after any x≥2 gets arbitrarily late exact copies by transport.

Conversely, the unrestricted occurrence conclusion would give recurrence of H by taking prefixes at cut 2. The second test restricts both the words and the starts. It also does not assert the existence of the path law in the first test.
