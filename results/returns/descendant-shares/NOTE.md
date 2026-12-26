# How failed returns concentrate descendant lengths

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** If the count of finitely occurring words is linear along a subsequence, finitely many paths of positive limiting mass pass within three sites of every sufficiently late single-site failure. In a persistent four-site gap the even 2 carries that mass. Under the stated pairing assumptions two neighbouring gap paths remain separated on a common scale.

**Status.** Conditional estimates. The required count assumptions are open.

**Disclosure.** Developed with AI research tools directed by the author. The component proofs received independent hand review.

K starts 122112 and records its own run lengths. Use one-based
sites, P for the prefix sum, λ=P−1, ρ=P+1, N_s=Pˢ(2) and
I_s=(N_s,N_{s+1}]. Superscripts are iterates. A nonempty interval
(x,z] has supply if for every finite r a copy occurs after some
cut y>x with the same first r parities of the iterated prefix
sums, starting at iterate zero. A bad site is a one-site interval
without supply. F(n) counts distinct n-letter factors occurring
a finite positive number of times.

Suppose F(n)≤Cn on an unbounded sequence of n. Choose a positive
integer M>2C+2, J least with N_J≥12n, T=J+4(M−1) and
δ=1/(48·2^{4M}). The heights J and T tend to infinity with n.

**Claim.** For every sufficiently late base row s and each fixed
interval (x,z] inside I_s without supply, for all sufficiently
large n along this sequence the **padded** interval

    (λ^{T−s}(x), ρ^{T−s}(z)]

has length at least δ N_{T+2}. The threshold for n can depend on
the whole interval. This also lower bounds the ordinary descendant
mass of the interval enlarged by three sites at each end.

Pass once to a subsequence giving limiting descendant shares for
all sites of (0,N_{s+2}] at each level s, with denominator N_{T+2}.
The following hold in this **one** profile.

1. Finitely many paths meet every such enlarged interval at its own
   level s. A path chooses one site at each level, with the next site
   in the run indexed by the chosen site.
2. For all sufficiently late s every bad site in I_s lies within
   three sites of one of finitely many paths of mass at least δ/7.
   Mass means the infimum of the limiting shares of the sites on
   the path. In particular infinitely many bad sites force an atom.

## Common scale

Take s large enough that the preceding and following rows have
length at least three. The three-site enlargement lies inside
(N_{s−1},N_{s+2}], even for intervals touching a row boundary.
Three consecutive sites have sum at least four. Thus after applying
P to the outer cuts and λ,ρ to the inner ones, the margins remain
at least three. This holds at every depth.

By the first and last changes in [the decoding proof](../row-counts/NOTE.md#copies-and-order),
a later copy of the depth-t padded interval decodes to a later
copy of (x,z] with t matching bits. Thus at all sufficiently large
depths the padded interval occurs for the last time at its
specified location.

For i=0,…,M−1 take t=J+4i−s. Each tested interval lies inside

    (N_{J+4i−1}, N_{J+4i+2}].

Between two successive containing intervals is at least one row,
of length at least ⌊12n/3⌋, and N_{J−1}≥6n. If the final padded
interval had length < n/2, every earlier one would too by
monotonicity of padded lengths. Each would lie in at least n/2
different length-n intervals ending at or after its right end,
all last occurrences. No length-n interval can meet two tested
intervals. Their words are distinct since each displayed copy
is the last. This would give F(n)≥Mn/2>Cn. Hence the final length
is at least n/2, and N_{T+2}≤24n·2^{4M} gives the stated bound.

## One profile

At level s give each site v in (0,N_{s+2}] weight

    (P^{T−s}(v)−P^{T−s}(v−1))/N_{T+2}.

Pass diagonally over the countably many sites and levels.
The limiting weights sum to one on each level and each site's
weight equals the sum for its children. They are ordered by
position and children are consecutive. Every three-site enlargement
in the claim has limiting weight at least δ. No uniform threshold for all intervals is needed before taking limits.

Partition [0,1) in order into half-open intervals of these lengths,
refining at each level. A fixed finite grid with gaps <δ including
0 and with the last point within δ of 1 selects paths meeting all
the enlarged intervals. These paths need not carry mass.

For a bad site, at least one of its seven guarded sites has
limiting weight ≥δ/7. The vertices with that weight threshold
form a forest closed towards the roots. Every antichain has size
at most 7/δ by consistency. In particular there are finitely many
leaves. Past their levels each remaining vertex has an infinite
path above threshold, and at most 7/δ such paths exist, by
separating any finite list at one level. This proves part 2. □

## Location near bad sites

For each of these finitely many paths that comes within three
sites of bad sites in I_s at arbitrarily late levels, every site
on the path once its index is at least 5 is itself bad. Indeed a good site
gives a full good run and a pad at each end. After d more steps
every descendant of that site has at least d good neighbours
on either side by induction, since every site has a child. This
excludes such proximity forever once d≥4. Also these paths must
eventually have index at least 5 since N_s tends to infinity. Discarding finitely many
paths that stop witnessing proximity does not affect part 2
at sufficiently late levels.

This last argument uses individual supply only. It never requires
that two adjacent good sites have joint supply. The proof leaves
open both the counting hypothesis and the existence of atoms.

## The even 2 in a persistent gap

Write W_h(v)=Pʰ(v)−Pʰ(v−1) for the number of descendants of site v after h generations and μ_s(v) for the limiting weight above. Take η=δ/7. The next conclusions require additional geometry. We state it explicitly since the distinction between later copies and arbitrarily late copies matters here.

Take a finite nonempty family of infinite chains of gaps of four consecutive bad sites with the following properties.
Here is precisely what is needed. Each gap lies between two
stretches of good sites growing in length to infinity on either
side. The next gap is the expansion of the gap with its first
and last output sites removed. Starting at X=2211 or Y=1122,
the words alternate between X or Y and U=1221. From X the
first emitted colour is 1 and from Y it is 2. These are
conditional inputs. The proof does not assume two gaps in the
same row.

Index each chain so the unique even site with letter 2 in its
gap at level s belongs to I_s. Call that site v_s. Only late
levels matter. Then each chain carries an atom of mass ≥η on
this specified trajectory. At levels s with gap X or Y let

    R_s(T) = [W_{T−s}(v_s−1)+W_{T−s}(v_s+1)] / W_{T−s}(v_s).

**The conclusion is summable on each chain:**

    Σ_{s with X or Y} lim_T R_s(T) < ∞.

Consequently in the same terminal rows, on arbitrarily long
finite lists of consecutive X/Y visits on all these chains, the
descendants of the selected single site can exceed the combined
descendants of its actual two neighbours by an arbitrarily large
factor. The lists start sufficiently late and are fixed before
taking T large. No assertion is made for all s up to T.

## Exact addresses

At X or Y the even 2 occupies offset 2 or 3 respectively,
numbering from 1. It emits the two central 2s of U. Their
four children are the entire next gap since U begins and ends
with singletons as run lengths. The even child of the even 2
is the unique even 2 in U. At the next step only that child
emits 2s among the two central parents, so the even 2s are a
site path, with v_{s+1}=2⌊P(v_s)/2⌋. Membership in I_s advances
by one row. The selected grandchild has offset 2 or 3 in the
four grandchildren, hence one step selects a left child and
one a right child in either order.

No other site path stays in that gap chain forever. Two such
paths after separation would carry the cut between them by P
strictly inside the gaps. In U the three internal cut offsets
map to 0,2,4 after stripping. In X and Y the middle offset
maps to 3 and 1 respectively. Thus the middle offset of U
cannot stay internal either.

## Location and cost

Apply the profile assertion to v_s. At late levels a bad path
within three sites must be inside the gap because both flanks
are good for more than three sites. Some one of the finite
paths visits that chain infinitely often. Each site of a later
gap has its parent in the preceding gap. Hence the chosen path
stays in the chain on a tail, and by uniqueness it follows v_s.
Consequently α_s=μ_s(v_s) decreases to a value ≥η.

At X or Y, v_s and both neighbours lie among the four grandchildren
of v_{s−2}. Thus for all sufficiently late such levels

    lim_T R_s(T) ≤ (α_{s−2}−α_s)/η.

The right side telescopes over visits, proving the assertion.
The same argument without pairing gives summability of the
limiting share lost to the unselected sibling over all levels.

For a quantitative version let d_h(v) be the share of 2s in
the h-generation descendants of v. For either actual neighbour
w=v_s±1 the run order gives

    Σ_{h<T−s} log[(1+d_h(v_s))/(1+d_h(w))]
      = log[W_{T−s}(v_s)/W_{T−s}(w)] ≥ −log R_s(T),

starting at h=0. For any m consecutive visits starting at the kth
visit, the mean of the lower bounds, after T tends to infinity,
is at least log m minus the log of the tail sum of limiting ratios
from k on. This is Jensen's inequality with +∞ allowed. The excess
over log m tends to infinity as k grows. The advantage can occur
at different times on the two sides.

## Two gap paths in the same rows

For this comparison choose a new sequence of terminal levels and a new denominator. Keep the bound F(n)≤Cn along the same sequence of lengths.

Consider two neighbouring chains of gaps as follows.
The proof takes the following as hypotheses, so the synchronized
initial configurations can be tested separately.

- At every sufficiently late level s, a gap is (a_s,b_s], with four
  bad sites, all lacking later copies of their letter at some
  finite mark precision. Precision r uses the first r parities
  starting at the cut before the letter. The next gap has endpoints
  ρ(a_s),λ(b_s). The two gaps stay in the same order with one
  growing good stretch between them.
- In each gap the central path v_s is the even 2, and v_{s+1} is
  its even child. In successive disjoint pairs of steps this path
  takes opposite child choices as in the even-site calculation above.
  The pairs may start at different phases for the two paths.

Choose one common indexing and a fixed positive integer D so both
paths at level s lie in (N_s,N_{s+D}]. This holds initially for
a suitable s and D and propagates by taking children. We allow a
row seam. Nothing is independently rescaled for the second gap.

### Statement

Fix an integer M>2C+1 and J least with N_J≥12n. Put

    T=J+(D+3)(M−1),   B=N_{T+D+2},   δ=1/(48·2^{(D+3)M}).

Along one further subsequence let p be the limit of v_T/B
for each path separately. For each fixed level s let

    l_s = lim P^{T−s}(v_s−1)/B,     r_s = lim P^{T−s}(v_s)/B.

Take these limits simultaneously for both chains, also for
every fixed neighbouring cut, by diagonal extraction. Then for
each path

    sup_s l_s + δ ≤ p ≤ inf_s r_s − δ.

In particular both sides carry positive length **within the same
nested cells**, even after arbitrarily many further child choices.
Writing p₁,p₂ in increasing order, p₂−p₁≥2δ. The stretch between
the gaps has at least this limiting proportion. Every fixed earlier cut stays outside the open descendant cell and thus cannot represent its interior point p.

### Two independent estimates in the same rows

For fixed large s consider at age d the two intervals

    (λᵈ(a_s),ρᵈ(a_s)+1],     (λᵈ(b_s)−1,ρᵈ(b_s)].

The first expands an empty middle at a_s with its right exterior
letter, the other at b_s with its left exterior letter. For large
d both are last occurrences. Indeed a later copy decodes through
d steps with the corresponding flank by [the transport rule](../signed-gaps/NOTE.md#transport).
For the left flank move the d bits back across that letter. This
would return the first or last bad site at the required precision.

Each length increases with d. As in the common-scale argument above,
three-site guards around each empty cut suffice to bound the
padded image including the exterior letter. The initial guards
are inside (N_{s−1},N_{s+D+1}] for large s since v_s is within
four sites and adjacent row lengths grow.

For d=J−s+(D+3)i, 0≤i<M, the containing rows therefore run from
index J−1+(D+3)i up to and including J+D+(D+3)i. There is at
least one unused row between successive tests, of length ≥n,
and there is room on the left since N_{J−1}≥6n. If either final
length at d=T−s were below n/2, that side alone would supply at
least Mn/2 distinct length-n last occurrences by the earlier tests.
This contradicts the count. The two estimates need no disjointness
between sides. As B≤24n·2^{(D+3)M}, each terminal interval has
length at least δB. They run up to a_T+1 and from b_T respectively,
within four sites of v_T.

### Discarding the guards

At each fixed s give each site in (0,N_{s+D+2}] its ordinary
descendant weight in the limit, as in the common-scale argument above.
These weights are consistent under taking children. The total
limiting weight of the neighbours within seven sites of v_s,
excluding v_s, tends to zero as s grows.

Indeed, in any finite string of levels follow one physical path.
After diverging from v it stays strictly on one side. Its distance
cannot decrease since every site has a child. If it is on the
left, each right-child choice of v increases the distance by at
least one, with the reverse rule on the right. Thus a path spends
at most a fixed number of levels (say 20) at distances 1 to 7
after the paired choices begin. Sum weights over any finite
string by counting descendant paths at its last level. This bounds
the sum of the neighbour weights by 20 independently of the string.

Each terminal interval used above lies in the ordinary image
of sites within seven of v_s. Thus in the limit the length
δ on either side of p loses at most the neighbour weight when
restricted to [l_s,r_s]. Let s grow. Nesting gives the claimed
inequalities. Distinct gap paths have disjoint cell interiors
in the limit by their actual order. This gives the separation. At the terminal level the length of the intervening stretch differs from the distance between the two centres by at most seven sites. □

### Limit of this comparison

The intervals left after taking s to infinity can have interior.
The order and the two lower bounds alone do not rule out an
interior terminal point. No equal-width estimate for adjacent
tiles or incompatibility of the two paths has been proved.
