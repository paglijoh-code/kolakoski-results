# An early repeated word concentrates on at most two paths

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** Suppose disjoint marked failures per row are unbounded and the count of finitely occurring words has bounded increments along a subsequence. If a length-n word repeats with an occurrence in the first Mn starts at those lengths, that occurrence concentrates on at most two paths in a subsequential limit. With two early starts, the separation of the reduced copies gives a further dichotomy.

**Status.** Conditional estimates. The required count assumptions are open.

**Disclosure.** Developed with AI research tools directed by the author. The component proofs received independent hand review.

## Hypotheses

Use K=122112…, the list of its own run lengths. The parity column C(x) lists the parities of a starting cut x and its iterates under the prefix sum P. A later marked copy through r bits repeats the word at a strictly larger cut with the same first r bits. Supply requires such a copy for every r. Let F(n) count distinct length-n words occurring positively but finitely often. Rows are (N_j,N_{j+1}] with N_j=Pʲ(2).

Fix integers D≥0 and M≥1. Assume the numbers of nonempty
site-disjoint intervals without later marked supply in individual
rows are unbounded, and d(n)=F(n+1)−F(n)≤D along n tending to infinity.
Write J for the least j with N_j=P^j(2)≥n. Here P sums the one-based
Kolakoski sequence starting 122112, and λ=P−1, ρ=P+1.

Suppose that for each n in this sequence some word of length **n** starting by site Mn occurs at least twice. Choose the earlier occurrence and any later
copy. Only the earlier one needs to satisfy the bound.

**Claim.** Each of the two occurrences that starts by Mn is carried,
in the limiting sense below, by at most **two path atoms**. At least
one has mass ≥1/2 in units of n. All sufficiently late sites of
these paths lack even a marked copy at a different cut at some finite
precision. If both copies start by Mn, the same extraction works for
both. This does not yet make their sets of atoms disjoint.

Here we work at length n itself, with no multiplier depending on D.
The same proof works for lengths between εn and n for fixed ε>0. First pass to a subsequence on which length divided by n tends to β≥ε. Replace the total intersection weight one by β and the lower bound by ε/2. We give the proof at length n.

The hypothesis on disjoint failures excludes the linear subsequence bound in [the descendant share test](../descendant-shares/NOTE.md), by [the row estimate](../row-counts/NOTE.md). Here lengths are normalized by n.

## Limiting shares

Fix H so N_{J+H}≥(M+1)n for large n. This is possible since
P(x)≥x+floor(x/3) by absence of 111. Level s has sites 1 to N_{s+H}.
A site i has children in (P(i−1),P(i)]. Its cell at level J is

    (P^{J−s}(i−1),P^{J−s}(i)].

Take a diagonal subsequence on which each fixed cell's length and
its intersection length with each tested occurrence, divided by n,
have limits. The total is bounded by 2^{H+1}. Both sets of weights
add over children. A path chooses one child at each step. Its atom
mass is the infimum of its cell weights. Being carried by two paths
means the limiting intersection weights give their whole mass to
at most two paths.

Any fixed site of positive cell weight has **no** marked copy at
a different cut at some finite precision. Otherwise for every
t=J−s take the other occurrence matching t bits of the column of
the preceding cut (the parities of its successive iterated prefix
sums from iterate zero). Expanding ordinary runs t times gives
identical words at distinct starts, with length bounded below by
a positive multiple of n in the tested cell. This alone need not
contradict [the early uniqueness test](../first-differences/NOTE.md#locating-the-unique-words), which tests a longer length. Expand a further
fixed k times instead, asking originally for t+k matched bits.
By P(x)−P(y)≥x−y+floor((x−y)/3) for x≥y we can make the length
at least 4·4^D n. The tested start is still bounded by a fixed
multiple of n, even if the other start is far away. This contradicts
[the early uniqueness test](../first-differences/NOTE.md#locating-the-unique-words). The same reasoning applies to any fixed padded interval
with later supply starting at a cut ≥4, by matching t+k bits and
using [transport](../signed-gaps/NOTE.md#transport).

## Where the two copies reduce

Reduce both copies by the same rule.
For length ≥2 add a forced opposite letter before an initial double
and after a final double. This works for both ends of a double of
length two. K does not begin with a double. The resulting two outer
changes delimit complete runs, possibly none. Their lengths form
the next shorter word. Each added site is paid for by an incident
double, so the length decreases strictly (a two-letter double
becomes one letter). Earlier and later order is preserved since
the same additions are made to both copies. At each step the first
pad gives the recovered cut parity and crossing that pad preserves
the old precision, as in [the transport rule](../signed-gaps/NOTE.md#transport). Thus after u steps the copies
agree through u bits at their respective cuts. Stop at length zero
or one, after t steps.

For either occurrence denote the reduced word by (x_u,z_u].
Trimming at most one pad on each side gives

    P(x_u)−1 ≤ x_{u−1} ≤ P(x_u),
    P(z_u)   ≤ z_{u−1} ≤ P(z_u)+1.

In particular P^u(z_u)≤z_0≤P^u(z_u+3), since a margin of three
survives losing one site per level.

**We have J−t→∞.** Otherwise pass to a subsequence reaching u=J−C
steps for a fixed arbitrarily large C. Use the earlier copy here.
Its z_u≤N_{H+C}, so we can fix the two reduced endpoints by further
extraction. Take C large enough that N_{u+3}<n/2 for large n,
by the growth bound above and N_J<2n. Then z_u>4 since N_3≥7.
Use the fixed suffix (max(4,x_u),z_u]. This suffix has later
supply, moving its mark through equal letters. Its u-fold padded
image covers the original occurrence except possibly an initial
piece of length ≤P^u(4)≤N_{u+3}. Indeed its right cut is at least
z_0, and the left cut either precedes or equals x_0 or is at most
P^u(4). This contradicts vanishing normalized padded length proved
above. For words of length ≥εn take N_{u+3}<εn/2 instead.

Consequently z_t tends to infinity on both copies, by
z_0≥n and z_0≤P^t(z_t+3). So does x_t since z_t−x_t≤1.
At level J−t the interval (x_t−3,z_t+3] has at most seven sites.
Their ordinary descendants cover the original word by the same
margin test. At the right edge of the level simply intersect with
the available sites for an occurrence within our prefix.

## At most two

If three ordered fixed cells at the same level s have positive
limiting intersection weight for one occurrence, the middle cell
is wholly inside it. At level J−t the descendants of the middle
site would then have to fit inside the seven-site cover, since
the cover also reaches the other two cells. But their number is
nondecreasing with depth, and unbounded since the terminal weight
is positive. This contradicts J−t→∞.

Thus at most two cells at each fixed level have positive limiting
intersection weight. Each positive cell has a positive child, so
after at most one split these form paths of constant intersection
weight, summing to one. Their full cell weights dominate these
weights. This proves the assertion. □

## Limit of this test

The result locates a necessary concentration for early duplication.
It gives no uniform bound on cell lengths or on d(n). In particular
a split of the two occurrences at levels tending to infinity can
disappear from every fixed level of the profile.

## If both copies start early

Assume the same hypotheses at length n with **both** starts ≤Mn. At terminal
level J consider the two specified n-words, with common canonical
reduction depth t. At level h=J−t let their respective seed cuts
be p<q. Both go to infinity, as do t and h. For t this follows
also from the bound 2w+2 on a padded image of width w. The
columns of p and q agree through t bits.

Pass to a subsequence. There are the following alternatives.

1. **Bounded seed distance.** There is a fixed positive even m,
   an actual length m factor v of K and an infinite column c
   with T_v(c)=c. Here T moves a column through the indicated
   word. The marked configuration occurs to every finite precision
   arbitrarily far out in K. More precisely one gets a two-sided
   limit of the actual marked K, with equal columns at cuts 0 and m.
   This does not assert equal full columns at two actual cuts of K.
2. **Diverging seed distance.** There are levels 0≤s≤h with
   h−s→∞ at which two lists of at most seven sites each contain the
   ancestors of both occurrences. With these lists as level zero
   one obtains two **distinct** path atoms of mass at least 1/2
   each, one for each occurrence. If a single atom in the original limit
   has positive intersection weight from both occurrences,
   then s→∞. Thus the conclusion in that case concerns a
   recentered limit, not two atoms at the original fixed levels.

In the second alternative the seven-site covers are disjoint at h,
so the two specified words are disjoint at J. In particular a
shared original atom carrying all of both copies has mass at least
two in that alternative.

### Proof

If q−p is bounded, extract a fixed gap m and fixed intervening word
v. The first column bits give even m. Take a diagonal limit of the
letters and columns around p. Every finite window with finitely
many specified initial bits of its columns appears arbitrarily far
out since p→∞. Crossing is a permutation at each finite precision
by [the transport rule](../signed-gaps/NOTE.md#transport), so the column rule passes to the limit.
The t matched bits give equality at 0 and m. This proves part 1.

Otherwise take q−p→∞. At level h take the two interval covers of
at most seven sites from the reduction above, clipping at the outer level
boundary if necessary. Their distance tends to infinity. Project
them back to any earlier level by the unique parent map. Each
projection is an interval with at most seven sites. Take s least
with the projections disjoint.

If s≥1, the two projected lists at s−1 meet at a site. At s,
the rightmost site of the left list and leftmost of the right
list are children of that common site, hence adjacent since each
site has at most two children. The combined span is at most 14.
If s=0 the hull has length at most N_H, fixed independently of n.

The hull at s has bounded length for fixed M, so h−s must diverge
by the at-most-doubling bound. Keep only the two root lists, at
most 14 sites altogether. Extract a subsequence stabilizing the
ordered child trees to each finite depth and all cell and
intersection lengths normalized by n. Such lengths are bounded
by N_{J+H}/n. We need a uniform growth fact here.

### No arbitrarily long unary descents away from site 1

Use the crossing rule
at finite precision. First cut 3 lacks later supply. Otherwise
all windows (λ^j(3),ρ^j(3)] have later supply by [the transport rule](../signed-gaps/NOTE.md#transport). They
contain the entire row (N_j,N_{j+1}] for j≥2, initially by
(5,10] and then by expansion. This contradicts unbounded row
counts of disjoint failures.

If site y≥2 stays of width one for arbitrarily many generations
(allowing y to vary), its letter is 1 and arbitrarily many first
bits of C(y−1) are zero. Indeed the sole site in each successive
generation must emit 1 whenever the following generation is again
unary, so its index is odd. Crossing 1 from that cut gives agreement
with C(1) at y through arbitrarily many bits. Applying ρ gives
agreement with C(2) since the first colour of the next run is
determined by parity. Applying P then gives agreement with C(3).
At most two bits are lost, and P(ρ(y))>3. This contradicts the
fixed failure at 3. Once width reaches two, it grows immediately
or reads 11 and expands to unlike letters, so grows at the next
step. From width three it gains at least one site per step.

### Counting paths

Three cells of positive intersection weight in either list at
a fixed depth would trap the middle cell's descendants inside
its seven-site cover at h. That cell cannot be site 1. Uniform
growth contradicts h−s→∞. Thus the positive intersection cells
for either list eventually form at most two paths. Their weights
sum to one. Distinct lists give distinct paths. If s stays bounded
along any subsequence, further extraction fixes the disjoint lists
at an original level, precluding a shared atom. □

The fixed-column alternative concerns a limit of marked words. The argument leaves open whether the two copies share a path of positive mass at the original levels.
