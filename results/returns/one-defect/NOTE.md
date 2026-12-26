# Eleven possible chains with one short defect

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** If cut 3 lacks later marked supply, the lower limit of F(n)/n is finite and there is at most one minimal failure of length two or three starting at a cut ≥4, then there is exactly one. Eleven possible seeds determine the full list of maximal supplied intervals and the location of the failure.

**Status.** Conditional classification. No candidate is asserted to occur.

**Disclosure.** Developed with AI research tools directed by the author. The component proofs received independent hand review and the finite exclusion was independently replayed.

## Eleven necessary alternatives

K starts 122112 and lists its own run lengths. Write P(x) for the sum
through site x, λ=P−1, ρ=P+1. A cut's mark is the parity list under
iteration of P, including the cut itself. The closed cut interval [a,b]
represents the word at sites a+1 through b. It has supply if at every
finite precision r this word occurs after some y>a with the first r
mark bits equal at y and a. The shift can depend on r. Allow a=b.
A defect is a word at specified sites with length two or three, starting
after a cut ≥4, without supply but with both separate end deletions
supplied. F(n) counts distinct length-n words occurring a positive
finite number of times.

Assume that the empty cut 3 lacks supply, that liminf F(n)/n is finite and that there is at most one defect, counted by location. Then there is exactly one. Every inclusion-maximal supplied interval with left cut at least 4 belongs to a single chain. Starting from the indicated seed, repeatedly pad [a,b] to [λ(a),ρ(b)] to obtain the entire list.

| Supply at cut 5 | Seed $[a,b]$ | Defect sites, inclusive | Word |
|---|---|---|---|
| Yes | $[5,5]$ | 8–9 | 22 |
| Yes | $[4,4]$ | 6–8 | 212 |
| Yes | $[4,5]$ | 5–6 | 12 |
| No | $[6,6]$ | 16–17 | 11 |
| No | $[7,7]$ | 28–29 | 11 |
| No | $[7,8]$ | 13–14 | 11 |
| No | $[8,8]$ | 33–34 | 21 |
| No | $[8,9]$ | 23–25 | 121 |
| No | $[9,9]$ | 994–995 | 11 |
| No | $[10,11]$ | 42–44 | 212 |
| No | $[11,12]$ | 71–73 | 121 |

The first three rows require only failure at cut 3 and supply at cut 5. The other rows also use the count and defect bounds. The two branches use the same later-copy test throughout. This classifies possible patterns under the hypotheses and leaves the question of supply at cut 3 open.

## When the empty cut 5 has supply

Put m=max{b≥5 : [5,b] has supply}. Write l_i=λⁱ(5), R_i=ρⁱ(m), V_i=[l_i,R_i]. The following table is exhaustive under the hypotheses. No row is asserted to occur.

| m | all maximal supplied intervals among cuts ≥4 | unique persistent defect, in sites |
|---|---|---|
| 5 | V_i for i≥0 | 8–9, word 22 |
| 7 | [4,4] followed by V_i for i≥0 | 6–8, word 212 |
| 8 | [4,5] followed by V_i for i≥0 | 5–6, word 12 |

## Marked intervals

We use [pad decoding and mark transport](../signed-gaps/NOTE.md#transport). A copy of [λ(a),ρ(b)] with q matching bits corresponds to a copy of [a,b] with q+1 matching bits. One extra letter at either end matches precisely if that extra parent letter matches, since each pad is the only visible letter of an adjacent run and its exterior neighbour tests that run's length. The first and last changes identify the exposed run cuts, including for an empty parent. Strictly later copies correspond since λ is strictly increasing. All V_i thus have supply.

Write Wⱼ=[λʲ(3),ρʲ(3)]. Then W₂=[5,10] lacks supply by decoding twice. Hence 5≤m≤9. If m≥6, at all sufficiently deep matches of [5,m] the preceding letter is 2. A preceding 1 gives the pair 12 at the matched cut and hence a deeper match at 3. With a preceding 2 the copy of site 6 is the end of 22, forcing a 1 next, as at site 7. This excludes m=6. Also m=9 would match the double at sites 8,9 and force site 10 to match too, impossible. Finally [4,4] pads to [5,7] and [4,5] pads to [5,8]. The pair [4,6]=W₁ lacks supply. This settles the starts at cut 4.

For every i≥0 and l_i≤x<l_{i+1}, the furthest endpoint supplied from x is exactly R_i. To see that the lower bound makes sense, ρⁱ(5)≥l_{i+1} for i≥1 by ρ(5)=λ²(5)=8. At i=0 the only start is 5.

For the upper bound, **any later ordinary copy through R_i+1 extends left to l_i at the same shift**. Use [Theorem A(b)](../../structure/three-predecessors/NOTE.md#1-results). For l_i<t<l_{i+1} write t=λʲ(r) with r a root in the sense of that theorem (the next two letters agree). Necessarily j<i since there is no integer strictly between 5 and 6. Therefore

    r+1 ≤ λ^{i−j}(6) ≤ ρ^{i−j}(5),

using λ(6)=ρ(5)=8. That theorem forces the letter at t from the letters after it through ρʲ(r+1)+1≤R_i+1. Apply from t=x down to l_i+1. The column walk preserves any given precision when moving the copy left. Decoding i padded levels with the extra right letter would then give [5,m+1] with that precision increased by i. Thus supply through R_i+1 contradicts maximality of m. This proves the endpoint assertion and the table's interval column by strict increase of the R_i.

## Where supply fails locally

For m=5, all sites from 7 on are covered by V₁=[6,8], V₂=[8,13], V₃=[11,21] and their successors. From V₂ on, successive overlaps have at least two sites since padding preserves and enlarges this overlap. Thus every two- or three-site test from 7 on is contained in one supplied interval or contains the pair 8,9 crossing the sole uncovered join. The pair lacks supply by the endpoint rule at cut 7. The sites 5,6 are individually unsupplied, so they give no other defect.

For m=7, site 5 lacks supply. V₀=[5,7] and V₁=[6,11] overlap in one site, giving the unsupplied triple 6–8 with both pairs supplied. From V₁ on successive overlaps have at least two sites. For m=8 the pair 5,6 has both letters supplied but lacks joint supply. V₀=[5,8] and V₁=[6,13] already overlap in two sites, so no other defect is possible. The listed occurrences belong to W₂ or W₁.

## When the empty cut 5 lacks supply

Assume cuts 3 and 5 both lack supply as empty intervals, liminf F(n)/n
is finite, and there is at most one defect. List all maximal supplied
intervals [a,b] with a≥4 in order. A root is one of length 0 or 1.
Write the spacing of consecutive entries [a,b],[c,d] as c−b. Each such
spacing has children, the spacings between consecutive entries from
[λ(a),ρ(b)] through [λ(c),ρ(d)]. The initial list of spacings runs
from the first entry through its own image.

**Claim.** The first entry [a,b] is a root with 6≤a≤878, and
0<λ(a)−b≤290. Count one event at each first nonpositive spacing,
including one present initially, and discard its descendants. Count
one further event at a branching with no branching or nonpositive
spacing below it. There are at most three events in the entire forest.
In a subtree with exactly 1, 2 or 3 events a positive spacing has
width at most 80, 149 or 219 respectively. With zero events its
width is four or five and it follows the [single-gap table](../cut-three/NOTE.md#the-forest-of-gaps).

## Inputs and the forest

Use [the later-copy interval argument](../row-counts/NOTE.md#how-far-a-later-copy-extends) and [the bound on remaining gaps](../signed-gaps/NOTE.md#remaining-positive-gaps).
The list is infinite with both endpoints strictly increasing, finitely
many roots, and a strictly increasing map on indices given by padding
[a,b] to [λ(a),ρ(b)]. The omitted entries are exactly the roots.
A spacing which stays positive forever along single children is bounded.
Spacing 0 or −1 gives a distinct defect, on sites c through b+1.
These inputs need no premise that individually supplied sites can be joined.

Since cut 4 would pad to an interval containing cut 5, the first
start is ≥6. Padding increases the start, so the first interval is
a root. Its first spacing list has positive total length since there
are at least three twos through 6. The child lists partition all
spacings after the initial list. Each branching therefore uses at
least one root and there are only finitely many branchings.

A positive spacing (x,y] of width d has total child length
h=P(y)−P(x)−2≥−1. Children and intervening roots fill this length.
If an intervening entry exists, it is a root. No root can overlap
another interval in positive length, since both endpoint lists are
strictly increasing. Thus all child spacings in this case are ≥0.
Contact on either side of an empty root is impossible for the same
reason. The same applies to the initial list. Hence the first
nonpositive spacing on any path is 0 or −1. It costs the unique
possible defect. A length-one root requires unequal neighbouring
letters. Otherwise at high precision both exterior letters must be
changed in a later copy by maximality, producing a triple at one
of the two occurrences. Moving marks across identical letters is
bijective at every finite precision by [transport](../signed-gaps/NOTE.md#transport).

## Terminal positive spacings

Call a positive spacing quiet if it and all its descendants are
positive with exactly one child each. Every intervening site is
bad, meaning its one-letter interval lacks supply. An interval
covering that site would have to lie strictly between the two
consecutive entries or extend one of them.

By [recovery from the itinerary](../signed-gaps/NOTE.md#remaining-positive-gaps) the parity itinerary
of its left cut x under ρ is not eventually periodic. Otherwise two
iterates have the same full mark and same next bad letter, supplying
the earlier instance. Widths one to three cannot stay positive
indefinitely in this setting. Use the [short-gap](../cut-three/NOTE.md#short-gaps) and [inactive-gap](../cut-three/NOTE.md#the-forest-of-gaps) tests
on the whole chain from its first term. It uses only boundedness,
minimum width four and this nonperiodicity. In particular the initial
word is U=1221, X=2211, Y=1122 or Z=11211. After the first step all
widths are four. The first emitted colour is 1 for x even and 2 for
x odd. Only colour 1 works at X and only colour 2 at Y and Z.

Suppose two consecutive quiet spacings in the same list have a root
between them. A one-letter root is impossible by the singleton
calculation for [adjacent inactive gaps](../cut-three/NOTE.md#adjacent-inactive-gaps), since its two neighbours are bad and it
has unequal neighbours. Hence the root is empty. At the next step
it is a two-letter change between quiet spacings of width four.
The coupled calculation in that same section applies to this change. It only
needs the four-word rule on either side and the length and sum of
the change to exclude U on both sides. The alternatives involving
Z are impossible at width four. Thus we have

    U | 12 | Y       or       X | 21 | U .

These cannot adjoin at U since the
required left-cut parities disagree. Each orientation can occur
at most once. At each step the X or Y side fixes its starting
parity and the distance fixes the other, determining all subsequent
gaps, middle words and parities. Two identical orientations would
supply the earlier first bad letter via the identical ρ itinerary.
Different adjacent pairs stay different on padding by strict order.

Consequently there are at most two consecutive quiet spacings in
each list. At any branching with no branching or nonpositive spacing
below it, the children are quiet. There are exactly two, consuming
one of the two orientations. Together with the possible defect this
gives the three-event bound.

## Widths

Every nonquiet positive spacing has an event below or at itself by
finiteness of branching. Children have disjoint subtrees, so their
event counts sum to at most the parent count. With m children of
positive event count, there are at most 2(m+1) quiet children and
at most 3m+1 intervening roots. Thus

    d + floor(d/3) − 2 ≤ h ≤ sum of charged widths + 13m + 11.

The lower bound uses the absence of 111. The upper bound includes
a stopped child of width 0 or −1 as a charged width.

With m=0 the upper bound is 11. With m=1 it is e+24 where e is
the charged child width. For d≥81 this forces e>d. Following a
single charged child must eventually stop or reach a different m,
since the events are finite in number and have fixed finite indices.
This proves d≤80 for one event. For two events a split has upper
bound 2·80+37=197, so d≤149. For three events the corresponding
bounds are 149+80+37=266 or 3·80+50=290, giving d≤219.
In each case any larger width would strictly increase until the
split or stop, a contradiction.

The same list bounds apply initially. With one charged spacing the
total is ≤219+24 and with two or three it is ≤290. Thus the number
of twos through a is λ(a)−b+(b−a)+1≤292. Since there is no 111,
floor(a/3)≤292, giving a≤878. □

## Finite exclusion

**Conclusion conditional on those inputs.** All maximal supplied
intervals from cut 4 form one chain, generated by [a,b] under
[a,b] ↦ [λ(a),ρ(b)]. The only candidates and their forced minimal
short failure are below. Each has exactly one. Existence of such a
supply pattern remains open.

| Root | First contact (left end cut, right start cut) | Failure sites, inclusive |
|---|---|---|
| [6,6] | (16,16) | 16–17 |
| [7,7] | (28,28) | 28–29 |
| [7,8] | (13,13) | 13–14 |
| [8,8] | (33,33) | 33–34 |
| [8,9] | (24,23) | 23–25 |
| [9,9] | (994,994) | 994–995 |
| [10,11] | (43,42) | 42–44 |
| [11,12] | (72,71) | 71–73 |

## Necessary list test

Run [check.sh](check.sh) to compile [contact.cpp](code/contact.cpp) and compare the result with [contact.out](expected/contact.out).
It uses C++17. The largest two simultaneous layers have fewer than
1.02 million rows combined (328 bytes per row with 64-bit bitset
storage). Allow 512 MiB including K and prefix sums and an 8 MiB stack.
K is written run by run after 122, with cut a at string offset a.

Each list consists of spacings separated by new roots. Stop a spacing
at its first contact (width zero or negative). Label each subtree by
its events from the width argument above, with bits 1 and 2 for the two terminal
orientations and 4 for first contact. Labels of different siblings
are disjoint. By the width bounds the maximum positive spacing widths
for 0,1,2,3 bits set are 5,80,149,219. List widths need only run
through 290, including every suffix of a nonnegative list.

At starting cut a store for each label i a bitset of widths of
admitted nonempty lists. Also record the possible single quiet
spacing, unique in width by the local table. Work in decreasing a.

* A spacing of width 0 to 3 has label 4. In fact a positive width
  d≤3 has child strip width at most d since 222 is forbidden. A
  branching would have only spacings of width at most three.
  Each would eventually need a contact since branching is finite
  and a quiet spacing needs width at least four. Two such contacts
  are impossible. Thus a short spacing must proceed alone to contact.
  This also handles a negative child without storing negative widths.
* For a single spacing [a,b] of width 4 to 219 set x=ρ(a), y=λ(b).
  Its child strip [x,y] has positive width. Admit label 0 only for
  1221, 2211 at even a, or 1122 or 11211 at odd a, and require the
  child to be a single quiet spacing. Inherit every nonzero label
  from a child list filling [x,y]. Beyond the horizon omit the child
  test and allow all nonzero labels. Always impose the width caps.
* The remaining case is a terminal branching with two quiet children
  around an empty root. Before padding these are either 1221|2211
  at even x or 1122|1221 at odd x, assigned bits 1 and 2 respectively.
  Indeed of the sixteen ordered pairs from the table all others
  contain a triple or three consecutive doubles (which would give
  222 among run lengths). The indicated parities follow from 2211
  or 1122. Their padded middles are respectively 21 and 12, so the
  orientations are unique by the terminal spacing argument. Test both single quiet children
  when within the horizon.
* Admit the spacing alone or append a separating root with a nonempty
  suffix list. For a singleton after b require unequal exterior letters
  at sites b and b+2, since a deep witness at a maximal singleton has
  both neighbours reversed and neither occurrence can be a triple.
  For an empty root require positive spacing on both sides by strict
  order of endpoints. Combine disjoint labels by union and shift by
  the width already used. The positive-first lists are saved before
  adding the zero-first cases. Their buffer of 223 rows exceeds the
  largest lookahead of 219. A leading zero can only precede a singleton
  or stand alone.

Induction now admits every actual list. Suffix queries move right.
Child queries either move right within the absolute cutoff or use
a separately computed next layer. A positive spacing whose children
would reach outside a cutoff is over-admitted. The initial test even
allows a leading touch next to an empty first root, harmless for
exclusion. Output options sum 2^i over admitted labels i.

## From eleven to eight

Try first roots [a,b] with 6≤a≤878 and b−a zero or one, using the same
singleton test and checking the list filling [b,λ(a)]. By the initial bound
its length is 1 through 290. With absolute cutoff 524288 the program
prints eleven candidates.

For eight, starting at [x,y]=[b,λ(a)], iterate [ρ(x),λ(y)] until
contact. Every positive strip on the way has length at most four.
It cannot be split. In a split every spacing would have width at
most three since an empty separator requires positive spacings
on both sides. That would force multiple contacts. After contact
no new insertion is possible by strict endpoint order. Thus there
is only one initial spacing and no branching anywhere. Every other
entry is an image. The interval correspondence gives the failure
from site y through x+1 at contact, as tabulated.

For the other three, rerun on their initial strips [10,14], [11,16]
and [14,19] through 32 steps. Each layer [L,R] needs only the next
layer [ρ(L),λ(R)] since all queried child strips lie inside it.
At depth zero omit child tests. The largest right cut is below
7.5 million. All three initial lists return zero options. This
excludes every remaining candidate.
