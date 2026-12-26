# When nearby copies of different ages must line up

**Author:** Johnny Paglino

*Version 1.1.*

**Abstract.** For bands expanded from cut 5, close later copies one or two ages apart have equal displacements. These pairs test marked returns at cuts 3 and 2 respectively, with a right-hand letter required for the cut 3 test.

**Status.** The alignment uses a computer-assisted finite table. Neither return is established here.

**Disclosure.** Developed with AI research tools directed by the author. The proof received independent blind review.

No hypothesis on
the number of marks or on recurrence. Write K = 122112… and P for
its prefix sum. The mark C(x) lists parities of Pⁱ(x) from i=0.
A cut has supply if there is a strictly later match at every
finite precision. An exact match works at every precision.

Aₙ is the word of sites in (λⁿ5, ρⁿ5], where λ=P−1, ρ=P+1.
A copy of Aₙ is ordinary, recorded by its displacement from this
original interval. An extension means the adjacent letter on the
specified side agrees with the original there. Only **positive**
displacements are considered. For n≥17 call copies of Aₙ and
Aₙ₊d close if their gap in intervening sites (zero for contact
or overlap) is less than (4/3)ⁿ.

* For d=1,2 closeness forces the same displacement. For d=2
  the intermediate Aₙ₊₁ occurs at that displacement too.
* Cut 3 has supply iff for unbounded n there is a close d=1
  pair with **one correct letter on the right of Aₙ₊₁**.
* Cut 2 has supply iff for unbounded n there is a close d=2
  pair, with no added letter test. This is a test of agreement at every finite precision. The witnesses may vary. Equivalently, the tail starting at site 3 is recurrent.
* Without cut-3 supply, the graph of close pairs at distances
  d=1,2 on all sufficiently high copies is a matching. Every
  pair has d=1. Both outer letters (left of Aₙ and right of
  Aₙ₊₁) are wrong. The other two are correct.

In particular [the exact-return theorem](../strip-returns/NOTE.md#exact-returns-at-3-or-5)
can place both ages in the same moving strip from a single
exact tie at 5. This gives neither closeness nor the required
exterior letter. No strict separation between supply at cuts
2 and 3 is claimed.

## Pullback

Write Jₕ(x)=[λʰx,ρʰx] in cut coordinates. An ordinary Aₕ copy
is Jₕ(x) with C(x) agreeing through h bits with C(5). To see
this, one padding adds the last letter of one run and the first
of the next exterior run, enclosing all the complete interior
runs. The exposed changes locate the two boundaries, even
for an empty parent. Reading the runs restores the parent
word and its starting parity. The mark at the first boundary
is the parent mark with one bit deleted. Walking it across
the common pad letter preserves agreement, by the invertible
letter walk in [the short bridge check](../exact-ages/NOTE.md#short-check).
Iterate, or expand in reverse for the converse. Strictly later
copies correspond since λ increases strictly. The exterior
test on either side passes through a padding unchanged since
the letter beyond the pad tells if the exterior run has length
one or two.

Write x for the source of the older copy Aₙ₊d and y for that
of Aₙ. Pull both back n times. The resulting point y is at
distance at most eight from J_d(x). Indeed a gap g≥9 expands
to at least g+floor(g/3)−2, by absence of 111. Subtracting eight
gives growth by at least 4/3. All cuts of J_d(x) match their
counterparts in J_d(5) through 17 bits. Compare y with the
nearest such cut, including y itself if inside. By the first
table of [the short bridge check](../exact-ages/NOTE.md#short-check) (run [check.sh](../exact-ages/check.sh)), between
the corresponding marks at this precision the only triple-free
walk through length eight is the actual forward segment of K,
if it fits. The original intervals are [6,8] and [8,13].
Thus y is strictly to the left. The intervening word is
respectively 2 or 212, exactly as from 5. The translations
coincide upon re-expansion, since the full joined word and
the starting n bits match.

## What the contact recovers

For d=1 this says y=P(x)−2=:f(x), and the two letters ending
at P(x) are 21. Thus Kₓ=1 since x is odd. Conversely this
letter gives the same 21, and walking back gives f(x) the
required n bits. The gap of one disappears on padding.
At f(x) the right letter is 2 and the left letter is 1 iff
K at x−1 is 1, by the length of run x−1.

A correct right extension of Aₙ₊₁ now gives K at x+1 equal
to 2, so the change 1|2 at x decodes to a cut-3 match through
n+2 bits. The parent is odd and strictly later than 3 since
P(3)=5. Conversely any such match gives x by applying P,
with this change and hence the required pair.

For d=2 the restored word from y through P²(x) is 21221,
as from 5 through 10. The final 1 ends run P(x), after
a complete 22 and a complete singleton 1. Thus the letters
ending at P(x) are 121. This gives K at x−1,x equal to 11.
The preceding letter must be 2. Moving back over 211 gives
a later cut-2 match. Also z=f(x) matches 5 through n+1 bits,
and f(z)=P²(x)−5=y. Applying the d=1 correspondence twice
places the intermediate copy with the same displacement.

Conversely take a later cut-2 match a through n+4 bits.
P(a) is odd and ends in 2 because a is even. Hence x=P²(a)
matches 5 through n+2 bits and ends in 11. This gives both
successive pairs and their common displacement. The gap 212
from 5 to 8 becomes 212, 121, 11 and then empty by padding.

Finally a d=1 pair has its two inner extensions by the letters
at x and after y. Either outer extension would give cut 3 or
cut 2 as above (a match to 2 gives one to 3 by P). Distinct
contacts at a common vertex would require three successive
ages at one displacement, hence a d=2 contact. This proves
the matching assertion. All decoding and alignment arguments
also preserve whole marks if the input matches are exact.


## Recurrence from site 3

Write H for K starting at site 3. Because λ(2)=2, the words in
Jₕ(2) are prefixes of H of unbounded lengths. The pullback
argument above applies with 2 in place of 5. A later h-bit
match at s>2 puts this prefix at cut λʰ(s)≥3+h, since
λ(x)≥x+1 for x≥3. In the other direction, any later occurrence
of the prefix decodes to a later h-bit match. Thus supply at 2
is equivalent to recurrence of H. Every factor of H lies in one
of these prefixes.

Consequently the close pairs two ages apart at unbounded
heights test exactly the disjunction in
[Three predecessors, Theorem D](../../structure/three-predecessors/NOTE.md).
Either K contains every smooth word or a later cut has the
whole history of cut 2. The pair test alone does not select
the second alternative.
