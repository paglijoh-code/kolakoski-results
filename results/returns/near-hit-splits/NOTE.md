# A disagreement near an exact return transfers to cut 3

**Author:** Johnny Paglino

*Version 1.1.*

**Abstract.** Suppose some later cut has the complete parity history of cut 3. A first difference deep in a neighbouring history then forces a first difference at cut 3, with a bounded loss of depth independent of the return. The test works on both immediate neighbours, two sites to the left and, for two specified continuations, two sites to the right. With a fixed later exact hit, unbounded split depths at its left neighbour characterize full occurrence of smooth words.

**Status.** An independent AI reader checked the routes and supplied the direct iteration argument below. Existence of the exact return and of the required disagreements remains open.

**Disclosure.** These results were discovered with AI research tools, directed by the author.

## Definitions

K starts 1221121221221 and lists its own run lengths. Cut x follows
x letters. Let P(x) sum them, λ=P−1, ρ=P+1, and C(x) be the
parities of Pⁱ(x), i≥0. A **split at s** at cut x means some
other cut y≥3 has the first s bits of C(x) and differs in bit s
(numbering from zero). A hit is a cut r with C(r)=C(3).

## Statement

Assume one hit after 3. There is a single finite integer B, determined
by a choice of one sufficiently late hit, with the following property.
Take any hit r≥5 and any one of these cuts x.

* r−2, r−1 or r+1, without any letter requirement.
* r+2 if the two letters following r are 11 or 12.

A split at x at any s≥B gives a split **at cut 3** at a depth
between s−B and s. The witness there is strictly later than 3.
No common letters with the witness at x are required.

In particular, if h bits isolate C(3) among cuts ≥3, meaning that agreement through h bits forces equality of the whole history, no listed x
admits a split at s≥h+B. This is uniform in r, even if no bound
on isolation depths throughout K is given.

## Proof

A prescribed move from x to λx, P(x) or ρx depends on the mark
alone at the level of marks. For P delete the first bit. For the
other two moves additionally cross one letter, respectively the
last of run x or first of run x+1. Their colours depend only on
the deleted bit. Crossing e forward flips the first bit b and
crosses the letter 1+b exactly e times on the remaining bits.
By induction this permutes prefixes at every depth, so the inverse
also preserves first differences. Thus a split at s≥1 becomes
a split at s−1 by the same move on both cuts. Equality of whole
marks is also preserved. Cuts ≥3 stay ≥3.

The possible images in j moves form exactly the cut interval
[λʲx,ρʲx], since neighbouring P values are at most two apart.
For a=4,5,6,7 these intervals cover a tail as j varies. Indeed
the distances λ²a−ρa are respectively −1,0,1,2. A positive gap
of d becomes the sum of the intervening d letters minus two.
The last case starts with K(11,13]=21, so becomes one. A gap
of one closes and contact persists. Both ends go to infinity.

For a=3 the age-one interval is [4,6] and λ²(3)=5. Thus
successive intervals overlap and their union contains every cut
after 3. Take a fixed composition F of moves sending 3 to the
assumed later hit. Each move is strictly increasing, so the orbit
of 3 under F is strictly increasing. Since F preserves equality
of marks, every member of that orbit is a hit.

Choose one z in the
common covered tail. For each a=4,5,6,7 fix jₐ with z in that
interval at age jₐ and fix a route there. Also use j₂=1 since
P(2)=3, and j₃=0. Set B=2+max{jₐ : 2≤a≤7}.

It remains to get from x to a mark C(a) in at most two moves.

* ρ(r−1) is P(r) or λr, and λ(r+1) is P(r) or ρr.
  Since P(3)=5 their marks are among C(4), C(5), C(6).
* For r−2 the word from ρ(r−2) up to P(r) is obtained by
  expanding the last two letters through r with colours 2,1
  (r is odd), then discarding the first site. Inputs 11,12,22
  give 1,11,211, respectively. These are suffixes at cut 5.
  Crossing back from C(P(r))=C(5) gives C(4), C(3), C(2).
  Input 21 gives 21. Now P(r) is odd too, so expanding this
  suffix gives 221. Dropping its first site leaves 21 from
  ρ²(r−2) to P²(r). This is the suffix at cut 7=P²(3).
  The mark at ρ²(r−2) is therefore C(5).
* For r+2 expand 11 or 12 with colours 2,1 and discard the
  last site. From P(r) to λ(r+2) the result is 2 or 21,
  as at cut 5 reading forward. This gives C(6) or C(7).

After these moves apply the route for a to both current cuts.
The first output has mark C(3). The second has a different bit,
so cannot be cut 3 and must be later. At most B bits were spent. □


## Scope

The [strip theorem](../strip-returns/NOTE.md#exact-returns-at-3-or-5) concerns copies in growing intervals. It does not put their first disagreements next to a hit. The uniform bound here only needs isolation of the history at 3. It allows arbitrarily many cuts with that same history.


## A converse with a fixed hit

Assume there is a hit r>3 and fix any such r. The following are equivalent.

1. The listed neighbours, ranging over all later hits, admit finite splits of unbounded depth.
2. The finite split heights at cut 3 are unbounded.
3. The single cut r−1 admits finite splits of unbounded depth.
4. K contains every finite smooth word (Dekking’s conjecture).

The uniform loss bound gives 1 ⇒ 2, and 3 ⇒ 1 is immediate. For 2 ⇒ 3 take a fixed j≥1 such that x=r−1 belongs to [λʲ(3),ρʲ(3)], possible since x≥4. A split at 3 at height t>j with witness z>3 [translates this band](../../structure/cut-three-breaks/NOTE.md#the-band-placements-used), taking x to

    x + Pʲ(z) − Pʲ(3) > x.

At the centres the first difference is at bit t−j. Walking across equal letters in either direction preserves this exact first difference, including at endpoints. Thus the same fixed x works for all requested depths. The loss j in this direction can depend on r.

For 2 ⇒ 4, the [first-return jump argument](../split-return-jumps/NOTE.md#moving-a-missing-height) rules out a missing positive height when an exact tie coexists with unbounded split heights. Every positive height therefore occurs. The [bounded-gap criterion and its converse](../../structure/cut-three-breaks/NOTE.md#statement) now give 4 and also 4 ⇒ 2.

Without assuming a hit, assertion 1 is equivalent to the conjunction of full occurrence and a later exact hit. The argument does not show that full occurrence alone gives an exact hit.
