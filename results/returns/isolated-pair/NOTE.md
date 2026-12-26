# Two isolated copies obstruct arbitrarily late marked returns

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** Suppose a finite prefix of the parity history at cut 3 has no later match. If a marked interval has another copy at each precision but fails to recur arbitrarily late, two empty or one-letter intervals have exactly two joint starts at some precision, with different letters on each side.

**Status.** The proof was independently checked by hand. The hypotheses and consequences are stated separately.

**Disclosure.** These results were discovered with AI research tools, directed by the author.

---

K starts 122112 and gives its own run lengths. P(x) sums the
letters through site x. The history C(x) lists the parities of
x,P(x),P²(x),… . A cut interval [a,b], a≤b, represents the sites
a+1 through b. A copy at precision r is the same word at a
nonnegative cut matching C(a) through the first r bits. An exact
copy matches the whole history. Include the original in counts.

Call an interval **supplied** if for every finite r some copy is
at a cut *different* from a, on either side. It is **strong** if
there are arbitrarily late copies at every finite r. It is
**weak** if supplied but not strong. Allow the word to be empty.
Use maximality by inclusion among supplied intervals starting
at cuts ≥4.

Assume **A**. Some finite prefix of C(3) has no later match.

**Claim.** If any weak interval starts at a cut ≥4, there are
two distinct maximal supplied intervals of the same length zero
or one at cuts ≥4 with the same word and history. At some finite
precision these two starts are the only copies. Their immediately
preceding letters differ and their immediately following letters
differ. No bound on the number of words of any multiplicity is
needed.

More precisely, for each such weak interval J we can choose such
a pair so that a padded image (possibly zero steps) of one member
contains an exact copy of J, possibly J itself. Thus if there is no
such pair, one other copy at each precision forces arbitrarily late
copies at each precision for **every** supplied interval at cuts ≥4.

## Transport

Crossing a letter e transforms a history with first bit i by
flipping i and crossing the letter 1+i exactly e times on its
tail. Indeed run x+1 occupies K(P(x),P(x+1)] and has that
colour when x has parity i. This rule is bijective on histories
of each finite length, by induction starting with zero bits.
It preserves agreements through any common word. Strength passes
to every cut subinterval.

Write λ=P−1 and ρ=P+1. A pad of [u,v], u≥1, is
[λ(u),ρ(v)]. It displays the last site of run u, the complete
runs u+1 through v and the first site of run v+1. Its first
and last changes, coincident if u=v, locate the two outer
boundaries in every copy. The intervening runs recover their
lengths and the first colour gives the parity of u. Crossing
the pad's first letter places the remaining r bits at P(u).
Conversely the parent word, its first parity and r further
bits determine the padded word and its first r bits. Thus
precision r on the pad corresponds bijectively to precision
r+1 on the parent among copies at **positive** parent cuts.
The bijection sends starts y to λ(y), preserves order and
preserves escape to infinity. It works also for exact copies.

## Excluding the beginning

No x≥4 has the same history as a cut among 0,1,2,3. The case
3 is A. Equality with 2 would give equality with 3 at P(x).
For y=0 or 1, P(y)=y. Under an exact tie at x, expand [y,y]
repeatedly with only the right pad. This operation sends [u,v]
to [P(u),ρ(v)] and preserves exact copies by the run colours
and deletion of the first history bit. The intervals [y,ρⁱ(y)]
therefore have later copies at Pⁱ(x) and cover arbitrarily
long prefixes from y. They contain any specified pad iterate
of [3,3]. But an iterate of depth equal to the excluded
precision in A has no later copy by decoding. Also [3,3] has
no other-cut supply, since a tie with an earlier cut would
require equality with 0,1 or 2. Their histories start with even
parity or are all ones, whereas C(3) starts 1110.

Hence for any fixed start ≥4 sufficiently precise copies
exclude all four earlier cuts. In particular the restriction
to positive parent cuts in the pad rule costs nothing for
supply or strength there.

## Maximize over the exact copies

Fix a weak interval J. At some precision it has finitely many
copies. Increasing the precision eventually leaves exactly its
full matches, of which there are at least two since J is supplied.
Every full match is weak and all start at cuts ≥4.

At a fixed start ≥4 the lengths of supplied intervals are
bounded. Otherwise there are arbitrarily long prefixes there
with a copy at another cut. If earlier copies give unbounded
lengths, one fixed earlier cut gives an identical suffix. This
makes that suffix periodic. In the later-copy case each fixed
prefix there has a later copy. In either case a sufficiently
deep pad of [3,3] has a later copy, since λⁱ(3) tends to infinity.
This contradicts A.

Consider all supplied intervals at cuts ≥4 containing any full
match of J. The finitely many full matches bound their possible
left endpoints, so the preceding bound gives a longest such
interval I. It is weak because strength would pass to the
contained copy of J. All its full matches contain full matches
of J by transport. They too are weak and maximal by the choice
of length. If two agreed in either exterior letter, extending
them on that side would give longer supplied intervals by
transport, impossible. A left extension starting at 3 would
already supply [3,3]. Thus full matches disagree pairwise
on each exterior letter. The alphabet is binary, so there
are exactly two. At some finite precision these alone remain.

## Return to short words

If their length is at least two, both ends of the word must
be changes. At a double all copies have the opposite neighbour
on the outside by absence of triples, contrary to the exterior
disagreement. Thus the intervals are pads. Their parents start
at cuts ≥3 since λ(3)=4. The two parent starts are distinct
exact matches by decoding, so neither is 3. The parents are
weak since strength passes to pads. They are maximal since a
strictly larger supplied parent would give a strictly larger
supplied pad. By the bijection and exclusion of early cuts
there are exactly two full matches of the parent, and again
at some finite precision no others. Their exterior letters
differ on both sides by maximality as above. Each removal of
pads strictly decreases the length. Iteration proves the
assertions. □
