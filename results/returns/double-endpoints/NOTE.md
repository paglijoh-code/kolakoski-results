# From separate endpoint matches to returns of two-letter words

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** At every sufficiently high precision, require a pair to recur with its starting bits whenever its two endpoint histories recur separately at that precision. Testing doubles after cuts ≥5 is equivalent to a later match at cut 4 at every precision. Testing all pairs after cuts ≥4 or ≥3 gives the corresponding test at cut 3 or recurrence from site 3, respectively.

**Status.** The equivalences are unconditional. The return questions remain open. Independent AI readers checked the double test, its extension to all pairs and the early cases by hand.

**Disclosure.** Developed with AI research tools directed by the author. The component proofs received independent hand review.

K = 1221121221… is the sequence of its own run lengths. Sites
start at 1. Cut x follows x sites. Write P(x) for their sum and
C(x) for the parities of x,P(x),P²(x),… in order. A copy of
[x,y] through precision q repeats the letters from site x+1 to
site y and the first q bits of C(x). Write **strong** when
there are arbitrarily late copies through each finite precision.
The copies may change with the precision. Allow x=y, testing
just a cut. A site i denotes the placement [i−1,i].

Let V_q be the set of q-bit histories occurring at arbitrarily
late cuts of K. Consider this test.

> For some q₀≥1 and every q≥q₀, take any actual double
> [s,s+2] in K with s≥5. If the q-bit histories at s and s+2
> both belong to V_q, then this double has arbitrarily late
> copies through precision q.

The witnesses at the two endpoints in the premise are independent.
There is no premise on the middle, on the two single sites, or
on places with unequal letters.

**Theorem 1.** The following statements are equivalent.

1. The test holds.
2. Site 6 is strong.
3. Every site from 6 onwards is strong.
4. Cut 3 or cut 4 is strong, possibly both.

The test has not been established for K.

## Two more placements

Write D for the test on doubles, B(x) for strong supply of the empty
interval at cut x, and J_b for the same test on every placed pair with left
cut at least b. One threshold works for all placements in each test. H is
the tail starting at site 3. Recurrence of H means arbitrarily late ordinary
copies of every prefix of H. Forward supply asks for one strictly later
copy at each finite precision. Strong supply asks for arbitrarily late
copies at each finite precision.

**Theorem 2.** Each row gives an equivalence.

| Pairs subject to the endpoint rule | Equivalent condition |
|---|---|
| D, or equivalently J₅ | B(4) |
| J₄, adding the 12 at [4,6] to J₅ | B(3) |
| J₃, adding the 11 at [3,5] to J₄ | B(2), equivalently recurrence of H |

## Proofs

### Indices and operations

The values of P at 0 through 7 are 0,1,3,5,6,7,9,10. Run i occupies
[P(i−1),P(i)] and has colour 1 for i odd and 2 for i even. In particular,
at a change with middle cut P(i), the ordered colours recover i mod 2.
Matching a copy there at precision q recovers a copy of cut i at precision
q+1, since deleting the first bit of C(i) leaves C(P(i)). Matching the
left end of the change suffices by crossing its first letter. A double is
a full run, whose colour gives the parity of the preceding run index.
Its left q bits thus recover the preceding index through q+1, and the run
length gives the letter 2 at the decoded site. P is strictly increasing
and P(j) ≤ 2j, so both decodings preserve strict lateness and escape.

Crossing a prescribed letter e flips the first bit d and acts on the
remaining bits by e crossings of colour 1+d. This is bijective by induction
from length zero, recovering d before undoing those crossings. Thus matched
words transport equal histories to every cut in them. A pad starts at
λ(x)=P(x)−1 and ends at P(y)+1. Its exterior letters are fixed by the
run parities, and its interior runs by the word and starting parity. At
P(x) delete the first history bit, then cross one known letter backwards.
Source precision q+1 therefore supplies pad precision q. Strict increase
of λ preserves strict lateness and escape. Restrictions preserve both too.

### D, J₅ and B(4)

J₅ implies D by restriction. To verify D implies strong site 6, suppose
some cut x≥5 adjacent to a 2 fails membership in V at some precision.
It fails at all higher precisions by truncation. At any failed precision
q+1 with q≥q₀ choose that site i=x or x+1 bearing 2. Its double at
P(i−1) cannot have arbitrarily late q-copies, since decoding and
restriction would supply the failed cut. Its left cut is at least
P(x−1)≥x+1 by the 2s at sites 2 and 3. Contraposition of D gives a
failed endpoint through q. Both endpoints touch 2, inside for 22 and
outside for 11 because both neighbouring runs exist. Starting at
arbitrarily high n gives failed cuts at least x+n−q₀ at precision q₀.
There are finitely many q₀-bit strings, each absent from V at that
precision occurring at only finitely many cuts. This is impossible.
Consequently cuts 7 and 9, bounding the double 22 from site 6, are
strong. D and decoding give strong site 6, truncating for small precisions.

From strong site 6 take copies escaping at increasing precisions. On a
subsequence the preceding letter is fixed. If 1, the change at the left
cut matches the change at cut 5=P(3), giving B(3). If 2, the next letter
must be 1, so the change at the right cut matches cut 6=P(4), giving
B(4). The matching right history follows by crossing the copied 2.
In the first case the pad of cut 3 is [4,6], which contains cut 4.
Thus either case gives B(4).

Conversely B(4) pads to [5,7], containing site 6. Padding site 6,
[5,6], gives [6,10]. The intervals [5,6] and [6,10] touch. Each successive pair still
touches or overlaps since P is increasing and pads extend both images
by one. Right ends increase by at least one. Left ends increase here
since λ(x)≥x+1 for x≥5. Hence every site ≥6 and every cut ≥5 is strong.
Every double starting at s≥5 is the image of a site ≥6, since the only
earlier sites bearing 2 are 2 and 3, whose images start at 1 and 3.
Padding and restricting give the double. Every change starting at s≥5
is the pad of the cut i with P(i)=s+1≥6=P(4), so i≥4. Cut 4 is covered
by B(4) and later cuts by the site argument. This supplies every pair
in J₅ at all precisions without the endpoint premise. Thus J₅ ⇔ D ⇔ B(4).

### J₄ and B(3)

J₄ includes J₅, hence supplies cuts 4 and 6. Its only additional
placement is [4,6]=12. The two ends are in V at every precision, so
J₄ supplies that word at every sufficiently large precision and hence
at every finite precision. Its middle cut is 5=P(3). Decoding the
change gives B(3). Conversely B(3) pads to [4,6] and supplies B(4)
by restriction. This covers the extra placement and all of J₅, giving
J₄ with no endpoint premise needed.

### J₃, B(2) and H

J₃ includes J₄, hence B(3) and B(4), and the latter supplies cut 5.
The extra placement [3,5]=11 is exactly run 3 because P(2)=3 and
P(3)=5. Both endpoint premises hold. J₃ supplies the double through
arbitrarily high precision, and decoding supplies site 3, [2,3], hence
B(2). Conversely λ(2)=2, so successive pads of [2,2] all start at
cut 2 and their right ends increase without bound. B(2) supplies all
these pads strongly and therefore every finite subinterval starting
at or after cut 2 strongly. This gives J₃ and ordinary recurrence of H.

For the converse from ordinary recurrence, let I₀=[2,2] and Iₖ₊₁ be
the pad of Iₖ. Each Iₖ is a prefix of H. A copy of a pad [P(x)−1,P(y)+1]
has both displayed changes, after its first and before its last letter
(the same change if x=y). All intervening runs are complete. The
first change has cut P(j) and determines j mod 2. Reading intervening
lengths gives a copy of [x,y] starting at j. Crossing the first letter
transports q matched bits to P(j), so prepending the recovered parity
gives q+1 matched bits at j. This works from q=0 and preserves escape.
Decode ordinary late copies of Iₖ exactly k times to obtain late copies
of cut 2 through k bits. This proves B(2) with no history requirement
on the original H returns.

### Forward versus strong

For any test here, even if the conclusion asks only for a strictly
later q-copy, the original strong-premise implication follows. Otherwise
choose the last occurrence at or after the given placement of its word
and left q bits. The right q bits agree by crossing. Both endpoints
are still in V, so each has a strictly later witness independently.
The test applies to this last occurrence and contradicts lastness.
This also covers replacing the endpoint premises by strictly later
witnesses. In reverse, each proved equivalence supplies every tested
word unconditionally, so those variants follow too.

Forward B(4) pads to forward site 6 and by the same covering argument
to every forward site ≥6. At fixed q each later copy is itself among
those sites. Iteration gives arbitrarily late copies with the same
letter and q bits. Thus site 6 is strong and the argument above gives
B(4). Forward B(3) pads to forward [4,6] and forward cut 4. Now every
pair from cut 5 onwards is strong. A strictly later q-copy of [4,6]
starts at least at 5 and therefore has arbitrarily late q-copies.
This gives strong [4,6] and B(3) by decoding. For forward B(2), at
desired q and any k take a strictly later copy through q+k. After k
pads the target still starts at 2 while the copied left cut increases
by at least k since λ(t)≥t+1 for t≥3. Restriction gives B(2).
These are specific reasons for upgrading forward supply. A fixed later
match at all precisions alone would not generally justify escape.

If ordinary H recurrence is weakened to a single later occurrence
of each prefix, the same k decodings instead give forward B(2).
The preceding argument then gives B(2) and arbitrarily late returns
of every prefix. Forward supply of site 3 implies forward B(2) by
restriction and therefore also upgrades to strong supply.

## Including the two early doubles alone

If we add the early doubles to D without adding the unequal pairs, the criterion becomes
the disjunction of recurrence of H = K₃K₄… and the case
where cut 4 is strong but cut 3 is not strong. To see this,
the only additional doubles start at cuts 1 and 3. If cut 3
is not strong, require the threshold to be large enough that
its history through that length does not recur. Both early
doubles then have a failed endpoint at every tested precision.
If cut 3 is strong, the test gives strong supply of 4 and
hence of 5 by padding. Applying the enlarged test to [3,5]
then gives strong supply of the 11 there. This double decodes
to site 3. The pads of site 3 start at cut 2 forever, since
P(2)−1=2. Their right ends tend to infinity. They therefore
give recurrence of H.

Conversely suppose H recurs. Every interval starting at
a cut ≥2 has recurrent pads of all orders because their left
cuts remain ≥2. Decoding gives strong supply. Indeed the first
and last changes expose the complete intervening runs, and
the colour and the history at the first change recover one
extra bit of the parent as in 22. Decoding keeps copies
arbitrarily late for each fixed number of steps. In particular
site 3 and cut 4 are strong. The remaining double [1,3] has
a failed endpoint at cut 1 for all sufficiently large precisions
unless cut 1 is strong. In the latter case its pad [0,2]
is strong and includes site 2. The padding formula at x=1
is valid since the last site of run 1 exists. Site 2 supplies
the double [1,3]. Thus the enlarged test holds in both cases.

In particular no strict separation of the restricted test
from H recurrence is asserted. Neither its statement nor this
comparison supplies the missing later matches at cut 3.

## Relation to other counts

By [the gap for minimal losses](../minimal-losses/NOTE.md), J₃ is also equivalent to having at most one placement of a minimal loss in total. The test on doubles starting at cuts ≥5 gives strong supply at every site from 6 on, so Section 2 of the same note bounds that count through length n by O(log n). This estimate allows growth on the logarithmic scale.
