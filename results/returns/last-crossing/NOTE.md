# Where the last recurrent exception can cross a band at cut 5

**Author:** Johnny Paglino

*Version 1.1.*

**Abstract.** Suppose that sufficiently long recurrent words never occur a positive finite number of times at one starting parity, yet cut 5 lacks arbitrarily late matches at some precision. The last recurrent exception starting at or after cut 5 either stays in its designated band or crosses at prescribed endpoints. In the crossing case two short intervals and their iterated pads give every maximal interval with arbitrarily late marked copies.

**Status.** An independent blind AI reader checked the proof. A second blind AI reader checked the additional one-bit and offset arguments by hand. The numerical lower bound on the crossing index uses the published computer-assisted twelve-bit result. The hypotheses and the occurrence of a crossing are open.

**Disclosure.** These results were discovered with AI research tools, directed by the author.

## Definitions

Use one-based K=1221121221221… equal to its list of run lengths.
P sums to a cut, λ=P−1, ρ=P+1. C(x) lists the parities of Pⁱ(x)
starting at i=0. The placement [x,y] reads sites x+1 through y.
Its depth d is the least number of initial bits of C(x) for which
there are only finitely many copies matching both word and bits.
Thus zero means transient, 0<d<∞ means ordinary recurrence without strong supply, and infinity means strongly supplied. Include bare cuts.
Write dₖ for the bare depth at k and sₖ for the depth of site k.

Let E(n) count recurrent length-n words having a positive finite
number of occurrences at one starting parity. Assume E eventually
vanishes and bare cut 5 is not strong. This includes the branch of
interest in which bare 5 has no later copies at some precision.
Use the [common cutoff for recurrent intervals](../parity-trimming/NOTE.md#a-common-cutoff-for-recurrent-intervals-and-eventual-vanishing-of-e), implication 4 to 3.

## Statement

Among placements of positive finite depth with start ≥5 choose
the greatest starting cut x and then the shortest word W=[x,y].
Every later copy of W is at the other parity, so W has depth one. Both deletions of
one end letter are strong.

Write lᵢ=λⁱ5 and Rᵢ=ρⁱ5. Choose i by lᵢ≤x<lᵢ₊₁.
Either W lies in [lᵢ,Rᵢ], or

    x=lᵢ₊₁−1,    y=Rᵢ+1.

In the second case, called crossing here, i≥1 and

    d₃=i+2,    d₅=s₆=i+1,    s₇=i.

In particular there are arbitrarily late matches at cut 3
through i+1 bits. Counting the existing computer-assisted bound
[Parity columns, Lemma 2(c) and its remark](../../structure/parity-columns/NOTE.md),
i≥12 since all 12-bit prefixes occur arbitrarily late.

The maximal strong intervals with starts ≥4 in the crossing case
are exactly [6,6], [7,8] and all their iterated pads. This conclusion requires no defect count.

## Selecting the actual placement

By the common cutoff there are finitely many candidates. The bare
cut 5 is one. A later copy at the same parity would itself be
strong by maximal x, but need not have the same higher bits.
To exclude it, use the pad [λx,ρy]. A same-parity copy of W
starting at x′>x pads to the same ordinary word as the original
pad and is strong there. So the original pad is recurrent.
It is also nonstrong by decoding and starts later than x,
a contradiction. This proves the assertion about every later copy.

Here and below, mere recurrence at the true parity also gives
recurrence of the pad, directly contradicting maximality as above.
Both parities occur arbitrarily late for each letter since 11 and
22 occur arbitrarily late. Indeed if either double vanished, runs
of that colour would all be singletons in the tail. The corresponding
parity of K would consist of 1s, forcing the other parity to be
2 by absence of triples. An alternating tail contradicts K reading
its own runs. Thus W has at least two letters. Its two deletions are recurrent.
Maximal x and then minimal length give strong supply for them.
At sufficiently accurate late copies of either deletion the
remaining letter is necessarily changed, since otherwise W
occurs again at its original parity.

For the pad rule see [Marked intervals](../one-defect/NOTE.md#marked-intervals).
A pad uses the last symbol of run x, all interior runs and the
first symbol of run y+1. Its q-bit copies correspond to (q+1)-bit
copies of the parent by reading the changes at the ends.
A matched additional letter on either side is equivalent to
matching the corresponding parent flank since the exposed run
has length one or two. Crossing a fixed letter preserves precision.
In particular the pad depth is max(d−1,0), leaving infinity fixed.

No strong interval starting at lᵢ≤t<lᵢ₊₁ can reach Rᵢ+1.
Apply the [cut 5 endpoint argument](../one-defect/NOTE.md#when-the-empty-cut-5-has-supply) with endpoint 5.
For clarity, for lᵢ<u≤t write u=λʲ(r) as in
[Three predecessors, Theorem A(b)](../../structure/three-predecessors/NOTE.md#1-results).
Then j<i, since no integer lies between 5 and 6 and r≥3 is a
root (if j≥i, λ^(j−i)(r) would be strictly between 5 and 6).
Thus r+1≤λ^(i−j)(6)≤ρ^(i−j)(5) using λ6=ρ5=8.
The letter at u is forced by reading through ρʲ(r+1)+1≤Rᵢ+1.
Restore letters back to lᵢ and decode the whole band to obtain
strong supply at 5, impossible.

Apply this bound first to [x,y−1], then to [x+1,y] if
x+1<lᵢ₊₁. This proves the stated alternative. At i=0,
x=5 and y≤6 would leave at most one letter, so i≥1.

## The crossing calculation

The middle after deleting both exterior letters is
[lᵢ₊₁,Rᵢ], the (i−1)-fold pad of cut 8. Reading both flanks
back through those steps restores the double on sites 8–9
at precision i−1. A double is a complete run. Its colour fixes
the run parity and its starting mark gives the remaining bits
of the parent. Thus recurrence of W gives i-bit copies of
site 6, the length 2 of that run. Hence d₅≥s₆≥i+1.

Site 7 cannot be strong. At a marked copy of this 1 after cut z, a preceding 2 lets us
cross back to match cut 5. Otherwise the following letter is 2
and decoding the change at z+1 matches cut 5 one bit deeper.
The i-fold pad of site 7 starts at λⁱ6=lᵢ₊₁>x, so must be
transient. Therefore s₇≤i. The first pad of cut 5 contains
site 7, whence s₇≥d₅−1. This gives all three stated depths at
5 and sites 6,7.

Take arbitrarily late i-bit copies of site 6. After their 2
there must eventually be another 2. Otherwise crossing the first
one would give arbitrarily late i-bit copies of site 7. The letter
before 22 must be 1. Reading that change gives an odd parent
cut with i+1 bits of C(3) since P(3)=5. Hence d₃≥i+2.
Conversely applying P gives d₃≤d₅+1.

## The two families

The (i+1)-fold pad of cut 3 is recurrent. Its suffix starting
at lᵢ₊₁ is therefore strong by maximal x. This is the
(i−1)-fold pad of [8,10] since ρ²3=10. Decode to [8,10],
itself the pad of cut 6. The strong right-end deletion of W
likewise gives [7,8] by decoding the middle with its left flank.

Neither interval [6,6], [7,8] extends. Cut 5 and site 7
are nonstrong, and the double on sites 8–9 would give strong site 6.
Their pads remain maximal by the flank tests. The first pads are
[8,10] and [9,13]. The next pad of [8,10] is [11,16]. These
successive overlaps persist on padding, so all sites from 8
on are covered. This leaves no other maximal interval of width
zero or one, as cut 4 would pad over cut 5.

Any longer maximal strong interval starting at t≥6 decodes.
Indeed choose u,v by λu≤t<λ(u+1) and ρ(v−1)<b≤ρv for its
right endpoint b. Then u≥5 and v≥u. A missing letter of the
enclosing pad is forced by a double at that end, as in the [trimming proof](../parity-trimming/NOTE.md),
so maximality gives the whole pad. Its parent is strong, maximal
and shorter. Iteration proves the list is exhaustive.

## Limit

The first case has not been excluded. Even in the crossing case
i is one fixed index, so the actual copies just obtained do not
give unbounded precision at 5. Recurrence of the tail from site 3
would already supply the target at 5. No converse is asserted.

## Testing one more bit at cut 5

Keep the assumptions above. In this section y denotes a later cut, independent of the endpoint in the earlier proof. Write d_z for the bare depth at z. Put
h=d₅−1. The input is arbitrarily late y matching the h bits at 5.
The target here is a single later cut through h+1. It need not give
arbitrarily late hits. Recurrence from site 3 would give all precisions.

### Where one hit would suffice

Such a cut z would have d_z=h+1 by equality of the initial bits.
Thus the h-fold pad of z is recurrent but not strong. This contradicts
maximality if λʰz>x. In particular i=h suffices, even in crossing, since z≥6 and λʰ(6)=λ^(h+1)(5)>x when i=h.
There is also a direct contradiction if the h-fold pad of 5 contains
W. Padding the two cuts then gives a later same-parity W. In general
a single transient repeat is possible by the definitions.

### At the first boundary

Look after y. If the next three letters are 212, then y+2 carries
the h bits at 7 by crossing 21. The change 1|2 there decodes to an
odd z with P(z)=y+2. Thus z>5 and C(z) matches through h+1.
This is also the case of a 1 after the cut with mark C(4) recovered
from the 2|1 at y+1. The same decoding with 211 yields a 2 instead.
An initial 22 forces 1 at y, so gives a cut matching C(3) through
h+1 with next letter 2. A leading 1 need not give either decoding.

Here h≥12 by the twelve-bit result, and the following calculation needs only h≥3. The first two bits of C(5) and C(7) differ at bit two. A walk of
two sites from the former to the latter must have odd sum.
Between 12 and 21 the expansion starts with colour 2, so the words
211 and 221 have opposite sum parity. Thus only 21 works at three
bits. A later C(5) hit via 1|2 at exactly y+2 cannot avoid the 212.
This is a test of the entrance identity, not an assertion that the
needed context occurs.

## How close can the new boundary be?

At precision h≥5 let y>5 match C(5) through h bits. Seek z>5
matching C(5) through h+1. For K_z=1 the solutions z are in
bijection with all such y having 212 after them, via y=P(z)−2.
Indeed the singleton run of 1 at P(z) is surrounded by 2s. Walk
back from C(P(z)) matching C(7) through h. The converse is the
1|2 decoding at the first boundary above. For K_z=2 we would see 11|2 at P(z).

Could a nearby 1|2 do the job without 212 after this particular y?
In each test let W denote the intervening word in reading order.
Its sum is the displacement after applying P, then the sum of its
alternating expansion gives the next displacement, and so on.
We only use parities. The relevant lists begin

    5,7,10,15,23
    7,10,15,23,34.

### One step

If |P(z)−y|≤4 then P(z)=y+2 and 212 follows y. Indeed the
displacement is even, zero fails at the second bit and +2 was
checked at the first boundary above. For −2 the odd sum and odd sum after expansion
require 21. Its expansions 221,11221 give odd final sum instead
of even.

At ±4 odd sum leaves 1121,1211,2122,2212. Odd sum after expansion
leaves 1211,2122 respectively ending in 1 or beginning with 2.
For +4 only 1211 ends correctly. Its expansions 21121,2212112
give odd final sum instead of even. For −4 only 2122 starts
correctly. Its expansions 2212211,11221221121 then a word of
sum 24 give even final sum instead of odd.

### Two steps

If |p−y|≤5 for p=P²(z), then p=y+5 and 212 follows y.
The displacement is odd. Run z ends with 1, and run z+1 begins with 2, so K at P(z) and P(z)+1 has values 1 and 2 respectively. Thus λ²(z)=p−2 and ρ²(z)=p+3. Padding twice consumes two of the h+1 matched bits. The cut interval [p−2,p+3] is the
twofold pad [8,13] copied through h−1 bits. At offsets +1,−1,−3,
the cut y would therefore match 9,11,13 respectively, all excluded
at three bits. At +3 a one-letter walk would go from 5 to 8. The
sum must be odd so the letter is 1, expanding to 2, of even sum
instead of odd. At −5 a two-letter walk would go from 13 to 5.
The list for 13 starts 13,20,30,45. Odd sum then even sum forces
12, expanding to 211 then 1121 with odd sum instead of even.
At +5 a three-letter walk goes from 5 to 8. Odd sum leaves
122,212,221 and only 212 expands to odd sum.

These are necessary tests for a nearby solution. They do not
produce a solution. They leave all distant offsets open. The two tests force the same context 212 after y. They need not refer to the same solution z.
