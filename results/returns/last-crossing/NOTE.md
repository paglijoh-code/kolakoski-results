# Where the last recurrent exception can cross a band at cut 5

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** Suppose that sufficiently long recurrent words never occur a positive finite number of times at one starting parity, yet cut 5 lacks arbitrarily late matches at some precision. The last recurrent exception starting at or after cut 5 either stays in its designated band or crosses at prescribed endpoints. In the crossing case two short intervals and their iterated pads give every maximal interval with arbitrarily late marked copies.

**Status.** An independent blind AI reader checked the proof. The numerical lower bound on the crossing index uses the published computer-assisted twelve-bit result. The hypotheses and the occurrence of a crossing are open.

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
