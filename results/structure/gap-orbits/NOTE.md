# Three distinct orbits forced by a persistent four-site gap

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** Under a uniform bound on disjoint failures per row, arbitrarily late failing sites force three rows in the intersection of the hull with its letter exchange. Two rows agree with the third on opposite half-lines, yet share no tail with each other even after translation or letter exchange.

**Status.** Conditional results. Neither the row bound nor the existence of arbitrarily late failures is established. The tests do not settle recurrence of the Kolakoski sequence.

**Disclosure.** Developed with AI research tools directed by the author. The arguments received independent blind review. The finite cases are checked by hand.

## Claim and exact contrapositive

Use K=122112…, with run i of length K_i, colour 1 for i odd
and 2 for i even. P sums through a cut, λ=P−1, ρ=P+1.
C(a) lists the parities of Pⁱ(a) from i=0. Strong supply
of (a,b] means that at every finite precision r, arbitrarily
late copies of the word occur with their starting cut matching
the first r bits of C(a). Allow a=b. For a site take its
one-letter interval.

Assume the **strong row bound** of [Four missing sites](../../returns/signed-gaps/NOTE.md).
The number of disjoint nonempty intervals lacking strong supply
in each (Pⁱ(2),Pⁱ⁺¹(2)] is uniformly bounded. Finite liminf
F(n)/n suffices, where F counts length-n words of positive finite multiplicity. Let X_K be the two-sided hull of K,
consisting of the rows whose finite words occur arbitrarily late in K. Let J exchange 1 and 2, and Z=X_K∩JX_K.

If arbitrarily late sites lack strong supply then the following
three **distinct** points exist together in Z. Index them so
the middle four sites are 1 through 4.

* z has 2211 there.
* p agrees with z at all sites ≤0 and differs at site 1.
* q agrees with z at all sites ≥5 and differs at site 4.

In fact the central words of p and q satisfy one of the rows
below, where an asterisk is unspecified. We will also show that these points can be chosen in distinct shift orbits even up to exchange. The two alternatives p and q then share neither a left nor a right tail, even allowing shifts and exchange.

| p | q |
|---|---|
| 1221 | *212 |
| 121* | 2112 |

**Additional conclusion under omission of a smooth word and
finitely many minimal subsystems of X_K.** Use length L from
[Finitely many subsystems (FM), §1.4](../finitely-many-subsystems/NOTE.md),
enlarged for the continuous selectors below. A marker is any
length-L word in a minimal subsystem, labelled by that member.
No marker in z meets sites 1 through 4. Every marker anywhere
in z,p,q has label the output of a free step of response one
as defined below.

Thus under the row bound, if Z has no such triple with the
indicated central words, **every sufficiently late site has
arbitrarily late marked copies in K at every finite precision**.
With the two additional hypotheses it suffices that there is
no triple satisfying also the marker conditions. In either
case all sufficiently late empty cuts have strong supply by
taking the next site. This includes P²(x) for all sufficiently
late x. Failure of the P² conclusion unboundedly far out would
itself give arbitrarily late failing sites. We make no claim
that a triple implies failure.

## Two real copies of a growing neighbourhood

Use the [gap table](../../returns/signed-gaps/NOTE.md#remaining-positive-gaps) and [paired itinerary](../../returns/even-double/NOTE.md#removing-gaps). Arbitrarily late failing
sites imply one persistent gap chain with left and right cuts
u_i,v_i=u_i+4, evolving by ρ and λ respectively. Both cuts
are strongly supplied. None of the four sites is. At even i
the word is D=1221. From there the next word is 2211 for
even u_i and 1122 for odd u_i. Write b_i=u_i mod 2. Then
b_{2j}=b_{2j+1}.

The ρ itinerary of a cut determines its column, and conversely,
at each precision. Indeed a step drops the initial column bit
then crosses one known letter to the right, the first colour
after P(u_i). A λ step uses the last colour before that change
and crosses left. Both are invertible given the initial bit
by the [crossing rule](../../returns/signed-gaps/NOTE.md#transport).
In particular two identical parity tails starting at even
indices would supply a D endpoint with its next 1 arbitrarily
late by periodic repetition. This is impossible.

For each n choose two distinct even indices ≥n agreeing in
their first n itinerary bits, by pigeonhole. Let t≥n be their
first difference, numbering from zero. Then t is even and
they also differ at t+1. Order the two so at t the first
left cut is even. Both have D there. We now transport three
intervals in each of the two comparisons to age t+1.

A pad of (a,b] is (λ(a),ρ(b)]. It is the expansion, with a
single letter of the adjacent colour at each end. Given the
word and starting parity it is determined. It covers at
least two more letters than before. For a distinguished cut
c inside the closed interval use either ρ(c) or λ(c) inside
the pad. Offsets are determined by prefix sums. With equal
words and aligned distinguished cuts, equal distinguished
parities give equal pads. Opposite parities give exchanged
pads of the same length, with the same offsets.

1. **True gap.** Pad D itself t+1 times and carry both
   endpoints by their gap maps, hence track the true central
   four sites. Both exterior margins tend to infinity.
   Indeed the left margin becomes its sum plus two and the
   same holds on the right. Up to age t the two words agree.
   At t+1 they are exchanged, with central 2211 in the first.
2. **Change on the right of the left cut.** At each starting
   D choose a strong match of its left cut through at least
   t+2 bits, increasing precision if needed and taking the
   match arbitrarily far out. The next letter must be 2,
   since arbitrarily late 1s matching at every precision
   would supply the first bad site. Pad that singleton t+1
   times, carrying its starting cut by ρ. The compared words
   again agree to age t and are exchanged at t+1. In each
   comparison the carried cut has the true itinerary through
   t+1. To its left the pad agrees with the true pad all the
   way to the left edge, by the common initial cut parity
   history and the identical pad rule on that side. The
   very next letter still differs. Under ρ this letter
   evolves to the first run colour if the old letter was 2,
   and the other colour if 1. This is a permutation at
   matched parity. The width to the right becomes its
   letter sum at every step, starting at one with letter 2.
3. **Change on the left of the right cut.** Choose strong
   matches of v with the same precision convention, now
   crossing back over a forced preceding 2. A preceding 1
   would supply the bad last site if available arbitrarily
   late at every precision, by inverse crossing. Pad this
   singleton and carry its end by λ. The suffix to the
   right agrees with the true pad. The preceding letter
   differs by the reflected permutation using the last
   run colour. The width on the left again becomes its
   letter sum starting at one with letter 2. The compared
   singletons have equal starting parity until the final
   expansion because their end parities agree and their
   lengths agree. Thus these pads too are exchanged at t+1.

In 2 and 3 the growing width starts by reaching two. At
two, a failure to grow requires 11, whose expansion contains
both colours, so the next step grows. From three on, absence
of 111 gives growth at every step. Here the portion of width
two in the ρ case drops the first emitted site and appends
the next run colour, so still contains both colours when
expanding 11. The λ case is reflected.

Align all six words at age t+1 in the stated coordinates by
the relevant carried cut, 0 or 4. All margins tend to infinity.
Take **one joint subsequence**. The first members give z,p,q
in X_K, the three others give precisely Jz,Jp,Jq there.
The shared half-lines and the two disagreements survive.
No simultaneous actual placement of the three words in a
single window is assumed.

## The two alternatives are different

Track the first two letters on the changed side of cut 0
and the last two on the changed side of cut 4 in the first
comparison. From D at age t−2 both changed letters are 2.
Expand in alternating colours beginning in 1 for even left
cut and 2 for odd, dropping the first emitted site on the
left path and the last emitted site on the right path.
The last run colour on the right is opposite the first
on the left. The same colour choice is repeated at t−1.

| b at t−2 | left prefix, right suffix at t−1 | at t |
|---|---|---|
| 0 | 12, 12 | 22, 12 |
| 1 | 21, 21 | 21, 22 |

At t the first run colour is 1. Thus 22 on the left gives
1221 and 21 gives 121 as initial letters after dropping one.
On the right 12 gives final 212 and 22 gives 2112 after
dropping one. This proves the displayed alternatives, which
differ at site 3 in the first row and site 2 in the second.

## Minimal labels

Use FM Lemmas 1.1 and 2.2
and the [response argument](../../returns/even-double/NOTE.md#when-equal-parity-pairs-force-exact-returns). A free step has exchange-invariant output. At a locked step the input determines the initial colour of the legal expansion. A smooth word admits repeated run-length reading over 1 and 2 after trimming partial end runs.
A sufficiently late marker has strong supply. Its actual lift
lies in its successor minimal subsystem by stays. For padding,
extend the marker on both sides in its minimal subsystem.
Of the two colours for lifting the extension, the actual
one at the marker is admissible. At a free step both are
allowed. At a locked one the marker already determines the
colour. The adjacent single sites are therefore included
in the successor language. Iterate. Every padded word so
obtained occurs arbitrarily late in K, and decoding its
framed runs gives the requested marked copies. Hence a
marker meeting any central site of z would cover an actual
bad site at arbitrarily late indices, impossible.

For any marker in any of the three limits, late compared
windows show the marker and its exchange, at opposite cut
parities since the carried parities differ at t+1 and the
offsets are equal. If the marker belongs to Y, then JY
is also in the hull by FM's choice excluding long words of
JY otherwise. Thus Y is a free output (JY=Y by uniqueness
of the predecessor's successor). Its outgoing step is
locked by no consecutive free steps. Let β be the continuous
starting colour bit of that lift, determined on these long
markers. The response is β(Jy)+β(y) mod 2, constant on Y
by shift invariance and minimality. The opposite actual
parities give response one. □

## Three different orbits

Suppose there are arbitrarily late failing sites.
Use the simultaneous limits above. Hull rows are smooth since each list of complete runs with framing neighbours can be copied late in K and decoded into another word of K. This iterates. Neither half of a two-sided smooth row can be
eventually periodic. Otherwise along the periodic tail take
run lengths. With both letters present the cyclic run count
is an even period of the derivative, strictly smaller than
the original period unless all runs have length one. The
exception gives a constant derivative tail. Repeating is
impossible since every derivative has runs of length at most
two. Thus z cannot be a translate of p or q, even exchanged,
by the common half-lines (iterate twice for exchange).

For p and q pass to a further diagonal subsequence in the
construction above, retaining both rows at all preceding
ages j<0, where 0 is the limit already taken. Keep the true
gaps and their colour bits too. This works because for each
fixed j the two margins still diverge, and local expansion
at the carried cuts is continuous with the colour specified.
The preceding rows need only belong to X_K.

Write a_j for the carried left cut on p and d_j for the
carried right cut on q. The start of the run just after a_j
is immediately after cut a_{j+1}−1. The end of the run at
d_j is cut d_{j+1}+1. These are genuine run boundaries.
The colours of the two specified runs are opposite by the
even width of the true gap, even though the rows differ.

Suppose p and q coincide after some shift and possibly
exchange. Align the two rows at age zero. Reading the lengths
of the common runs pulls this alignment back to an ordinary
alignment of the preceding rows without exchange. Continue
backwards. Write w_j=d_j−a_j in the common coordinates,
allowing negative values.

For j≤−2 the two specified runs in the common row at age j+1
have opposite colours. Their indices a_j+1 and d_j therefore
differ by an odd integer, so w_j is even. At every such step

    w_{j+1} = signed sum from cut a_j to cut d_j − 2,

by the two boundary formulas. A sum to the left is negative.

Going backwards, while w is nonpositive it rises by at least
two if its predecessor is still nonpositive. Once positive
it stays positive backwards. A positive even current value w
has predecessor of width at most w, since width ≥w+2 would
need all ones to have sum w+2. Hence far enough back the
width is constant and its interval has precisely two twos.
No 111 gives width at most eight.

* At two the word 22 emits 12 or 21 after the outside sites
  are removed.
* At four the two carried cuts are aligned exactly as in
  the central-word calculation above. At each earlier 2211 phase the two alternative
  central words disagree. At a 1122 phase exchange the last
  expansion colours in the same table, preserving disagreement.
* At six or eight, expansion and removal of the outside sites
  gives at least half the width minus one twos. Equality at
  six would require both input twos to emit ones, at indices
  of the same parity. Distance four leaves 111 between them.
  Distance two leaves 111 at one end or gives a factor 12121,
  impossible by three consecutive singleton runs.

Thus no constant width persists. The assumed alignment fails,
giving the claimed copy test.

## Separation even on half-lines

The following argument concerns the triple just constructed, including its entire sequence of preceding gaps. We show that z and p cannot share a right tail, that z and q cannot share a left tail, and that p and q have no common tail on either side. The comparisons allow translations and exchange.

Write H = K₃K₄…, J for exchange, and bᵢ for the common parity of the actual left and right cuts uᵢ,vᵢ of the gap. Retain the common backward history by diagonal extraction as above. At every fixed earlier age the margins still tend to infinity. The first mismatch of z,p is carried by ρ from the left endpoint, the last mismatch of z,q by λ from the right. True bits occur in equal pairs, indexed with a fixed phase. Every finite block of the true gap history and its bits occurs along actual late gaps. The other rows come from late matches of the endpoints.

**The bits cannot have arbitrarily long constant stretches.** Put Hₙ for the first n letters of H. Then H = 2 E₁(H), where E₁ expands starting with colour 1. If an even cut v is followed by Hₙ, the cut λ(v) is followed by H of length 1 plus the sum of Hₙ. If an odd cut u ends in the reverse of Hₙ, then ρ(u) ends in the reverse of the same longer prefix. Indeed its last letter is the first 2 of run u+1, then reading backwards one sees runs u,u−1,… beginning in colour 1. Start with n=0. A long zero block therefore makes a long H prefix at the right endpoint and a long one block makes a reversed prefix at the left endpoint. The occurrences in question are arbitrarily late. In the reversed case enclose a late occurrence of any reversed prefix in a longer prefix of H and reverse that longer prefix at late sites. This gives recurrence of H in either case. Recurrence supplies every interval starting at a cut ≥2 by copying arbitrary fixed iterated pads and decoding the complete runs, since λ(2)=2. This contradicts late failures.

**The two-tail calculation.** Suppose one of z,p or z,q also agrees on the other tail after a shift and possibly exchange. Differentiating once removes any exchange on that tail. The original agreement and mismatch persist in the derivatives, since the runs meeting the disagreement start together on the common past side, or end together on the common future side, and have lengths one and two. Work backwards with these distinct pairs. Tail alignments are unique by the absence of eventually periodic smooth tails. That absence follows by counting runs in a cyclic period, which shortens the period unless all runs are singletons, giving a constant derivative tail.

Use only steps from age j to j+1 with j≤−2 so both tail alignments are ordinary. Align the left tails. In each row measure the signed distance from just before its first mismatch to just after its last mismatch in the independent right alignment. In passing forward one expansion, each width w becomes the signed letter sum across it minus two. One equal letter is gained at either end. The two widths have equal parity since the runs at each end have matching colours in both rows. This is the update of [Finite changes, §2](../finite-changes/NOTE.md). When positive the two intervening words differ at both ends, and the update on words expands them with a common first colour and removes the two outer sites.

For clarity, here is a hand derivation of the part of the old core needed here.

* A nonpositive width falls by at least two going forward while nonpositive, so deep widths are positive. Width one falls to zero or below. Width two can persist one step only on 22, which becomes 12 or 21. Neither width can occur arbitrarily far back.
* Width at least six cannot shrink, by absence of 111, and width at least nine grows strictly. A constant width six through eight needs two twos. Their positions have opposite parities since distance at least four leaves 111 between them and distance two forces 111 at an end or 12121. The latter would give three singleton runs. Thus one double emits 2s, leaving at least three twos after trimming. So this range cannot persist arbitrarily far back.
* In widths three through five, three cannot grow by absence of 222. A step from five down to four needs 11211, impossible as a trimmed output. It would need outer singleton 2s flanking the emitted 11211, hence run lengths 12121. Consequently each width stabilizes far back.
* If one is four, both are four by parity. For constant width four only 1221, 2211, 1122 can persist. Alternating words lose the required count and 2112 becomes alternating. Of the surviving words only 2211 and 1122 differ at both ends, and they require opposite first colours. This excludes four.
* For constant width three or five the input must have exactly two twos. Expanding those words and retaining that count gives the cycles below. Colour bits start at the first word shown, with 0 for colour 1. At width five the other placements contain 111 or 12121.

| Words in cyclic order | First colour bits |
|---|---|
| 122, 221 | 00 |
| 212 | 1 |
| 11221, 12211 | 11 |
| 21211, 12112, 11212, 21121 | 0101 |

The first and last emitted run colours in every such word coincide by odd width. For z,p the first colour bit is bᵢ. For z,q the last colour bit is 1−bᵢ, because the true gap has even width. The table forces the remote bᵢ to be constant or strictly alternating. Constant has just been excluded, and alternating contradicts the paired bits. This proves the one-direction assertion. If p and q shared a left tail, z and q would share one by the agreement of z,p. A shared right tail would likewise give one for z,p. These implications allow shifts and exchange. This proves the stronger claim.
