# A test for marked returns in a cycle of five minimal systems

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** Suppose the five minimal systems form a single cycle with free steps at positions one and three. Under omission and a uniform row bound, a persistent gap forces infinitely many distinct orbits for each of the five marker labels. A finite graph gives a second test if a suitable list of marker words is known. The final section locates one returning site under the row bound alone.

**Status.** Conditional results. Neither the row bound nor the existence of arbitrarily late failures is established. The tests do not settle recurrence of the Kolakoski sequence.

**Disclosure.** Developed with AI research tools directed by the author. The arguments received independent blind review. The last section uses the published computer-assisted common prefix theorem.

## The five-member hypothesis

K starts 122112 and lists its run lengths. P sums through a cut, λ=P−1 and ρ=P+1. Strong supply of an interval means that at each precision its word occurs arbitrarily late with the same initial bits of the parities of x,P(x),… at its starting cut x. Suppose there is a uniform bound on pairwise site-disjoint nonempty failures in each row (Pⁱ(2),Pⁱ⁺¹(2)]. See [the gap classification](../../returns/signed-gaps/NOTE.md).

Use [Three distinct orbits](../gap-orbits/NOTE.md) for the simultaneous limits and [Finitely many subsystems (FM)](../finitely-many-subsystems/NOTE.md) for the minimal systems. Assume K omits a smooth word and the entire family of minimal subsystems consists of exactly five members in one cycle FLFLL in the expansion direction. F means the output is invariant under exchange J and L in this pattern means it is not. Outside the pattern L denotes a marker length.
Choose L as in the orbit argument, large enough for distinguishing minimal vocabularies,
stays and the selectors. A marker means a length-L word of a minimal
member. Call a site uncovered if no marker meets it. Say a row
has label Y throughout if **all** its markers have label Y.
Markers occur with bounded gaps by FM Remark 1.2. The row need
not belong to Y. D means 1221.

**Copy criterion.** Suppose for some one of the five members Y
there are only finitely many shift orbits in X_K with label Y
throughout and a D whose four sites are uncovered. Then every
sufficiently late site of K has arbitrarily late marked copies
at every finite precision. In fact it suffices that no such D
at a fixed position be a limit of such D's on different orbits.

Here X_K is the full two-sided hull of K, consisting of rows whose finite words occur arbitrarily late. The extra hypothesis is open. Recurrence of
the tail from site 3 implies these copies. Strict separation
has not been proved.

## One label from the actual chain

Argue from arbitrarily late sites lacking strong supply.
Take the persistent chain in the orbit argument. At D age i (count only
every second gap) the next two left cut parities are a_i,a_i.
The sequence a is not eventually periodic. We record a window
centred at D with cuts 0 and 4 at the two ends.

For any fixed radius, each sufficiently late such window recurs
at a different D age on the same chain. This is just a finite
alphabet argument, with the threshold depending on the radius.
The two parity futures must diverge. As in [the paired response argument](../../returns/even-double/NOTE.md#when-equal-parity-pairs-force-exact-returns),
at the first differing step, say t in single expansions, all
markers in this window must have reached a free step. At the
very next step the exchanges have opposite starting parities
since t is even and the bits are paired. Thus all reached
free steps have response one. The F followed by LL has
response zero by the two-selector calculation in that argument.
Hence only the first F is possible. The successor permutation
is injective, so **all the original markers have the same label**.

Fix a radius large enough to find a marker and read this label.
At the next D age it advances by two around the cycle. Indeed
the chosen marker expands by stays into that member and its
new position remains within a fixed larger radius. Apply the
same one-label result there. Thus all five labels occur in a
fixed order on the late chain. In any centred limit along one
residue class modulo five, every marker has that label, and all
four central sites are uncovered by padded stays as in the orbit argument.

## Why there are infinitely many orbits for each label

Pass to limits retaining all earlier ages by a diagonal
subsequence. The preceding row is determined up to indexing
by reading runs. At the carried left cut c, the preceding
cut is recovered by reading from the change at c−1. It was
the cut just before the run beginning after c−1. This also
recovers its parity from the run colour. Thus the pointed
limit determines its entire past a. Conversely each finite
window is determined by a sufficiently long suffix of that
past, by padding D and tracking both ends. The outer margins
grow by at least two each step.

If two such pointed D limits were the same row translated,
align them and pull their cuts back simultaneously through
these changes. The positive distance between distinct cuts
updates forwards to the sum of the intervening letters,
since both use ρ. Backwards it must eventually be constant.
At width ≥3 this contradicts absence of 111. Width two would
require consecutive stages with intervening word 11, whereas
expanding 11 and shifting both ends one place right leaves
opposite colours. Width one would require adjacent D starts
at earlier D ages. That is impossible as well. Consequently
each orbit supplies at most one centred limit.

If one label gave only finitely many orbits then along its
residue modulo five the set of limit pasts would be finite.
It is mapped onto itself by deleting the final five digits,
by taking limits also five D ages later. Deletion is therefore
a permutation. Group digits into blocks of five ending at those
ages. Some fixed number m of last blocks distinguishes all
these pasts, and each has just one next block. Every sufficiently
late actual segment of m+1 blocks occurs in one of the limit
pasts by finiteness of this vocabulary. Thus the actual blocks
eventually obey a deterministic finite rule and are eventually
periodic, a contradiction. Compactness of the centred limit
set gives the assertion about convergence on distinct orbits. □

## Additional test on the alternatives

Use a minimal two-sided subsystem V of the shift limits of a,
that is, a minimal closed shift-invariant set of two-sided
strings obtained arbitrarily late. It exists by compactness.
For any string in V carry the true z and both alternatives p,q
at a D age, at the same time.
In detail, take earlier D ages, pad D and separately the
alternative 2 on the right of cut 0 and on the left of cut 4.
The alternative is preserved under the corresponding cut map,
by the letter permutations in the orbit argument. All margins grow.
Any fixed window therefore stabilizes as the past length
increases and is realized in K by the endpoint matches of
the orbit argument. The resulting three rows are continuous functions
of the past. Applying the next paired expansion gives the
next triple, so every fixed neighbourhood returns with
bounded gaps by minimality of V. No exchange is required here.

All three rows have the same label throughout. To see this
for any fixed window, use a past suffix long enough to produce
it in each row. Take two actual occurrences of this suffix
along the chain with the same central z window at its end,
arbitrarily late. Such a repeated window exists by finiteness.
Choose the endpoint matches at the start of the suffix with
sufficient precision to carry the alternative pads up to
and one step beyond the first future difference of the two
occurrences. These give equal p windows and equal q windows
at the end of the suffix and their carried parities through
the split are the same as for z within each occurrence.
Hence all three sets of markers have the common response-one
date. This proves the assertion at D, and the same proof one
step later uses two occurrences additionally agreeing in
their next digit before splitting. Constant strings do not
occur in V: their pointed D row would be fixed after one
paired expansion, but its label advances by two.

At any such D age either **p is in the common minimal member**
or **all four central sites of p are uncovered**. The same
conclusion holds for q. Indeed a marker reaching the first
site after cut 0 in p can be padded in the successive minimal
members. Its right margin grows since that site is 2 at D
and the left margin grows by at least two per step. If first
reached at an intermediate age retain it until D. Vertical
recurrence brings back the entire p inside the minimal member,
using closedness and the marker to identify the returning
member.

For a marker meeting any of sites 2,3,4 but missing site 1,
its left cut has distance d≤3 to the right of cut 0. Under
padding this becomes S(d)−2, S the sum of the first d letters.
If this is nonpositive the marker reaches site 1. At one
this is immediate. At two the only delay is 22 and the next
prefix of length two then has both colours. At three the
distance never rises. At the intermediate age just after
a switch of pair digits it falls: the prefix of p is 121
for 1→0, or 211 for 0→1 by the central-word table of the orbit argument and
exchange of the output colours. A switch occurs since every
string of V is recurrent and nonconstant. Reverse the argument
for q using the suffix, which in these two cases is 112 or
121 respectively. This proves the dichotomy.

If p is outside the minimal member, site 0 of z must be
uncovered too. A marker reaching it has to end there since
site 1 is uncovered. It extends in the minimal member by
one letter, necessarily the letter in p since z has no
marker at site 1. This would give p a marker at site 1.
The analogous extra uncovered site is 5 if q is outside.
If both are in the minimal member the common half-lines
show that the four indicated sites are the only uncovered
ones in z. This leaves open the coexistence of two minimal
alternative rows with one nonminimal centre.

## A finite exclusion using just minimal words

The following independent sufficient test avoids counting
orbits of X_K. Use the same L. Padding expands letters to alternating runs of those lengths, including one opposite neighbour at each end. In fact any certified list
of length-L markers will do here. Start D and for each of m
binary digits pad twice. At a digit a use a for the parity
of the carried left cut in **both** pads. The left edge of
the whole word has parity a minus its distance to this cut,
modulo two. Track the central gap by ρ,λ as in the orbit argument.
Remove an m-word if in any of these finite bands a listed
marker meets one of the four carried sites.

Make the overlap graph with the remaining m-words as edges
from prefix to suffix of length m−1. If no strongly connected
component has a vertex with two internal outgoing edges,
every sufficiently late site has strong supply. In particular
this follows if at most m edges remain.

Indeed every m-block of a sufficiently late surviving chain
would be an edge: the pads are actual factors and the marker
would supply a bad site. An infinite walk in this finite graph
eventually stays inside a single component, so would eventually
be periodic. For the edge count version an aperiodic tail
has two letters and the number of its distinct blocks increases
strictly at every length. Equality at successive lengths would
give a deterministic successor at the shorter length.

### Using shorter witnesses

Let B be the union of the minimal vocabularies. At a locked
output Y let h_Y be a length at which no word of JY occurs
arbitrarily late in K. FM §1.4 supplies such a length. Use
h=max h_Y. It need not also separate the minimal vocabularies.
At late cuts any word in B of length ≥h pads inside B and
therefore has strong supply: extend in a minimal member and
apply the actual expansion. Both colours are allowed at a
free step, and the wrong colour at a locked step would put
a length-h word of the exchanged successor arbitrarily late
if it occurred without a late threshold. Lengths increase,
so this repeats. This permits replacing the test list by
any certified length-h sublist of B.

There is a further early rejection. D belongs to B. A free output is
exchange invariant and has some double since an alternating
row is not smooth. Thus it has 22 flanked by ones. For U in B
let A(U) be the colours of its first run for which the pad
belongs to B. This set is nonempty by extending U in its
minimal member. Follow the whole padded D up to its first
length ≥h. On a surviving chain it must have left B strictly
before reaching h. Indeed even the first departure, if at
length ≥h, would be a long exchanged word of a locked
successor. Here one uses the whole pad, including the
adjacent single letters of the opposite colours.
At the first departure the preceding U therefore has
**just one allowed colour**, opposite the actual one, and
the produced word of length <h is in JB outside B.
In particular U cannot occur in *any* free input member.

Consequently one can reject any block with enough digits
to reach h which has no such early departure. This test
requires only vocabularies below h: before reaching h check
the actual pads there for membership, and stop successfully
on reaching h directly from a member. One may do this also
for each of the four singleton sites of the starting D, with
the actual cut parities obtained by offsets in the full band.
Just one surviving singleton inside B would supply a bad
site, so a chain requires a departure for every singleton.

These are exact finite jobs given the marker data. No claim
that the data or a successful exclusion are currently known.

## A designated 1 under the row bound alone

Drop the assumptions about omission and minimal systems. Cuts are after the
indicated number of letters, sites start at 1. A recurrent word
occurs arbitrarily late in K. Assume the **strong row bound**:
in each (Pⁱ(2),Pⁱ⁺¹(2)] the number of pairwise site-disjoint
nonempty intervals without strong supply is uniformly bounded.
Strong supply of a site means arbitrarily late copies of its
letter at every finite precision of the preceding cut's column.
No finite minimal family, vocabulary or cutoff h is assumed.

### Statement

Take W₀=11221 with all five sites distinguished. Build W_{i+1}
by padding W_i, choosing the parity **odd immediately before
the distinguished five sites**. Thus if there are l letters
to their left, the parity at the start of the whole word is
1−l modulo two. Emit alternating runs of the indicated lengths
starting in colour 1 for even starting cut and 2 for odd.
Pad by one letter of the opposite colour at each outer end.
Inside the expansion of the five sites discard its first and
last sites to mark the next five. This gives

    11221 → 2 [12211] 2
    12211 → 2 [11221] 2

before the outer pad. Each arrow describes just the central
expansion. The discarded sites stay in the whole word.

Let H=K₃K₄… . If H is not recurrent, there is a largest t
for which W_t is recurrent, and t≥1. At **every sufficiently
late occurrence of W_t** the following designated 1 has
strong supply.

| Distinguished five | Site within the five | If a gap covers any of the other four |
|---|---|---|
| 11221 | first | X → D → Y |
| 12211 | last | Y → D → X |

Here D=1221, X=2211 and Y=1122 are the four-site gaps from
[the gap table](../../returns/signed-gaps/NOTE.md#remaining-positive-gaps). The arrows refer to the predecessor, present gap and
successor of that very occurrence. The conditional last column
does not require the other four sites to fail.

If H is recurrent it already supplies every site from site 3
by copying the padded words and decoding. Thus with the row
bound there exists a recurrent word of this family with the
designated-site conclusion in either case. The index in the
nonrecurrent case is not computed.

### Proof

W₁=12[12211]21 occurs at sites 23 through 31 of K. Indeed
sites 16 through 20 are 11221 and P(15)=23, P(20)=30.
By [Parity columns, Theorem A(b)](../parity-columns/NOTE.md)
the first 340 letters of K occur in every sufficiently long
smooth word. In particular W₁ is recurrent. This uses only
the common prefix theorem, not a claim about the marks of
those copies.

At the right cut v of the five, the prescribed parity is
even. Its carried cut is λ(v) since the final emitted site
is removed from the distinguished block. At each age this
cut again has prescribed even parity. The segment to its right
in W_i is exactly the word (λⁱ(2),ρⁱ(2)] in K. It starts empty
and at each step is padded with starting parity even, because
λ(2)=2. That is, the left pad is the last emitted site of
the five and the right pad is the outer right pad. These are
prefixes of H growing to infinity. If unboundedly many W_i
are recurrent then every prefix of H occurs arbitrarily late.
This proves existence of t when H is not recurrent.

Write u for the actual cut before the five at an occurrence
of W_t. If arbitrarily late such u were odd, actual padding
would give W_{t+1} arbitrarily late. Hence all sufficiently
late occurrences have u **even**.

The gap classification says that every
sufficiently late site without strong supply is in D, X or Y.
X requires an even left cut and Y an odd one. Each late gap
has a predecessor along its chain. There are only finitely
many chains. The following checks use only the letters in
W_t, including the indicated flanks, present for t≥1 since
the outermost central runs both have length one.

* In 11221 the first site is the first bracketed letter in 12[1122]12.
  The four-letter windows covering this 1 are ?121, 1211,
  2112 and 1122. Only Y fits. Its left cut u is even, which
  excludes it.
* In 12211 the last site is the last bracketed letter in 21[2211]21.
  The windows are 2211, 2112, 1121 and 121?. Only X fits.
  Its left cut u+1 is odd, which excludes it.

This proves the designated site assertion. For the other
four sites we need also exclude a gap coming from farther
outside. The entire local nine-letter words are

    12 [11221] 21       and       12 [12211] 21.

In the first, a window touching the five may start one
site before the nine-letter word and may end one site after
it. In order the windows are

    ?121, 1211, 2112, 1122, 1221, 2212, 2121, 121?.

In the second they are

    ?121, 1212, 2122, 1221, 2211, 2112, 1121, 121?.

After the preceding exclusion only D remains. In the first
case D starts after u+1, odd, so goes to Y. The 1 just
before D is the first emitted letter of its predecessor gap.
Thus that predecessor was X. In the second case D starts
after u, even, and goes to X. The 1 just after D is the
last emitted letter of its predecessor gap, so the predecessor
was Y. This proves the last column. □

### Which edge is hit

In the finite pad test above, one can
reject on a designated strongly supplied site if that site
is carried inside the proposed gap. The word here has such
an alignment, independent of its recurrent placements in K.

For t odd start from D with all chosen bits zero. After two
single expansions one has D again with a 1 immediately on
its left from the first run in X. Include it to obtain W₀
with the right four sites the candidate gap. For t even
start from D with all chosen bits one. After one expansion
one has Y with a 1 immediately on its right from the last
run in D. Include it to obtain W₀ with the left four sites
the candidate. In both cases the cut before W₀ has odd
parity. For zero bits the five are alternately 1[D] and 1[X]. For one bits they are alternately [Y]1 and [D]1. In each step the extra 1 emits a single 2 removed from the marks. The stripped endpoint of the gap expansion on that side supplies a fresh 1. Thus the gap stays on its chosen side. Its prescribed left parity is zero one site into the five in the first case, and one at the start in the second. Both prescribe odd parity before the five. Padding the subword agrees with the corresponding part of the full pad because adjacent runs have opposite colours. After t further steps the last site of 1[X] lies in X for odd t, or the first site of [Y]1 lies in Y for even t. Completing the pair gives a candidate edge of (t+3)/2 zeros or (t+2)/2 ones respectively, to be rejected before forming the surviving graph.

The formal constant continuation and the opposite parity
at late real occurrences are different. The designated
word itself is recurrent. The edge hit is a long constant
run, already excluded eventually when H is transient.
No extra switch is ruled out here and no change back is
proved. H recurrence implies the marked conclusion. Strict
separation in K is unknown.
