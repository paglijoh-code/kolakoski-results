# Following the odd neighbour of a double 11

**Author:** Johnny Paglino

*Version 2.*

**Abstract.** Follow the odd site beside the 11 emitted by each 2 at an odd site. The limiting set is the full binary shift exactly when K contains every finite smooth word. It contains the all-left sequence exactly when the tail from site 3 is recurrent. If a finite forbidden list describes the limiting choices, every sufficiently late site has arbitrarily late marked copies at every precision. A separate test along the orbit of site 9 is equivalent to that return property at site 9.

**Status.** The equivalences are unconditional. The return questions and Dekking’s conjecture remain open. Independent readers checked the four comparisons in version 2. An independent blind AI reader checked the arguments by hand.

**Disclosure.** Developed with AI research tools directed by the author. The component proofs received independent hand review.

We need no uniform bound on failures per row. K = 122112… lists its own run lengths. Cut x
follows x letters. P sums through x and C(x) records the parities
of x,P(x),P²(x),… . Write [x,y] for sites x+1 through y.
A q-copy has the same letters and first q bits at the starting
cut. Strong supply means arbitrarily late q-copies at every q,
possibly different copies. A site e uses [e−1,e].

Call site e an *odd 2* when e is odd and K_e=2. At each odd e with K_e=2 the emitted double 11 has two flanking
2s, at P(e−1) and P(e)+1. Follow the unique **odd** one g(e).
Record L or R respectively and repeat indefinitely.

## Claims

1. If the limiting choice sequences as e tends to infinity are
   described by avoiding a finite list of binary words, every
   sufficiently late site has strong supply. Equivalently for
   the premise, in the set of limiting C(e−1) at odd 2s,
   the subset admitting 11 immediately on the left and the
   subset admitting 11 immediately on the right are both
   relatively open. Admission requires a sequence of actual
   occurrences at sites tending to infinity with that context and converging marks.
2. Here is a different test with an explicit source. For some
   q₀ and all q≥q₀, consider each odd 2 at e≥9 other than site 11.
   If g(e) has arbitrarily late q-copies, require arbitrarily
   late q-copies with the indicated adjacent 11 in place, on the right of the copied site for L and on its left for R.
   This is equivalent to strong supply of **site 9**.
   Just testing the forward orbit of 9 also suffices.

Neither test has been proved for K.

## One bit per choice

Crossing a letter a acts on a mark ds by flipping the first
bit d and crossing 1+d on s a times. Indeed these are the
emitted letters. Induction gives a permutation on every finite
precision, so marks transport both ways over matching words.
The first bit of C(e−1) is 0. Delete it to get C(P(e−1)).
Its first bit selects L if odd and R if even. From P(e−1)
cross one 2 backwards for L or two 1s forwards for R to reach
the cut before g(e). The first bit there is again 0.
Therefore n common choices are equivalent to agreement
through n+1 bits at the starting cuts, by induction starting
with the even bit at n=0.

A q-copy of g(e) with the indicated 11, for q≥1, necessarily
comes from an odd 2 with the same choice. Indeed the 11 is a
whole odd run and the flanking site is odd by its first mark
bit. Transport and prepend 0 to recover q+1 bits at the
parent. The sources escape as the copies do.

## Finite type and the two tests

Write S for the limiting sequences, closed and stable under
dropping the first choice. Every word seen as a prefix for
arbitrarily large e begins a member of S by diagonal selection.
Via the bit calculation S is homeomorphic to the limiting
mark set. The sets of tails z with Lz in S or Rz in S
correspond exactly to the two indicated 11 contexts. Use
the preceding inverse construction on actual approximants
for the reverse inclusion.

With a finite list of forbidden words, membership of bz in S
for z in S and b a single choice depends on a bounded prefix
of z, hence these sets are open. Conversely the two sets are
always closed, so openness gives one common finite prefix
length m determining membership in each by compactness.
Then the words of length m+1 absent from S suffice as a list.
If a sequence avoids them, every finite initial word of length
at least m+1 begins a member of S. Start with its last m+1
symbols, and prepend earlier symbols one at a time, using the
length m+1 windows and the common prefix test. Now use closure.

Every forbidden word has only finitely many actual starts,
and g(e)>e for e≥9. From every sufficiently late odd 2
the entire choice sequence therefore lies in S. Taking
arbitrarily long prefixes proves strong supply at that
very site. The coverage argument below finishes claim 1.

For claim 2 use the propagation idea of
[the double endpoint test](../double-endpoints/NOTE.md).
A failure at 9 at some precision persists at arbitrarily large
precisions n. By the test and the one-bit inverse, failure
moves to g(9)=15 at n−1 and so on until precision max(1,q₀).
At that fixed precision only finitely many sites fail, yet
the final site tends to infinity. This proves sufficiency even
on the orbit.

Conversely put λ=P−1 and ρ=P+1. Padding [a,b] to [λ(a),ρ(b)]
preserves strong supply. Use one extra bit for the initial run
colour and transport over the outer letter on each side.
The first two pads of [8,9] have cuts [11,15] and [16,24].
The third begins at 23, and overlap persists under padding.
Hence strong supply of site 9 gives it for 15 and all sites
from 17 on, covering all the indicated sources since site 13 carries 1. Their pads
supply the required triples jointly. Site 11 also points
to 15 but on the other side. It is excluded from this test.

## Why odd 2s cover the late tail after padding

Suppose all sufficiently late odd 2s have strong supply.
At round zero select these singleton intervals. At each
step pad all selected intervals and add all sufficiently
late odd 2s again. All selected intervals are strong.
Consider the uncovered nonempty gaps sufficiently far out
at each fixed round, allowing the initial cutoff to grow.
Every such gap has length at most five. Six successive
positions avoiding odd 2s would have three odd 1s, forcing
12121 by no 111, impossible since the middle three singleton
runs would give 111.

A gap [u,v] between covered sites, with word w, leaves at
most [ρ(u),λ(v)] before adding fresh sites. Here the last
site on the left is u and the first on the right is v+1.
The residual word is the expansion of w, stripped of its
two outside letters. Its length is the sum of w minus two
if positive. New gaps are pieces after cutting at odd 2s.
This traces all sufficiently late gaps back one step:
order and contact of covered intervals are preserved, and
cuts tending to infinity pull back to infinity.

Here is the entire table for lengths three to five. The
parity is that of u. The words avoid odd 2s, triples of
equal letters and alternating factors of length five.

| parity | w | stripped |
|---|---|---|
| odd | 112, 211, 212 | 12, 21, 212 |
| even | 121 | 22 |
| odd | 1121, 2121 | 122, 2122 |
| even | 1211, 1212 | 221, 2212 |
| odd | 11211, 11212, 21211 | 1221, 12212, 21221 |

Every gap of length four or five strictly shortens since a
surviving double 22 contains an odd 2. At length two only
22 could keep its length, leaving a change that shortens next.
Length one disappears. If no fixed round covers the late tail, fix any n and choose a gap at round n far enough out that its ancestors pass all the finitely many earlier cutoffs. Thus unbounded survival requires
arbitrarily long stretches of 212 with odd left cuts moving
by ρ. There is no splitting along such a stretch.

This forces recurrence of H=K₃K₄… by the
[constant-run argument](../../structure/gap-orbits/NOTE.md#separation-even-on-half-lines).
Indeed read left from the odd cut, including its last letter.
Each step prepends 2 to the expansion starting in colour 1,
the rule fixing H. Starting empty gives reversed H prefixes
of unbounded length in K. They recur arbitrarily late by
using the ends of long stretches. Enclose one reversed copy
in a longer H prefix and reverse again to get arbitrarily
late forward copies. Every pad of a site from 3 onwards stays
in H since λ(2)=2. Late copies decode by the first and last
changes of each pad, recovering a bit per step, hence all
these sites are strong. Otherwise survival is bounded and a
fixed round already covers the late tail.

## Comparison

[Paired parity steps](../paired-signs/NOTE.md)
uses a partial sign rule on arbitrary cuts and assumes the row
bound for its gap input. The rule here is total on odd 2s
and uses no such gap input. No implication between the two
finite-type hypotheses is claimed. The separate fixed-source
test asks for a particular adjacent double at a hit of **one
exterior site**. It does not use the two independent endpoints
in [the double endpoint test](../double-endpoints/NOTE.md). Strong supply of site 6 there implies strong
supply of site 9. No converse or strict separation is claimed.

Under either test, all sufficiently late sites therefore have strong supply. By [the upper bound for minimal losses](../minimal-losses/NOTE.md), the number of minimal loss placements through length n is then O(log n). This leaves recurrence from site 3 open.

## Four characterizations and consequences

Write S for the limit set of the L and R sequences above, always taking starting sites tending to infinity. Dekking’s conjecture says that K contains every finite smooth word. Repeated run-length differentiation of a smooth word, deleting singleton end runs, stays over 1 and 2 until the word is empty. A tile W_h(c; b) is the result of expanding c through h levels with successive starting colours one plus the bits of b.

### 1. S is the full one-sided shift iff Dekking holds.

At an odd 2 the cut has first bit 0. The next bit selects L or R.
For fixed choice the remaining computation to the next starting
cut is a permutation at every precision, crossing one 2 backwards
or two 1s forwards. Thus equality of n choices is equivalent to
equality of n+1 starting bits, by induction. In particular distinct
realized n-choice strings correspond one-to-one to distinct realized
(n+1)-bit strings beginning with 0. This works also when restricting
to starts beyond any specified bound.

Fullness therefore realizes all such bit strings, since there are
2^n of each. By [Omission markers](../../structure/omission-markers/NOTE.md) §0, Lemmas 0.2 and
0.1 in that order, each smooth word lies in some W_{h+4}(2;0000a).
The mark begins with 0, so an actual odd 2 realizes this key.
Expanding its letter h+4 times realizes the word in K.

Conversely choose any padding phases b₁…b_{n+1} with b₁=0. Begin with
V₀=2. At step j expand V_{j−1} starting in colour 1+b_j and append
and prepend one letter each, opposite to the adjacent expanded
letter at its respective end, to form V_j. Then D(V_j)=V_{j−1},
so V_j is smooth. Under Dekking it occurs arbitrarily late. Indeed
Lemma 0.2 embeds it in a tile, then iterating Lemma 0.1 gives
arbitrarily long left contexts in tiles. These tiles are smooth
since D of an expansion is a factor of its input and D of a
factor is a factor of the derivative.

In any late copy of V_{n+1} decode successively to V₀. If V_j
starts after cut x_j, the outside changes delimit whole runs
with length list V_{j−1} starting after cut x_{j−1} of the
run indices. Thus x_{j−1} has parity b_j and
P(x_{j−1})=x_j+1. At fixed depth all cuts escape to infinity
with x_{n+1}, and x₀ is even and followed by 2.

The first n+1 bits at x₀ recover all phases. Read b₁, delete it,
then cross the left pad letter 2−b₁ backwards to obtain n bits
at x₁. Repeat. Thus distinct phase choices yield distinct mark
prefixes, even though the phase list need not equal the mark.
The 2^n choices exhaust the prefixes beginning with 0.
All 2^n choice prefixes therefore occur arbitrarily late. Taking
increasing prefix lengths gives every infinite choice sequence in S.

### 2. L^∞ belongs to S iff H=K₃K₄… is recurrent.

P(2)=3 gives g(3)=3 and the choice L forever. For an actual odd
2 at e put s=e−1. In the notation of
[Three predecessors](../../structure/three-predecessors/NOTE.md) §6.3, ℓ(s) counts initial even
terms of s, λ(s), …, including s itself. L means precisely that
λ(s) is even, in which case it is the next cut. Consequently
L^n means ℓ(s)≥n+1. Membership of L^∞ in S yields arbitrarily
long such chains with s≥3, so Step 1 gives recurrence of H.

Conversely Step 1 gives s≥3 with ℓ(s)≥j+n+1 for any j≥1 and n.
Then t=λ^j(s)≥s+j is even and followed by 2, the last letter of
the run indexed by the even cut λ^{j−1}(s). Since ℓ(t)≥n+1 this
gives L^n arbitrarily late. This step ensures the start is an
actual odd 2 even if the original cut s lacked that next letter.

### 3. Unbounded L^nR implies Dekking. In proper S, L^∞ is absent or isolated.

At an actual odd 2, L^nR means ℓ(s)=n+1 exactly. The fixed site 3
cannot give this, so s≥3. Unbounded n therefore meets the exact
finite-length hypothesis of §6.3 Step 2, which gives Dekking.
This applies to blocks of S by shifting to prefixes and taking
actual approximants. By part 1, for proper S there is a bound N
such that no L^nR occurs for n≥N. The cylinder beginning L^N
then contains at most L^∞ in S.

### 4. S is finite iff K has finitely many histories.

Take a history to mean the whole parity column of a cut. Including
the next letter makes no difference to finiteness. Finitely many
histories give finitely many actual choice sequences by the bit
calculation, hence finitely many limits.

Conversely take m≥1 distinguishing all members of finite S by
their m-letter prefixes. Each (m+1)-word absent as a prefix of S
starts at only finitely many actual odd 2s by compactness. Beyond
one cutoff all actual starts therefore have allowed (m+1)-prefixes.
The entire forward orbit stays beyond the cutoff since g(e)>e
there. Each allowed window identifies a unique member of S, and
the next window identifies its shift by the m-letter overlap and
forward invariance. Thus every sufficiently late actual sequence
lies in S. Including finitely many earlier starts gives only
finitely many whole columns at odd 2s.

Every six consecutive sites contain an odd 2. Otherwise three
successive odd sites are 1s, forcing 12121 by absence of 111,
and the middle three singleton runs would give 111 in K. Thus
from any cut one reaches a cut before an odd 2 by crossing at
most five letters. Transport backwards over these finitely many
possible words recovers all columns from a finite set.

By [Parity lock, §3](../../structure/parity-lock-morphicity/NOTE.md), the last characterization also says that S is finite exactly when K is morphic. The equivalence in part 1 does not determine whether S is full.
