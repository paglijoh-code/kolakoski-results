# Changed continuations at four-site gaps and uniqueness of the past

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** Under the strong row bound, changing the next letter after a sufficiently long left flank forces a whole neighbourhood to have marked returns at every late copy. A five-letter example shows why this need not recover the original marks. In the resulting two-sided limits every right ray on the changed side determines its entire past, with a reflected result for the other flank.

**Status.** Conditional results. Neither the row bound nor the existence of arbitrarily late failures is established. The tests do not settle recurrence of the Kolakoski sequence.

**Disclosure.** Developed with AI research tools directed by the author. The component arguments received independent review, including a blind check of the five-letter comparison. The returning arrows were also checked by enumeration.

K = 122112… lists its own run lengths. P sums through a cut, λ=P−1,
ρ=P+1. The mark C(x) lists the parities of x,P(x),… . Strong supply of
[a,b] means arbitrarily late copies of sites a+1 through b matching
any prescribed finite number of initial bits at a. Allow a=b. A site
is supplied if its one-letter interval is.

Assume a uniform bound on the number of pairwise site-disjoint nonempty
intervals without strong supply per row (P^i(2),P^(i+1)(2)]. This is open.
Use the late four-site gaps of [the gap classification](../signed-gaps/NOTE.md)
with [the paired itinerary](../even-double/NOTE.md).
If there are arbitrarily late failing sites, they lie in finitely
many persistent chains. A gap (u,v] of four such sites lies between
maximal strongly supplied intervals. Its successor has cuts ρ(u),λ(v).
At alternate stages the word is D=1221. The next stage is X=2211 with
even left cut if u is even, Y=1122 with odd left cut otherwise.
Thus left parities come in equal pairs starting at D. Right parities
are the same. Call a change between successive D parities a switch.

## Changed continuations at ordinary copies

Fix R≥1. There is an L such that at every sufficiently
late gap, take the L letters ending at u. They lie in the supplied
left interval. Every sufficiently late ordinary copy ending at y
with **next letter different** from the actual one after u satisfies

    [y−R,y+R] has strong supply, jointly.

For this fixed u there are arbitrarily late such copies matching
C(u) to any requested precision. All sufficiently accurate late marked
copies of those L letters have the different next letter, with the
precision threshold allowed to depend on u. The same holds for the
L letters starting just after v and the different preceding letter.
The two witnesses can be separate. In either test a single placement
carries both the match and the jointly supplied neighbourhood.

Without the different letter the ordinary word really does occur
at the gap itself. Since L is fixed, each word seen this way sufficiently
late occurs at arbitrarily late gaps, even with the same next letter
(or preceding letter on the right). Only finitely many word and letter
pairs can have a last occurrence. The conclusion on the neighbourhood
would fail at all those placements.

## One four-bit test

At a sufficiently late odd cut x with 21 ending there, next letter 2,
and ρ²(x), ρ³(x) of equal parity, site x+1 has strong supply.

Indeed if that 2 failed, it would belong to a gap. It cannot be the
first 2 of X since the left cut would be even, or its second since
the preceding site would be 2. The first 2 of Y follows 11 and the
second follows 2. In D it can only be the first 2, so x has offset
one from an even left cut. The offset at the next gap is the sum of
the letters up to the offset since both cuts advance by ρ. Thus
the offsets are 1 in D, 1 in X, 2 in D, then 3 in X or Y. The last
two left parities agree, giving opposite parities at the tracked cuts.
This is impossible.

## An ordinary word at one switch

Take a late 0 to 1 switch with D now at odd u. The incoming X emits
11 22 1 2, leaving D after removal of the outside sites. Hence 21 ends
at u, the 2 being the preceding run's last letter. These two sites
are jointly supplied by padding the previous left arm, even just its
endpoint. Write W_j for the j-fold pad of [u−2,u], ending at u_j=ρ^j(u).
Here a pad of [a,b] is [λ(a),ρ(b)]. Let c_j be the letter after u_j.

For every j≥4 the ordinary word W_j followed by 3−c_j forces joint
supply on [y−j,y+j] at every sufficiently late placement, with y
the end of W_j. In particular one can use just W_4 with its changed
letter for radius four.

To see this, decode that very placement of W_j. The first and last
changes just inside a pad locate the two run boundaries. The intervening
whole runs recover the parent and the first colour recovers its initial
parity. Iteration gives a copy of 21 ending at x with y=ρ^j(x) and
j matching bits at x. Indeed crossing a common letter e changes a
mark bs to (1−b) followed by e crossings of 1+b on s. This is invertible
at each precision by induction. Thus one may move the mark to either
end, and ρ drops the first bit and crosses 1+b. See [the transport rule](../signed-gaps/NOTE.md#transport).
In particular x is odd and its first four ρ parities agree with u's.
The decoded locations tend to infinity for fixed j.

Under ρ the next letter becomes the first emitted colour when it was
2, the opposite colour when it was 1. This is a permutation with the
colour fixed by the cut parity. Therefore the changed letter after y
decodes to 2 after x, since the true D starts with 1. The four-bit
test supplies that site.

Pad this **one** supplied site j times. The resulting single supplied
interval runs from λ^j(x) to ρ^j(x+1). Its left margin about y grows
by at least two per step. The right margin becomes the sum over the
old right margin and starts with one 2. It reaches two in one step.
At width two it can stall only on 11, which leaves two different
letters between the next ρ cuts, the second run and the start of the
following run. From width three it always grows since 111 is absent.
Thus the right margin is at least j. This proves joint supply without
joining individually supplied sites across a possible seam.

## Uniform length and existence

On a persistent chain the D digits have bounded constant runs by
[the constant-run argument](../../structure/gap-orbits/NOTE.md#separation-even-on-half-lines).
Long even stretches at the right λ edge give arbitrarily long prefixes
of H=K₃K₄… at late positions. Long odd stretches at the left ρ edge
give reversed prefixes, which can be enclosed and reversed again.
Either would make H recurrent, supplying every late site by pad decoding.

So for every sufficiently late gap choose a 0 to 1 switch j steps back,
with j≥max(4,R) and j bounded above uniformly over the finitely many
chains. The corresponding W_j lengths are bounded. Take L at least
their maximum. Each adjacent maximal interval grows without bound by
padding, so these L letters are available jointly. Their suffix W_j
proves the assertion at all late changed placements. Strong supply of
the L letters gives arbitrarily late marked placements. Sufficiently
accurate late ones have to change the next letter since otherwise the
first gap site itself would have strong supply.

For the right test read from right to left and use 1 to 0 switches.
Complement each cut parity when reading backwards, since the last
run colour on the left of P(x) is 2−(x mod 2). The forward ρ rule
in those coordinates is λ in the original ones. X and Y exchange,
D is unchanged, and all offset and margin calculations apply. This
uses only actual runs and copies in K, with no closure under reversal.

These occurrences supply the changed continuation, leaving the true
one open. No new sequence of switch digits is excluded. Recurrence
of H already supplies the desired neighbourhoods and precludes the
persistent gaps. No strict separation is asserted.

## A five-letter comparison at an opposite switch

Reset the cut names for this calculation. Count D ages every two
expansions. A switch 00→1 is three successive D ages with
left parities even, even, odd respectively.

**Outcome.** At any sufficiently late 00→1 in a chain of
failing sites, the last D lies on the right in 12|11221|21.
Write u for the cut before A=11221. There are arbitrarily
late 12|12211|21 with v before B=12211 matching C(u) to any
prescribed precision. This particular placement cannot be a
failing D on the left of B at a 1→0 switch. It supplies the
five sites of B jointly once late enough and precise enough.
However none of the four marked sites of the original D can
be recovered anywhere in those five sites even at five bits.
The opposite switch with a different mark is still possible.

### An actual placement

Choose an arbitrarily late match at the strongly supplied
left cut of the first D, through four more bits than needed
and at high enough precision to force its next letter to be
2. Indeed the actual next 1 fails strong supply. Carry both
cuts by ρ four times. At each step the next run starts in
1 since the first four carried parities are zero. The known
alternative prefix after the cut goes through

    2 → 12 → 22 → 122 → 2211.

Expand with alternating colours and drop the first site.
One can use the first site of the following run without
knowing its length. Thus 22 gives 1221 and the last image
in fact begins 221121. Each of the last two expansions
also places a 1 just before the carried cut. In the last,
the run before that 1 ends in 2, preceded by 1 since that
run has length one. Thus we have 12|12211|21 on the
alternative. On the true side the last step comes from
X=2211, preceded by a 1 and followed by 2. Expanding gives
12|11221|21. Here the run after X has length 2, so it
**begins with two 1s** after the last 2 of the gap expansion.
Only its first 1 is needed.

The carried cuts are u+1 and v+1. Their parities agree with
the successive true ones by the crossing rule. Agreement at
each requested precision survives four steps at a cost of
four bits. Cross the common preceding 1 backwards to obtain
the required agreement at u and v. Both are even.

### The opposite switch fails on this witness

Write u_i=ρⁱ(u) and v_i=ρⁱ(v). Agreement of C through four
bits gives equal parities at i=0,1,2,3. The true gap starts
after u+1. Its carried left cuts are

    u+1, u₁+1, u₂+2, u₃+3.

The first step uses the initial 1. The second uses the 2
after u₁. Now u₁ is even because u₁+1 is the odd cut of
Y=1122. The sites after u₁ start 21, so expanding from
colour 1 and dropping the first site gives 12 after u₂.
This proves the last offset. The last two displayed cuts
have the same parity by the paired rule. Thus u₂ and u₃
differ in parity, and so do v₂ and v₃. A failing D after v
would require v₂ and v₃ of the same parity. By the [window check](../../structure/five-cycle-gaps/NOTE.md), no other gap can meet the five
at this even cut. The five sites therefore have strong
supply. This is joint since consecutive maximal strong
intervals with nonpositive spacing eventually overlap by
more than five, by [signed descent](../signed-gaps/NOTE.md)
(each pad increases a nonnegative overlap by at least two).
There are finitely many chains and positive spacings have
failing sites, so no late five good sites can span a seam.

### Comparing the original four marked letters

Index both words 1 through 5. The letter and the first bit
(site parity) leave exactly these possible comparisons.
We number bits from one. All starting marks at u and v
agree through at least five bits.

| Original site in A | Candidate site in B | A bit that disagrees |
|---|---|---|
| 2 | 4 | 4 |
| 3 | 3 | 2 |
| 4 | 2 | 2 |
| 5 | 1 | 3 |
| 5 | 5 | 5 |

For 2→4 the marks after the leading 1 agree. The next 22
of B expands to 2211 then 112212 of odd sum, since v+1
is odd and P(v+1) is even. For 3→3 the first two letters
have sums 2 and 3. For 4→2 the extra 12 in A has odd sum.
For 5→1 the initial 1122 expands to 121122 of odd sum.

For 5→5 use the first four letters. Since P(u) and P(v)
are odd, the expansions are

    1122 → 121122 → 211212211
    1221 → 122112 → 211221211.

The transposed 12 and 21 expand in the same starting colour
to words differing at one letter only. The sums then have
opposite parity, giving different fourth-iterate parities
at the ends, as claimed.

This explains the failure of this join with one marked
witness. No extra mixed edge is excluded.

## Unique pasts after a change

Consider two-sided limits z of actual gaps with sites 1 through 4 at the centre. Take p from the matching left arm with a changed next letter, and q from the matching right arm with a changed preceding letter. Thus p agrees with z through site 0 and differs at 1. The row q agrees from 5 onwards and differs at 4. Use the [simultaneous construction](../../structure/gap-orbits/NOTE.md) at any phase. Start at gaps tending to infinity, copy each endpoint with precision exceeding the number of expansion steps by a quantity tending to infinity, and carry the cuts by ρ on the left and λ on the right through a growing number of steps. The matched arms grow by padding. Keep all earlier ages in the limit. The three central words alone would not suffice.

In the full smooth shift of two-sided rows whose repeated complete run lengths stay in {1,2}, **every right ray of p has a unique past**. Every left ray of q has a unique future. In particular, even a sufficiently long witness taken entirely to the right of the change in p excludes a true gap at any prescribed fixed displacement. We prove the assertion for p first.

Use times i≤0 with expansion going from i to i+1. Every changed-arm limit in the claim can be lifted jointly with its true row and its entire past by diagonal extraction. At any fixed depth there are arbitrarily many earlier matched steps. The left cut of each row advances by ρ, the next letters differ, and both expansions start there with the same colour cᵢ. These properties persist by locality. At the D=1221 times, the next two colours are equal, with 1 giving X=2211 and 2 giving Y=1122, then back to D.

Here is the transient H bound used in the claim, with E₁ denoting alternating expansion starting in 1. H=K₃K₄… satisfies H=2E₁(H). A long stretch of even true left cuts gives even right cuts moving by λ. Read forward after the right cut. At each step the last site of the even run gives 2 and the following runs start in colour 1, so a prefix of H of length n grows to one of length 1 plus its sum, starting with n=0. For odd left cuts moving by ρ, read backwards from the site just before or at the cut, including the last letter before the cut. The added site is the first 2 of the next run and the preceding runs read backwards start in 1. This gives reversed H prefixes. In either case unbounded lengths give arbitrarily late occurrences, by taking the final portion of a long stretch. Reversed prefixes suffice too. Enclose one such reversed copy in a longer H prefix and reverse the longer prefix at arbitrarily late sites. Thus H would be recurrent. Every fixed iterated pad of a site ≥3 stays in H since λ(2)=2. Late ordinary copies decode through the framed runs to give the required strong copies, contradicting the failing sites. Hence there is a common finite colour bound B, inherited by all the limits.

## Right rays and signed distances

If a different two-sided smooth row agrees with p on some right ray, there is a last disagreeing site h. Both rows agree at h+1 and h+2. Those letters must differ since otherwise one row would have a triple. The runs ending at h+1 have lengths 1 and 2. Index the decoded rows by matching those runs. The parent rows differ at their corresponding site and agree strictly to its right. In child coordinates the cut after site h is one left of the run end, precisely λ of the parent cut. This is the reflected argument of [Three predecessors, §7](../../structure/three-predecessors/NOTE.md). Repeat without bound. All complete runs in p determine the parent up to translation, so the resulting λ marks can be read on the original p tower, even if the other row has different coordinates on its left.

Write dᵢ for the λ cut minus the changed ρ cut in row i. Then dᵢ₊₁ is the oriented sum between the cuts minus 2. For dᵢ≤0 this is ≤dᵢ−2. For dᵢ≥9 it is ≥dᵢ+⌊dᵢ/3⌋−2≥dᵢ+1. A nonpositive backward tail is impossible, and once positive the backward distances stay positive. A backward tail ≥9 is likewise impossible. The interval 1 through 8 is backward invariant. In this interval the intervening word w evolves by F_c, expansion from colour c with one site removed from each end. This argument excludes **any** infinite past λ track on p once the graph test below is applied.

## Returning arrows by hand

For w of length n with k twos the image length is n+k−2. The two images are exchanges of each other. Reversing the input reverses the image if the initial colour is kept for odd n and exchanged for even n. The counts of nonempty triple-free words at lengths 1 through 8 are 2,4,6,10,16,26,42,68 by separating the last runs of lengths one and two. They sum to 174. The numbers of sources with images of allowed length are 0,3,6,10,16,26,21,1. Indeed length 7 allows at most three twos and exchange splits its 42 words equally. Length 8 allows only 11211211. Both colours always work for these sources, giving 166 arrows.

Lengths 6 to 8 cannot decrease, so a cycle there needs exactly two twos at every step.

* At length 8 the four runs of colour 2 leave at least three twos after trimming.
* At length 7 starting in 1 leaves at least three twos. Starting in 2 requires both doubled runs on even indices to leave only two twos. Choosing two of positions 2,4,6 always leaves 111.
* At length 6 both twos must likewise lie on runs of colour 1, hence at indices of the same parity. Avoiding triples leaves 112121 and its reversal. The required image of 112121 is 211211, with its twos of opposite parity. Reverse for the other case.

For length 5 only k≤2 can occur on a cycle. The table gives one colour, with the other obtained by exchange.

| w | F₁(w) |
|---|---|
|11211|2112|
|11212|21121|
|21121|12122|
|21211|12112|
|12112|22121|
|11221|21122|
|12211|22112|
|12121|22122|

From length 4 the only entries to length 5 come from 2122 or its reverse. They give 12112 or its exchange, or their reversals. These go either above length 5 or into the four-cycle with no route back to 4. Thus no cycle crosses 4 and 5. The table leaves 11221↔12211 in colour 2 and 11212→21121→21211→12112→11212 in colours 1,2,1,2.

Lengths ≤3 never increase. At length 4 a cycle therefore requires k=2. From 2112 the images are 1212 and 2121, whose images all change length. From 1221 the images are 2211 and 1122. Each of the latter two can return to 1221 or go to 2112. Thus the only returning edges here are the two excursions from 1221 and back, with colours 1,1 via 2211 and 2,2 via 1122. They can be concatenated freely in the graph.

At length 3 with k=2 the only constant-length choices are 122↔221 in colour 1 and 212→212 in colour 2. At length 2 the only candidate 22 goes to 12 or 21. Length 1 has no arrows. This accounts for exactly 6+4+3=13 returning arrows.

## Phase and compactness

A nonreturning edge cannot occur twice on a walk. Thus sufficiently far back every edge returns and the walk stays within one strongly connected component. Constant colours contradict B and alternating colours contradict the paired ages. The surviving component visits D every other age. At a true D age it cannot have D because the first letters in z and p differ. Consequently the two schedules of paired colours are staggered. Every consecutive pair sufficiently far back is equal, contradicting B again. This excludes the proposed alternative past for **every** ray, and excludes a true gap with unbounded ancestry in p by taking its right endpoint as the λ track. Reflection exchanges ρ and λ and reverses the central word. Its first expansion colour is the opposite of c because the true interval has length four. Pairing and B persist, giving the assertion for q.

For each fixed s and R there is M(s,R) common to the changed-arm limits. Agreement of a smooth row with p on [s+1,s+M] forces agreement on [−R,R]. Otherwise take a converging subsequence of both rows and the marked towers with M tending to infinity. The limit still obeys the same conditions including B, shares the right ray, and differs somewhere in the finite target window. This is impossible.

For witnesses p[s+1,…,s+M] in sufficiently late ordinary placements in K, consider a second gap. For each fixed displacement d of a true gap from the witness start, there is likewise an exclusion length M(s,d). If lengths grew without bound, pass to the same limit with the true gap marked at the given displacement. It would give a λ track on the limiting p itself. In actual late placements the ancestry tends to infinity along the finitely many persistent chains of the gap classification. One can take a maximum for any fixed finite range of d. No common bound for unbounded displacements follows, and the literal four letters alone need not certify a true gap.

For completeness, bounded early positions in K cannot supply growing witnesses either. By [Proposition C2](../../structure/three-predecessors/NOTE.md), any eventual K tail has two smooth pasts. With A the reversal of H, the row A 212 H decodes to itself and the rows A 11221 H and A 12211 H decode to each other, directly by H=2E₁(H). They are smooth and the first two differ immediately before H. Agreement at a fixed early position through unbounded lengths would therefore give a farther right ray of the limiting p with two pasts. For reflected witnesses growing towards the left the initial boundary already prevents this case.
