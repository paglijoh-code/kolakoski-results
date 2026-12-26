# Two end losses and a parity loss at the same occurrence

**Author:** Johnny Paglino

*Version 1.1.*

**Abstract.** Assume the uniform row bound and a recurrent record without deep copies. Then there are arbitrarily late occurrences of unbounded length for which every sufficiently late copy changes the preceding letter, the following letter and the starting parity. The minimal losses meeting its two ends spell different words.

**Status.** Conditional on the row bound and the failure of deep copying. An independent blind AI reader checked the argument by hand. A second independent reader supplied the proof that the two words differ.

**Disclosure.** Developed with AI research tools directed by the author. The component proofs received independent hand review.

K = 122112… lists its own run lengths. Use cuts after sites,
P for prefix sum, λ=P−1 and ρ=P+1. A mark C(x) gives the
parities of x,P(x),P²(x),… . Write [a,b] for the word at sites
a+1 through b. Its pad F[a,b] has cuts λ(a),ρ(b).
A record gives a word and a finite prefix of the mark at its
left cut, either part possibly empty. Recurrent means occurring
arbitrarily late. A placement has strong supply when it recurs at each finite mark precision. A record has [deep copies](../gap-centres/NOTE.md) if for each R it occurs arbitrarily late more than R sites from every late four-site gap of unsupplied sites, with its word and R sites on both sides jointly strongly supplied.

Assume an **open uniform row bound**. In each row of sites from Pⁱ(2)+1 through Pⁱ⁺¹(2), at most a fixed number of disjoint nonempty intervals can lack strong supply.
Suppose some recurrent record has no deep copies.

## Ordinary conclusion

There are arbitrarily late placements [a,b] of recurrent words B
of unbounded length such that **all sufficiently late copies** of
each B have

* the other preceding letter,
* the other following letter, and
* the other starting cut parity,

all relative to this one placement. In particular B is maximal
recurrent there, meaning neither one-letter extension there recurs.
One ordinary minimal loss starts at cut a−1 and another ends at cut b+1. For r≥3 their words differ. A minimal loss in [the count of minimal losses](../minimal-losses/NOTE.md)
is a word with finitely many copies whose two end deletions both recur.

The placements have the form F^r[u,u+4] with 1221 at the source,
r even and tending to infinity, and the first r parities along ρ
from u equal in consecutive pairs. Thus **one sufficient test**
for deep copies of every recurrent record is that every sufficiently
late maximal recurrent placement of this form, for all sufficiently
large even r, recurs at its own starting parity. The test itself
requires no identification of a gap. The threshold on starting
positions must work uniformly in r.

## Transfer along real gaps

Use the [gap classification](../signed-gaps/NOTE.md) and [paired itinerary](../even-double/NOTE.md). On a persistent chain write D_i
for the 1221 gap after cut u_i, at age 2i in the chain. Ages
count expansion steps. The intermediate gap is X=2211 or Y=1122
according as u_i is even or odd. Write this digit as d_i.
Left cuts advance by ρ, right cuts by λ. The intermediate left
parity is still d_i. There is a [uniform bound on constant runs](../../structure/gap-orbits/NOTE.md#separation-even-on-half-lines)
of the late digits on these finitely many chains.

By [the three interior cuts argument](../gap-centres/NOTE.md#a-match-away-from-the-prescribed-offset), choose arbitrarily late blocks ending
at D_j with these properties, passing to one chain.

1. For a fixed p, at every D in the block, the p-bit mark
   at each interior cut forces **that offset** in a real D
   gap at every sufficiently late match.
2. Both digits occur in the block strictly before j. Choose
   the block length first using the constant-run bound.

The marks at an earlier D_i, i≤j, force the same three
respective offsets at precision p+2(j−i), even before the block.
Here and below we use only sufficiently late stages in the chain.
For clarity, follow the centre by P and then λ at X or ρ at Y
to reach the next centre. Each step costs one bit. Any match
therefore reaches a real D centre at j. Pull that gap back along
its own chain. An exterior or boundary cut cannot enter the
interior, and the first P sends offsets 1,2,3 to 0,2,4. Only
the centre works. For offset 1 iterate ρ twice per digit through
the first 0, reaching a certified centre. For offset 3 iterate
λ twice through the first 1. Only the asserted starting offset
survives that first pair of steps in each case, by the table
in [the two other cuts](../gap-centres/NOTE.md#the-two-other-cuts). Inside the chosen block use its own offset tests directly.

Consequently at any such precision or higher, recurrence of
**any** one of the three bare marks implies recurrence of the
marked D. Walk over 1221 from the forced offset. The same
holds for any of its sites, each incident to an interior cut.
The reverse implications follow by restriction.

## Find the jump, allowing its precision to grow

Let Q_i be the first absolute age 2i+t at which F^t D_i fails
to recur. Recurrence of this pad is equivalent to recurrence
of D_i through t bits by padding and decoding. In particular Q_i
is finite since a gap site lacks strong supply. It is nondecreasing
in i because F² D_i contains D_{i+1} at the prescribed position.
Also Q_i−2i tends to infinity by finiteness of the records at
each fixed precision.

Set A=Q_j−1. For j large, A is even. Indeed the first loss at
D_j cannot be at even precision t with t−1≥p. Late copies through
t−1 bits must be at real D gaps. Agreement through t−1 bits is
equivalent to agreement of the first t−1 parities along ρ,
since a ρ step drops the first bit and crosses one known letter,
invertibly on the remaining bits. The missing parity is forced
by pairing.

Take the **earliest** k on this chain with Q_k>A. Then

    k ≤ j,     Q_{k−1} ≤ A,     Q_k = Q_j,     r = A−2k.

Here k tends to infinity because every fixed Q_i is finite.
Also r−2(j−k)=A−2j tends to infinity, so r covers all three
required offset tests at k. We did not assume a jump occurs in the
original fixed block.

## No way to keep just one end

Write u=u_k, v=u+4. Through r bits D_k recurs. Every sufficiently
late copy is at a real D gap. If even one of its two exterior
letters were retained arbitrarily late, the preceding digit
would agree. Indeed expansion of X gives 1[1221]2, expansion
of Y gives 2[1221]1. This would recover D_{k−1} through r+2
bits by prefixing the preceding digit twice to the ρ itinerary.
The preceding gaps go to infinity too. That contradicts
Q_{k−1}≤A. Both exterior letters must therefore change at
every sufficiently late copy.

At precision r even a single site inside D_k fixes the marked
D at late copies. So no recurrent record at this precision
meeting its sites can cross either boundary at this placement.
Both pairs straddling a boundary are minimal losses at precision
r, since the exterior sites have strong supply. At r+1 all
three bare interior marks and all four individual sites lose
recurrence together because Q_k=A+1.

To return to ordinary words, put [a,b]=F^r[u,v]. Every late
copy decodes to a late marked D_k. A single exterior letter
of a pad determines the corresponding exterior letter of its
parent. It repeats the pad's end letter exactly when the
adjacent run has length 2. Thus both exterior letters change
also at the ordinary copy. Matching the starting parity of B
arbitrarily late would make its next pad recurrent, impossible.

In fact [a−1,ρ^r(u+1)] is already transient. Its recurrence
would give the first site of D_k through r bits with the
preceding letter intact. Take the shortest transient prefix.
Its first deletion lies in B and its last deletion recurs
by minimality. Likewise use the shortest transient suffix
of [λ^r(v−1),b+1]. This proves the two ordinary losses.
At the next age each F^(r+1) of an interior bare cut contains
a minimal loss. These latter losses need not be distinct.

## Why the two words differ

Take r≥3, which costs only a finite initial part of the sequence.
Call the left loss [a−1,c] and the right loss [d,b+1].
The interval [a−1,ρ^r(u)] lies in F^r[u−1,u], a recurrent pad
of the strongly supplied exterior site. Hence c>ρ^r(u).
In particular deleting both end letters of the left loss leaves
an occurrence of F^r[u,u] at its start.

If the two words were equal, the same bare pad would occur starting
at cut d+1>λ^r(v−1) and ending at or before b=ρ^r(v). Decode it
to a cut x. Its endpoints are λ^r(x),ρ^r(x), so strict increase
gives v−1<x≤v. Thus x=v and C(u), C(v) agree through r bits.
But P²(v)−P²(u)=9, since the expansion of 1221 is 122112 or
211221, each with three 2s. Their third bits disagree. This proves
the stronger reading. No disjointness is needed.

## Consequences and limits

The recurrent words B have unbounded lengths and occur at both parities. Their prefixes rule out a parity lock at every length. By [Parity lock, Theorem A](../../structure/parity-lock-morphicity/NOTE.md), K would therefore be nonmorphic.

The tail from site 3 would also be nonrecurrent. Otherwise every sufficiently late occurrence would recur with both of its actual neighbours by copying a long enough prefix of the tail. That contradicts the two end losses.

The proof gives no uniform bound on how far back one must go to find the jump. It does not show that the two losses are disjoint or that their count through length n grows faster than log n. Whether the hypotheses hold remains open.
