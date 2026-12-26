# A test for marked returns using exchanged unions of recurrent words

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** No cut from 3 onward has arbitrarily late matches at every precision if and only if every fixed cut from 4 onward has arbitrarily high pads containing two consecutive maximal recurrent intervals whose entire union recurs after letter exchange. The overlap yields arbitrarily long words occurring only finitely often whose letter exchanges and all proper factors recur.

**Status.** The equivalence is unconditional. Whether either placement property holds for K remains open.

**Disclosure.** Developed with AI research tools directed by the author. The component proofs received independent hand review.

## The test

K begins 122112 and lists its own run lengths. Write P for the prefix sum through a cut, λ=P−1, ρ=P+1, and C(x) for the parities of x,P(x),P²(x),… . The closed cut interval [a,b] represents sites a+1 through b. Its pad is T[a,b]=[λ(a),ρ(b)]. Let J exchange the letters 1 and 2. A word recurs if it occurs arbitrarily late in K. Let ℒ be the set of such words.

A cut has **strong supply** if for every q≥0 there are arbitrarily late cuts with the same first q bits of its history. Write M_q for the inclusion-maximal cut intervals with a≥4 whose words recur with their first q history bits at the starting cut. Allow a=b. At q=0 this just tests the word. Order the maximal intervals by their left endpoints.

**Theorem.** The following conditions are equivalent.

1. No fixed cut x≥3 has strong supply.
2. For every z≥4, arbitrarily high pads Tʰ[z,z] contain two consecutive members [A,B],[C,D] of M₀ with A<C≤B<D for which the exchange J K(A,D] of their whole union recurs.
3. For every fixed q≥0 and every z≥4, arbitrarily high pads Tʰ[z,z] contain consecutive overlapping members [a,b],[c,d] of M_{q+1} whose whole union recurs with the first q bits at a.

In condition 2 the original union has only finitely many occurrences. In condition 3 all sufficiently late joint copies matching q bits disagree at the next bit. Each arm separately has arbitrarily late copies matching q+1 bits that change both of its own exterior letters. These need not be the same placements. The pads constrain the source pair, with no bound on where the copies occur.

We first prove 1 implies 3. All arguments through the construction of the pair assume condition 1.

## Matching and padding

Write $R_q[a,b]$ for arbitrarily late copies of sites $(a,b]$ with agreement of the first $q$ column bits at the starting cut. At zero bits this is ordinary recurrence of that word. The empty word still marks a cut. Write $T[a,b]=[\lambda(a),\rho(b)]$ with $\lambda=P-1$, $\rho=P+1$.

Across a matched letter, agreement of the first $q$ bits transfers in both directions. Induct on $q$, starting with zero. Parity transfers across one site. At the next level the intervening runs have the same length and, by parity, the same colour. Transfer the remaining bits over those letters using the induction hypothesis. This proves inheritance by every closed subinterval, including a single cut.

For all $q\ge0$,
$$
R_{q+1}[a,b]\quad\Longleftrightarrow\quad R_q(T[a,b]).
$$
The padded word consists of the last letter of run $a$, all runs $a+1,\ldots,b$, and the first letter of run $b+1$. The first parent bit fixes the colours. The remaining bits at $P(a)$ transfer back over one letter. Conversely the first and last changes of a copy identify the bounding run ends, the same end for an empty middle. Reading the interior lengths and the first colour recovers the parent word and parity, and moving the mark forward one site recovers the other bits. Unbounded positions remain unbounded in either direction. Equality of the left exterior letter with the first pad letter detects $K_a=2$, and equality of the right exterior letter with the last pad letter detects $K_{b+1}=2$. Thus either matched flank transfers both ways, moving the mark when necessary.

## Extents and order

Unbounded ordinary right extent at a fixed start ≥4 gives a recurrent suffix. Every iterated pad of that fixed cut lies in its own suffix and would recur. Decoding would supply that cut, contrary to condition 1. Larger precisions inherit finiteness. Every recurrent interval at precision $q$ therefore has a maximal cover, as there are finitely many earlier allowed starts. Maximal starts and ends are strictly increasing together.

For fixed width and precision there are finitely many word and bit combinations. All combinations occurring only finitely often disappear beyond one threshold. Thus every sufficiently late start admits this width. For consecutive maxima $[a,b],[c,d]$, a width $w$ at $c-1$ has a maximal cover ending at most at $b$, so $b-c\ge w-1$ eventually. Both lengths and overlaps diverge. A late maximal word cannot begin or end with a double, since the opposite neighbouring letter would be forced in every copy. Thus it decodes uniquely by the two changes. A larger recurrent parent would give a larger image. Conversely a larger recurrent image would give a matched parent flank by the tests above. The correspondence is strictly order preserving in both directions on the tails. Finitely many excluded starts have bounded ends, so any interval meeting a window escaping to infinity is eventually in this range.

## Counting and guards

Fix $q,z$. Choose $[L,R]=T^m[z,z]$ large enough for $L+10\le s<t\le R-10$ with $t-s\ge3$. Each padding adds at least two sites. Also $\lambda(x)>x$ for $x\ge3$. A gap at least three gains at least one under $P$ since there is no 111. Thus a gap at least three persists if one endpoint is padded inward by one at every step.

Write $S_i=P^i(s), U_i=P^i(t)$. Let $m_i$ count the members of $M_q$ meeting $[S_i-2,U_i+2]$. We show that $m_i$ tends to infinity. The width $U_i-S_i$ diverges. For any desired finite count fix a level $j$ with that many cuts in $[S_j,U_j]$ spaced at least six apart. All their images at sufficiently large levels have maximal covers. For two chosen cuts $x<y$, the segment from $P^h(x)$ to $P^h(y)$ contains $T^h[x+3,x+3]$ by the gap estimate. If for unbounded $h$ a single member at that level covered both images, even with a different member each time, decoding would give $R_{q+h}[x+3,x+3]$ for unbounded $h$. Truncating precision contradicts the hypothesis. There are finitely many pairs at fixed $j$, so the count tends to infinity.

Let $D_i=[S_i-2,U_i+2]$. If a parent ends at or before $S_i-3$, its image ends at or before $S_{i+1}-3$. The reflected inequality holds on the right. Thus every late member of $M_q$ meeting $D_{i+1}$ decodes to a distinct parent in $M_{q+1}$ meeting $D_i$. Assign each to a containing $M_q$ member meeting $D_i$. If these assignments were eventually injective, $m_{i+1}\le m_i$ eventually. Hence there are collisions for unbounded $i$. By endpoint order the common cover contains all intervening $M_{q+1}$ members as well, giving a globally consecutive pair.

Eventually every $M_q$ member meeting $D_i$ lies inside $T^{m+i}[z,z]$. Indeed a left escape covers $[P^i(L),S_i-2]$, hence $T^i[L+3,L+3]$. A right escape covers $[U_i+2,P^i(R)]$, hence $T^i[R-3,R-3]$. Both inclusions follow from the same one-sided gap estimate. Infinitely many escapes on either side contradict the hypothesis at that fixed guard cut.

## Joint copies and exchange

Write the consecutive pair as $[a,b],[c,d]$. The whole union $[a,d]$ inherits $R_q$ from the common cover. Infinitely many copies also agreeing at bit $q+1$ would contradict maximality of either arm. For each arm separately, arbitrarily late $(q+1)$-bit copies matching even one specified exterior letter would extend the arm. Outside the union of two finite sets of exceptions both exterior letters change together. Thresholds may depend on the chosen pair.

At $q=0$ take **one more padding**. The two images are consecutive ordinary maximal recurrent intervals, since an intervening late ordinary maximum would decode strictly between the two parents. Every sufficiently late copy of $(a,d]$ after a cut $y$ has $y-a$ odd. Its expansion with the two pad letters is the exact letter exchange of the entire word on
$$
(P(a)-1,P(d)+1],
$$
starting after $P(y)-1$. This includes both arms in full and their common overlap. The source pairs occur in arbitrarily high pads of each fixed cut, and for each chosen pair the exchanged word occurs arbitrarily late. Maximality refers to the source arms. At the destination the exchanged hull itself recurs, so its proper arms cannot be maximal there.

## Recovering the precision and the converse

Condition 3 at q=0 thus gives condition 2. This implication also works without assuming condition 1 in advance. A cut z≥4 with strong supply would make every pad of that cut recurrent at every fixed precision by taking enough bits. The pad could not contain two distinct entire maximal intervals at that precision, since it would extend at least one. A supplied cut 3 supplies P(3)=5 by dropping one bit. This proves that either universal placement property implies condition 1.

One can also obtain all precisions directly from condition 2. Decode a sufficiently late exchanged copy of the union. The run lengths recover an ordinary copy of the joint parent word with opposite starting parity. Decode q further times. Each ordinary step restores one matching bit and shifts the disagreement one place, since transport through the common first pad letter is invertible at every precision. The two source arms descend in order to consecutive members of M_{q+1}. An intervening member would have an intervening image. Strict increase of both endpoint maps preserves containment in the pad of age h−q−1. For fixed q, as h grows all these inverse steps remain in the late range. This proves the claimed placement for each fixed precision.

The contrapositive has an important quantifier. Excluding these pairs eventually in even one fixed pad family yields **some** strongly supplied cut ≥3. It need not identify the cut generating that family or establish supply at cut 3. The [strong row bound](../signed-gaps/NOTE.md) already rules out condition 1, since under condition 1 every site after cut 3 would lack strong supply and late row lengths grow without bound.

## What is missing at the overlap

For a late source pair in condition 2, put O=K(C,B], l=K_C and r=K_{B+1}. Then

    l O r ∉ ℒ,     l O J(r) ∈ ℒ,     J(l) O r ∈ ℒ,     J(l O r) ∈ ℒ.

Indeed, if [C−1,B+1] recurred, take a maximal cover [u,v]. If u≤A it extends the first member, and if v≥D it extends the second. Otherwise A<u≤C−1 and B+1≤v<D contradict adjacency. Each one-sided deletion recurs within one arm, so all sufficiently late copies of that deletion must change the missing letter. The exchanged union gives the last inclusion. Thus the original word occurs positively but finitely often, while all its proper factors and their exchanges recur. Since the overlaps grow, such words have unbounded lengths in each pad family.

## An upper bound from backward forcing

Let B₀(A) be the least continuation length after A that forces the preceding sites 3 through A against competitors in the smooth language. By [Corollary A1(a)](../../structure/three-predecessors/NOTE.md#1-results), B₀(A)≤7(A+1), taking the block from site 3 through A. Under condition 1 every sufficiently late pair of condition 2 satisfies

    D−A < B₀(A).

Otherwise take A tending to infinity with D−A≥B₀(A). Choose an arbitrarily late exchanged copy and exchange it together with its preceding A−2 letters. The result is smooth since exchange preserves run lengths. Its final D−A letters equal K(A,D], so the preceding letters must be K(2,A]. Undoing the exchange gives arbitrarily late exchanged prefixes of H=K₃K₄… of unbounded lengths.

The exchanged H begins with 1, then alternating runs of lengths H starting in colour 2. For a desired prefix of H of length n, take at least two plus the sum of those n letters in the exchanged copy. Reading n complete runs after the initial change gives that ordinary prefix in K. Its start escapes since the first boundary has run index at least half its position. Hence H recurs. In particular all pads of cut 4 recur, contradicting condition 1. The overlap estimate alone gives no lower bound reaching this forcing length.
