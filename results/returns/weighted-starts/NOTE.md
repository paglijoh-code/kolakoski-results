# One exceptional set for all finite precisions

**Author:** Johnny Paglino

*Version 1.1.*

**Abstract.** Count a starting cut once if some recurrent word there has only finitely many copies starting at that parity. Under a weighted summability condition on these cuts, a single exceptional set of density zero suffices for every fixed width. Outside it, all sufficiently late starts admit arbitrarily late copies agreeing at any prescribed finite precision. With a slightly larger weight base the conclusion extends to widths growing exponentially in the row number.

**Status.** An independent blind AI reader checked the counting and decoding arguments. An independent reader checked the extension to growing widths. The hypothesis on the exceptional starting positions is open.

**Disclosure.** These results were discovered with AI research tools, directed by the author.

## Statement

K = 122112… gives its own run lengths. Cut x follows x letters.
Let P(x) be their sum and C(x) the parities of x,P(x),P²(x),…
in order. The interval [x,z] denotes the word on sites x+1 to z.
Recurrent means occurring arbitrarily late in K.

Let S consist of the cuts y where **some nonempty recurrent word**
starting at y occurs only finitely often at cuts of the same parity as y.
There is no bound on its width. Count a cut just once. Put
N_i=Pⁱ(2), R_i=[N_i,N_{i+1}) on the integer cuts, i≥0, and write

    W_A(D) = Σ_{i≥0} A^(−i) #(D ∩ R_i).

**Claim.** Suppose every sufficiently long factor of K has mean
letter at least a>1, and W_A(S)<∞ for some 1<A<a. There is one
set D of cuts with W_A(D)<∞ and natural density zero such that
for every integer w≥0, every sufficiently late x outside D has
the following property. For every r≥0 there are arbitrarily
late copies of [x,x+w] agreeing with C(x) in its first r bits.
The cutoff depends on w alone. The copies may depend on r.
The condition on S is an assumption.

## A tree of actual positions

Give y as children the cuts P(y) through P(y+1)−1. They precede
the sites in run y+1. Each row partitions the next row into such
families. In particular distinct roots of one row have disjoint
descendants at each age. Call a cut eligible if its next letter
is 2. Fix A<B<a.

There is one h≥1 such that each eligible cut has at least B^h
eligible descendants at age h. Starting with a 2, its descendants
give a length-two block in one step. A length-two block grows in
one step unless it is 11, in which case it expands to 12 or 21.
Thus length at least three is reached within three steps. Every
block of L≥3 sites gains at least floor(L/3) sites by the absence
of 111. It therefore reaches the threshold for mean a by a common
age k and has length at least a^(h−k) at every age h≥k. At least
the integer part of one third of that length consists of 2s.
Taking h sufficiently large proves the assertion.

At each multiple of h retain just the eligible endpoints, and
between such levels keep the paths to them. From each eligible
root send mass one, splitting equally among its retained endpoints
h levels later, then repeating at each such endpoint. At any age t
a specified descendant receives at most

    B^(−h floor(t/h)) ≤ B^(h−1) B^(−t),

since its mass is at most that of its ancestor at the preceding
multiple of h (or itself at a multiple).

Only eligible cuts are counted as roots. Call such a root lost if there is no infinite retained path from it
avoiding S, including at age zero. At a lost root, finite branching
gives a finite depth by which every path has met S. Otherwise
successively choose children admitting arbitrarily long avoiding
continuations. Thus over the ages the mass hitting S, even
counting repeated hits, totals at least one per lost root.
Write b_i for the number of lost roots in row i and s_i for the
number of cuts of S there. By disjointness in that row,

    b_i ≤ B^(h−1) Σ_{t≥0} B^(−t) s_{i+t}.
    Σ_{i≥0} A^(−i) b_i ≤ B^(h−1) W_A(S)/(1−A/B).

Indeed the terms with i+t=j have weights A^(−j)(A/B)^t before
the fixed factor. Let D consist of the first ten cuts and the
three translates by 6,7,8 of the lost roots in the rows. Forward
translation cannot increase their weights. Hence W_A(D)<∞.
In fact the count up to the end of row i is o(A^i). After
division by A^i the contribution of any fixed initial group
of rows tends to zero, and the rest is bounded by the tail
of the convergent weighted sum.
In the same row every cut is at least N_i≥c a^i for some c>0
by the mean bound on long prefixes and P(n)>n for n≥2.
Thus the number of excluded cuts up to X is o(X^(log A/log a)),
also within incomplete rows. In particular D has density zero.

## Keep the source fixed

Take x outside D sufficiently large and choose y among x−8,
x−7,x−6 eligible, using the absence of 111. It is not lost.
Fix an infinite avoiding path y=y₀,y₁,… . For each fixed w,
the interval [y,y+w+8] is recurrent once x is sufficiently late,
because there are only finitely many words at that width and
those occurring finitely often have last occurrences.

Use the pad F[u,v]=[P(u)−1,P(v)+1] at positive u. Its word
consists of the last letter of run u, all runs u+1 to v, and
the first letter of run v+1. It is determined by the parent
word and u modulo two. Put z₀=y+w+8 and z_{i+1}=P(z_i)+1.
Inductively [y_i,z_i] recurs and contains the actual interval
Fⁱ[x,x+w]. Indeed the left gap g from y_i to the left cut of
that interval starts at least six and becomes at least

    g + floor(g/3) − 2 ≥ 6

by the sum over the gap and y_{i+1}≤P(y_i)+1. The right endpoints
remain ordered. Each carrier [y_i,z_i] is nonempty and starts
outside S, so has arbitrarily late copies with its actual parity.
Its pad thus recurs. Cropping the left edge to y_{i+1} leaves the
next carrier, still recurrent.

Finally a copy of a pad agreeing to q bits at its left cut
decodes to a copy of the parent agreeing to q+1 bits. The first
and last changes locate the boundaries after runs u and v,
coinciding for an empty parent. The intervening complete runs
restore the word, and the initial colour restores u modulo two.
Crossing the first letter of the pad reaches P(u), whose history
is C(u) without its first bit. Such a crossing preserves agreement
to q bits. Indeed crossing e at a history ds gives first bit 1−d
and applies e successive crossings of letter 1+d to the suffix s,
since those are the letters of the corresponding run. Induct on q.
Decoded cuts still escape to infinity since P(u)≤2u.

For each r, decode arbitrarily late ordinary copies of Fʳ[x,x+w]
exactly r times. This supplies the required copies at the original
source and completes the proof.


## All recurrent intervals and growing widths

Here λ(x)=P(x)−1 and ρ(x)=P(x)+1. Use ρ(∞)=∞. A word at a cut is strongly supplied if for every finite r it has arbitrarily late copies at that precision of the actual history there. This includes empty words. Let T consist of cuts at which **some ordinarily recurrent word of any width** fails strong supply. This concerns the true placement, even if the same word has strong supply elsewhere.

**Theorem.**

1. W_A(S) is finite if and only if W_A(T) is finite.
2. When these sums are finite, for any A<A′<a there is a set D′ of finite W_{A′} and natural density zero such that every sufficiently late x in row i outside D′ has strong supply at all widths from 0 through ⌈(A′/A)^i⌉. The cutoff is independent of the precision and the width in this range.

Use the tree construction above, with L equal to the set D constructed there. If W_A(S) is finite there is a set L of finite W_A such that each sufficiently late x outside L admits a cut y in [x−8,x−6] and an infinite path y=y₀,y₁,… outside S with P(y_j)≤y_{j+1}≤P(y_j)+1. Only this input and the pad transport from that argument are needed.

### Endpoints

Write U(x) and V(x) for the largest right endpoints of intervals beginning at x that recur ordinarily and at the actual parity, respectively. Take ∞ for unbounded endpoints. Both functions are nondecreasing by deleting the first letter of a recurring interval. Both include the empty interval. Thus S={x:V(x)<U(x)}.

At all sufficiently large u,

    U(x)=ρ(V(u))   if   λ(u)≤x<λ(u+1).

Indeed for each v≥u, [u,v] recurs at its actual parity exactly when [λ(u),ρ(v)] recurs ordinarily, by padding and the two bounding changes. Suppose V(u)=v is finite. The next tested endpoint is ρ(v+1), larger by one or two. In the second case an occurrence through ρ(v)+1 ends with the complete double of run v+1. Its forced opposite neighbour extends it to ρ(v+1). Thus even one more letter beyond ρ(v) is impossible recurrently. Infinite V(u) is immediate. The only possible additional x is λ(u)+1=P(u) when run u+1 is a double. At this cut any copy of length at least two begins with that double and has its left neighbour forced. This gives the same U as at λ(u), since V(u)≥u+1 for all sufficiently late u by finiteness of the one-letter parity records.

Let J={x≥1:U(x)>U(x−1)}. Take M large enough that the formula holds for all u≥M−1, λ(u)>u for u≥M, and every j≥M in row i has j−6≥N_{i−1}. This last choice is possible since row lengths tend to infinity by the mean bound and P(n)>n at n≥2.

Every jump x≥λ(M) is λ(u) with u≥M and V(u)>V(u−1). Either u or u−1 is in S, or u is itself a jump. Following this rule backwards strictly decreases the cut until one reaches a seed. Hence J above M is covered by the forward λ-orbits of

    [M,λ(M)]  ∪  ((S ∪ (S+1)) ∩ [M,∞)).

The seed set has finite W_A. If j is such a seed in row i, then λ^t(j)≥P^t(j−6)+6≥N_{i−1+t}+6. The six-place separation persists by no 111, since a gap g≥6 becomes at least g+floor(g/3)−1. The entire orbit costs at most A·A^(−i)/(1−1/A). Summing over seeds gives W_A(J)<∞.

### All ordinarily recurrent widths

Remove L and J+d for 0≤d≤7, and finitely many initial cuts. This costs finite W_A. Any remaining x has U(y)=U(x) at the path root y. For any ordinarily recurrent [x,x+w], the larger interval [y,x+w] therefore recurs. Use this as the initial carrier and the right endpoints z_j=ρ^j(x+w). At each stage the carrier [y_j,z_j] is nonempty, recurrent and starts outside S, so its pad recurs and cropping the left end to y_{j+1} leaves a recurrent carrier. The gap to λ^j(x) starts at least six and becomes at least g+floor(g/3)−2≥6. Hence every iterated pad of [x,x+w] recurs. Decoding supplies the requested arbitrarily late copies at each finite precision. This bounds W_A(T). Conversely S⊆T by taking precision one.

### Increasing widths

Fix A′ and put m_i=⌈(A′/A)^i⌉. Remove T and, in each row i, those x with a jump in (x,x+m_i]. For large i the latter jumps can only lie in rows i or i+1. Indeed N_i grows at least as a positive constant times a^i by the lower mean bound on prefixes and |R_i|≥(a−1)N_i eventually. Also A′/A<a. Each jump accounts for at most m_i starts in row i. Putting j_i=#(J∩R_i), the cost of the extra exclusions in these rows is bounded by

    Σ_i (A′)^(−i) m_i (j_i+j_{i+1}) ≤ 2(1+A) W_A(J).

Including any finitely many initial rows and T still costs finite W_{A′}. This exceptional set has natural density zero by the same row growth estimate. Elsewhere U(x)=U(x+m_i)≥x+m_i because empty intervals recur. Thus all indicated words at x recur ordinarily, and x outside T makes each strongly supplied. The witnesses can vary with precision and width.

## Relation to the parity growth gap

The [parity-trimming theorem](../parity-trimming/NOTE.md#a-common-cutoff-for-recurrent-intervals-and-eventual-vanishing-of-e) counts distinct words of a given length. Its eventual-vanishing alternative makes S finite, since each cut in S starts a recurrent interval that fails at precision one. Here the hypothesis counts actual starts across all widths. The conclusion allows exceptional cuts and the cutoff may depend on the width. It does not establish that every sufficiently late letter has arbitrarily late marked copies.
