# Splits of parity histories in every late expansion strip

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** The Kolakoski sequence has infinitely many parity histories if and only if every sufficiently late expansion strip exhibits arbitrarily rich finite branching, with the required size and initial precision fixed before the strip is chosen. The witnesses are actual ordinary copies in the strip. Another equivalent test gives the same split heights simultaneously at consecutive cuts, with the witnesses arbitrarily far out.

**Status.** Proof by hand. The simultaneous, disjoint and ordered assertions were checked separately. The rank statement uses the corrected quantifier for the minimum rank of sufficiently long words.

**Disclosure.** These results were discovered with AI research tools, directed by the author.

---

## Setting

Write K=122112… for the sequence of its own run lengths, P(x) for the sum of its first x letters, and C(x) for the parities of x,P(x),P²(x),… . A split occurs at the index of the first disagreeing bit. The expansion strip at cut a consists of cuts [a,P(a)] and sites (a,P(a)].

Finiteness of the set of actual histories is equivalent to morphicity by the [parity-lock theorem](../parity-lock-morphicity/NOTE.md). The direction from infinite histories applies even when no specific probe cut or split height is known in advance. All bounds on the depth may depend on the size, colour and precision parameters.

## Simultaneous splits on consecutive cuts

Use K=122112… with run i of length K_i and colour 1 for odd i,
2 for even i. Let P be its prefix sum, λ=P−1, ρ=P+1,
N_i=P^i(2), C(x) the sequence of parities of P^j(x) from j=0.
The strip of a is the closed interval of cuts [a,P(a)].

A split of height t at cut x for length L means the same next L
letters occur at y>x and C(y) agrees with C(x) in exactly t bits
before differing. Exact equalities never qualify. Call it a
late split if such y exist arbitrarily far out.

**Claim.** Exactly one of the following holds.

1. Only finitely many different full columns occur in K.
2. For **every** choice of integers B,R≥1 and L,G≥0 there is a
   finite H≥G such that **every sufficiently late strip** contains
   R consecutive cuts each having at least B distinct late split
   heights in [G,H] for length L.

The second conclusion holds if the numbers B_i of disjoint
intervals without later marked supply in the rows (N_i,N_{i+1}]
are unbounded. Here supply means
a later occurrence agreeing at the starting cut to any prescribed
finite precision. In fact failure of conclusion 2 gives a cover
of the tail by boundedly many pieces per row with arbitrarily
late **exact** marked copies of each piece.

The R cuts may even use the same B heights and, for each height,
the same translated copies. No bound on H is asserted. This is
a statement about actual copies in K, not about permitted words
in a tree of possible histories.

### A finite set of possible limits

For a length-L word w let Z_w be the set of limits of C(x) as
x tends to infinity through cuts with that word. Put Z=⋃ Z_w.
These are compact, and Z is closed under deleting the first bit
because C(P(x)) is the shift S C(x).

In Z_w consider those c having fewer than B different first
disagreement heights ≥G with other members of Z_w. There are
at most 2^{G+B−1} such c. Indeed fix the first G bits, keep only
these rays and suppress unary edges. At a split, either outgoing
choice uses one disagreement height. Any finite selection has
a separating finite binary tree of branching depth at most B−1,
hence at most 2^{B−1} leaves. This suffices for the same bound
on the entire set. Take the union over w to get a finite set E.

If x_j→∞ and H_j→∞ and each x_j has fewer than B late splits for
its length-L word in [G,H_j], every subsequential column limit
lies in E. Pass to a constant w. If the limit had B disagreement
heights ≥G with rays in Z_w, each other ray would provide actual
arbitrarily late copies at its indicated disagreement, since
only finitely many bits are needed. Eventually all B would be
counted, a contradiction.

### Crossing along the strip and shifting across it

Suppose conclusion 2 fails. Take H_j→∞ and a_j→∞ witnessing
failure for fixed B,R,L,G. Every R consecutive cuts of each strip
meet a deficient cut of the preceding paragraph. The strips
eventually have length ≥R by absence of 111.

Crossing any specified word permutes histories at each finite
precision, compatibly between precisions, by the run rule. Crossing e flips the first bit i and crosses 1+i exactly e times on the remaining bits. Induction on depth gives bijectivity.
Write T_e for crossing a letter e. Thus the column after the letter
is T_e of the preceding column. Crossing or crossing backwards
preserves the exact first disagreement depth, including infinity.

Every limit of columns selected anywhere in these strips lies
in the finite set obtained from E by crossing at most R letters
forwards or backwards. Indeed pass to a fixed displacement and
fixed intervening letters from a deficient cut. Retain only
members in Z and call the resulting finite set F.

Consequently the column at **every** cut x in strip j agrees with
a label f_x in F through a number of bits tending uniformly to
infinity. Otherwise choose a countersequence and extract a limit.
For large j each label is unique by separation of distinct members
of F at some finite precision. Moreover

    f_{x+1}=T_{K_{x+1}} f_x      whenever both cuts are in the strip,
    f_{P(a_j)}=S f_{a_j}.

Indeed the two sides agree to uniformly growing precision (losing
at most one bit for S), and range over fixed finite sets.

Throughout this strip the first disagreement depth of C(x)
with f_x is constant by crossing. If finite, it is positive
for large j and must decrease by one between a_j and P(a_j)
by the shift equation. This is impossible. So every label on
each sufficiently late selected strip is exact.

### From limits to actual exact returns

Each label is in Z. For a label f_x on a selected strip take
cuts tending to infinity whose columns approach it. **This
alone need not give exact copies.** Instead use that there are
infinitely many selected strips with all labels in the same
finite set F. Discard from F the labels occurring on only
finitely many selected strips and pass beyond those strips.
Every remaining label encountered there has arbitrarily late
exact occurrences.

Fix one such strip [a,P(a)] with a≥4. The starts P(x),P(x)+1
for a≤x≤P(a) cover the next strip since K≤2. Both columns
are determined by C(x), the latter by crossing the first
colour of run x+1. Thus every cut in the next strip has
arbitrarily late exact copies too. Iteration gives this for the whole tail.

For the stated cover, pad each empty cut x of the fixed strip
t≥1 times to (λ^t(x),ρ^t(x)]. Each such word has arbitrarily
late exact marked copies by iterating the same exact cut witness. At each step equal parity fixes the run colours including both exterior pads, and the remaining bits agree at the central cuts. Crossing back over equal letters transports that agreement to the left endpoints. These intervals cover
(P^t(a),P^{t+1}(a)] since adjacent ones touch or overlap at the
first step and continue to do so. The rows based at 2 and the
strips based at a interlace up to an index shift by monotonicity
of P. More explicitly, if N_k≤a<N_{k+1} then
N_{k+t}≤P^t(a)<N_{k+t+1}. Each late row meets at most two
such strips and can therefore be partitioned into at most
2(P(a)−a+1) pieces with arbitrarily late exact marked copies.
Each failure must cross a partition boundary, bounding B_i.

### Finite labels on selected strips force finitely many columns

In fact take N_i≤a<N_{i+1} on any of the infinitely many selected
strips labelled in F. On the **entire** row of cuts [N_i,N_{i+1})
all labels lie in F∪0F∪1F, where a bit is prepended. Indeed for
x<a we have a≤N_{i+1}≤P(x)<P(a) so S C(x) belongs to F.

Let D_i consist of the pairs (K_{x+1},C(x)) for these row cuts.
Then D_{i+1} is a deterministic function of D_i. A pair (e,c)
gives the first child (1+c_0,S c), and if e=2 also the second
child (1+c_0,T_{1+c_0} S c). Taking their union gives exactly
the next set, since P maps the two row boundaries to the next
two. At infinitely many i this set D_i is a subset of the same
finite set. Two sets must coincide, so the sequence is eventually
periodic. Its union is finite and all cuts from 2 on are covered.
This proves conclusion 1. Conversely a finite set of columns has
only finitely many first disagreement heights, precluding 2.

Finally apply conclusion 2 with R cuts and length L+R. Take
the witnesses at the first of those cuts. Moving all matches
forward by each offset from 0 to R−1 preserves the exact first
disagreement height by crossing, and leaves at least L common
letters. This proves the simultaneous version. □

### Ordinary repeats in the finite case

For clarity, finite columns also yield a constant M such that
for every large n there are two occurrences of the same n-word
starting by Mn. Every sufficiently late cut has arbitrarily late
exact copies of its column simply by finiteness. Fix a strip of
such cuts with a≥4 and choose one later exact copy per cut.
Let m=P(a)−a+1. Take t least with P^t(a)≥4mn. Then P^t(a)<8mn
for large n and the next strip has at least mn sites. Some padded
piece in the preceding cover has length ≥n. Its copy is contained
in the corresponding padded image of one of the fixed witnesses.
All the starting cuts are O(n), since any fixed cut is at most
P^k(a) for fixed k, and P^{t+k}(a)≤2^k P^t(a).

## Disjoint copies and rank in two strips

K is one-based starting 122112. Use P for the prefix sum,
C(x) for the column of parities of P^j(x) from j=0 and [a,P(a)]
for a strip of cuts. A word starting after x has sites x+1,… .
A split at t between two cuts is agreement of their columns up
to but excluding digit t, followed by disagreement at t.

**Strip criterion.** K has infinitely many different columns
if and only if for each M there is H such that every sufficiently
late strip contains more than M different H-bit prefixes.

**Proof.** If the test fails, take strips with a→∞ at depths
H→∞ having at most M prefixes. List one actual column per
prefix, repeating entries to make M. Pass to a subsequence
on which the lists converge entry by entry. Every column on
these strips agrees through uniformly growing precision with
one of the finitely many limiting labels.

For clarity, here is the [Simultaneous splits on consecutive cuts](#simultaneous-splits-on-consecutive-cuts) argument in
this setting. Assign the nearest limiting label at each cut
(uniquely for large strips, after deleting duplicate labels).
Crossing a letter e acts by a permutation T_e at each precision.
The label after a letter is exactly T_e of the preceding label.
At P(a) it is exactly the shift of the label at a. These equations
hold at growing precision by the actual column equations, hence
exactly since the possible pairs of sides are finite. Now the
first disagreement depth between actual and assigned columns
is constant along the strip by crossing, but drops by one under
the shift if finite. Hence the labels are exact.

Let N_j=P^j(2), N_j≤a<N_{j+1}. For each x in [N_j,N_{j+1})
with x<a the cut P(x) lies in the strip. So the columns of this
entire row are among the limiting labels and their one-bit
preimages. As proved above the set of pairs (K_{x+1},C(x)) on
the row determines the next such set. Infinitely many rows from
a fixed finite menu force repetition and eventual periodicity of
the sets. The converse is immediate. □

### Multiple actual splits

Assume infinite columns. Fix L,B≥1, G≥0 and separation d≥1.
There is H such that every sufficiently late strip contains
pairwise disjoint occurrences of a common length L word at
cuts x and y_1,…,y_B with the following properties.

* All the occurrences lie wholly inside the strip of sites (a,P(a)].
* The first disagreements between x and the y_i have heights
  G≤t_1<…<t_B<H with consecutive differences at least d.
* The y_i can all be chosen on one side of x, possibly the left.
  The finite labels of the copies also recur arbitrarily late.
* Any fixed finite number of extra colours of the starts can
  be prescribed as a partition, and all the chosen starts can be
  required to have the same colour. The partition may vary with
  the strip. Recurrence of the extra colours is not claimed.

Indeed use the criterion with M sufficiently large in terms
of these fixed parameters and the number of colours. Keep one
representative per prefix. Discard at most L that overrun the
strip, thin greedily from the left to separation ≥L (losing
a factor at most L), and pigeonhole by colour, next L letters
and first G bits. We can retain more than 2^{2Bd} different
H-bit strings. Their binary prefix tree has a path with at
least 2Bd branching levels, all ≥G. At each branch take a
witness on the opposite branch from that path. Keep the more
numerous side of x in physical order, then greedily keep heights
at least d apart. This gives B. For fixed H and L only finitely
many pairs of an H-bit prefix and a word exist, so all those
seen sufficiently late recur arbitrarily far. Crossing through
equal letters also transfers all splits to the same internal
offset. □

### Rank consequence

Use [the two-return rank theorem](../omission-markers/NOTE.md).
Mixed words have rank at least zero. An interval has rank at
least r+1 if it contains two pairs of equal factors of rank
at least r with independent return vectors over the binary field.
We use the equivalent return coordinates
(v−u,P(v)−P(u)) modulo two between cuts u and v.
Rank passes to larger intervals.

Assume K omits a smooth word and has infinitely many columns.
Let m be the eventual maximum word rank in a tail of K and q
the largest r such that for some A,n, rank K(u,v]≥r whenever
u≥A and v−u≥n. These exist by the rank cap and absence of triples.

Then q<m. More precisely, fix any desired lower length and any
B. For every sufficiently late strip there are B disjoint pairs
of consecutive expansion levels in a bounded range such that

1. each two-strip union at those levels has rank at least q+1,
2. in one of those two strips a pair of disjoint equal words at
   least as long as requested has rank below m (the rank here
   is of the two equal words, not of the containing strip).

The low words on the reference side all descend from one common
source. The low member is always the first level or always the
second, chosen uniformly for the tail.

Indeed apply the split assertion with G≥1, d≥2 and L also large
enough for q. Ordinary expansion gives equal copies through
level t_i, since equality of the previous start parities
determines the same run colours. Both copies at level k lie
in (P^k(a),P^{k+1}(a)] and have length at least L. At levels
t_i−1 and t_i their respective return vectors are (0,1)
and (1,*), independent. This proves 1. All returns of rank-m
words in the fixed tail lie in one common line, else some
interval there has rank ≥m+1. This excludes either (0,1)
or all (1,*) for such words, proving 2 and q<m. □

The two-level observation is the two-consecutive-level rank argument.
Here both pairs occur in two specified consecutive strips with a
bounded delay from every sufficiently late strip. This neither
propagates the higher rank to the next split nor bounds the delay
independently of L.

## Ordered copies and full binary trees

This strengthens [Disjoint copies and rank in two strips](#disjoint-copies-and-rank-in-two-strips) from a path of splits to
a full binary tree. No assumption on a limiting frequency, omission
or any count of factors is required.

Use K beginning 122112, P its prefix sum and C(x) the parities
of P^i(x) from i=0. Assume infinitely many different full columns.

**Claim.** Fix L,B≥1, G≥0 and a finite number of colours. For
some H, in every sufficiently late (a,P(a)] one can choose
disjoint copies of a common length-L word, all of the same colour,
whose starting columns realize a full binary tree of depth B
between bits G and H−1. Colours can be assigned to starts arbitrarily
and separately in each strip. The tree may skip bits, and the split
positions need not coincide across a level. Each internal node
uses two different next bits after a common prefix, and each of its
children supports a full tree one level shorter.

In particular choose the **earliest** leaf. It has B different
finite split heights with **strictly later** occurrences inside
the same strip. One can require any fixed number of later witnesses
per height by taking a deeper tree and using its first B
branching levels. One can also require fixed spacing between
the chosen heights by thinning a longer path. This strengthens
the two-strip rank conclusion in the preceding section to ordered witnesses.
It does not give positive density or prescribed split positions.

### A graph of columns

Use the binary-ray space, with closeness meaning agreement through
many initial bits. Join two points of a compact set F when one
is obtained from the other by a crossing T_1 or T_2, as in
the crossing rule above. Allow the inverses as well. These four
maps preserve first disagreement depths. Only edges whose two
endpoints belong to F are used. Write F′ for the accumulation
points and F^{(r)} for r successive applications of this operation.

**Trapping fact.** If A is a finite connected component in F,
any finite crossing paths uniformly approaching F and visiting
arbitrarily close to one member of A must, along that sequence,
approach A uniformly. Here uniform approach means every vertex
is close to some member of the indicated set.

Indeed, take b large enough that for each z in A and each of the
four maps T with Tz outside F, the cylinder of b bits about Tz
misses F. Such a b exists by compactness and finiteness of A.
If a vertex agrees with z through h≥b bits and its neighbour
has a b-bit match in F, the move T to that neighbour must have
Tz in F, hence in A. And the neighbour agrees with Tz through h
bits. Proceed in both directions from the visited vertex without
losing any bits.

**Graph lemma.** If F^{(r)} is empty for some finite r, all graph
components in F are finite. Induct on r, with finite F immediate.
An infinite component has an infinite simple path since the degree
is finite (take a ray of the tree of finite simple paths). Its
compact set of subsequential limits A lies in F′ since the
vertices are distinct. All components of A are finite by induction
since its derivative order is smaller. The path tends uniformly
on tails to A by compactness. Choose a limit point and its finite
component in A. The trapping argument, started arbitrarily far out
at visits arbitrarily close to that point, forces the path into
arbitrarily small neighbourhoods of this one finite component.

For explicitness, start at one sufficiently late visit with at
least the b bits in the trapping proof (applied in A). Follow
that label forwards in the finite component. The first discrepancy
with the path stays constant. Take b also separating the distinct
labels of the component. Since distance to the component tends to
zero, this discrepancy must be infinite. An infinite simple path
in the finite component is impossible. □

### From a failed tree to a finite component

Suppose failures occur for H→∞ on strips going to infinity.
For each strip take the finite set of columns of **all** its cuts,
including the two endpoints. Pass to a subsequence with compact
limit F, by stabilizing the sets of prefixes at each fixed depth.
Thus all points on the strips approach F uniformly, and each
point of F is approached on every sufficiently late strip to
any fixed precision.

Partition the eligible cuts by colour, next L letters, first G
bits and residue of the cut modulo L. Within one part distinct
starts have disjoint words. There are at most L further end cuts
without enough room. Stabilize the prefix sets for each part
and the end cuts as well, allowing empty parts. F is the finite
union of the resulting compact sets.

If one part's limit E has nonempty E^{(B)}, then it realizes
a full depth-B tree. Indeed a point in E^{(B)} has two distinct
points of E^{(B−1)} in any of its prefix neighbourhoods. Separate
these by disjoint deeper cylinders at their first disagreement
and continue inside each cylinder. At depth zero one point
suffices. All splits are at bits ≥G. This finite pattern would
occur on the strips eventually by stabilization, a contradiction.
The end-cut limit has at most L points. Taking accumulation
points commutes with finite union, so F^{(B)} is empty.

Choose any point of F. Its component is finite by the graph lemma.
The strips are crossing paths by the actual column equation.
The trapping fact forces the entire limiting set into that finite
component. This makes F finite, which contradicts the strip
criterion above, since at any fixed depth, eventually the strips
have at most |F| prefixes. □
