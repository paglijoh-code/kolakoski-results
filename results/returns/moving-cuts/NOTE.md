# Synchronizing words and isolated returns at moving cuts

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** At each step a cut moves to its prefix sum or a neighbour. A synchronizing word in each spatial minimal subsystem gives arbitrarily late copies of every sufficiently late window at every finite precision. A separate test for an isolated parity sequence fixed by a nonempty sequence of steps forces identical full histories at all late cuts with one specified prefix.

**Status.** The criteria are proved. Whether their hypotheses hold for K remains open.

**Disclosure.** Developed with AI research tools directed by the author. The component proofs received independent hand review.

K=122112… lists its own run lengths. Write P(x) for the sum
through x and C(x) for the bits of parity of x,P(x),P²(x),… .
A cut x is after site x. Its window consists of sites x−5
through x+6. Paths from x≥6 take steps x ↦ P(x)+d with
d∈{−1,0,1}. A code of length h records h triples, each giving
the parity and window at the current cut and the step d taken
from it. Let L consist of the finite codes realized at
arbitrarily late starting cuts in K, including the empty code.
A nonempty v∈L is **synchronizing** if uv,vw∈L imply uvw∈L
for all finite u,w.

Form the spatial hull X of limits about cuts going to infinity
of the sequence of labels (K_{x+1},C(x)). Each limit is indexed
by all integers, with the chosen cut at coordinate 0. Convergence
means agreement eventually on every finite set of sites to every
finite history precision. X is compact and shift invariant by the
diagonal argument. A spatial minimal subsystem is a nonempty
closed shift invariant subset with no smaller such subset. A
path at a coordinate of a limit row uses the step rule below.

**Claim.** Suppose each spatial minimal subsystem of X contains
a row with a coordinate from which some synchronizing code of L
can be read. Then there is A such that for **every** a≥A and every
h≥1 arbitrarily late actual cuts in K have the window at a and
the first h bits of C(a).

In particular, if no such A exists, there is a spatial minimal
subsystem where every code from every coordinate avoids all
synchronizing words of L, including as internal subwords.

## Reading in the hull

Crossing the next letter e in K changes C(x) by the map

    T_e(bs) = (1−b) T_(1+b)^e(s).

Indeed the first parity changes and the cut at P(x) crosses e
letters all equal to 1+b, the colour of run x+1. The formula
defines permutations by induction on finite precision starting
with the empty string. At P(x) the history is s, the tail after
the first bit b. The letter just before that boundary is 2−b.
Thus the three step choices give histories

    T_(2−b)^−1(s),   s,   T_(1+b)(s)

in increasing order of d. This also gives a continuous rule
on the history at a limit coordinate. Expand letters on each
side as alternating runs of the indicated lengths, starting
the first run on the right in colour 1+b. Move the mark by d
from this boundary and use the indicated history. Iterate this
operation on the row of letters and the one marked history.
It agrees with actual paths in K, including across the marked
boundary. Every finite code uses only finitely many nearby
letters and history bits. At a single step m letters on either
side of the next cut need at most m+1 on either side now.
Consequently reading a specified finite code for its prescribed
steps is an open and closed test on X, and every code read
there belongs to L. The same finite test works at all actual
cuts with enough room on the left.

## Getting to a useful code

By the hypothesis every row in X has some coordinate with a
synchronizing code. Otherwise its spatial orbit closure would
avoid all such starts by openness, yet contain a minimal
subsystem by compactness and the nested intersection property.
A finite collection of the open tests therefore covers X.
There are constants B≥0 and M≥1 such that within distance B
of 0 one can read a synchronizing code of length at most M.
The same holds at every sufficiently late cut in K. A sequence
of exceptions going to infinity would have a limit missing all
the finitely many tests.

From all cuts in [l,r], the set reached by one step is exactly
[P(l)−1,P(r)+1] in integers. Consecutive centres are at most
two apart. Its diameter is at least r−l+2. Also P(l)−1≥l for
l≥6. Hence from any sufficiently late cut one can reach a
synchronizing start in exactly B steps, using a midpoint of the
reachable interval to apply the distance bound.

## Keeping the initial cut

Take A large enough for these tests and also so every code of
length at most 2M+B starting at a cut at least A is in L. This
is possible since among finitely many codes of bounded length
those outside L each have only finitely many starting cuts.

Start at a≥A. Take B steps to a useful start, follow the
synchronizing code there, and repeat indefinitely in actual K.
Write the resulting code as

    u₀ v₁ u₁ v₂ u₂ v₃ …

where the u's have length B and the v's are synchronizing of
length at most M. The initial u₀ v₁ and every vᵢ uᵢ vᵢ₊₁ belong
to L. Joining at vᵢ gives by induction every prefix ending at
a v in L. All shorter prefixes belong too, by restriction.

A code of length h determines the first h history bits at its
start. Begin with the last recorded parity. At each previous
step undo the displayed permutation for d at the available
precision, then prepend b. Thus every late realization of the
length-h prefix matches those h bits and its initial window.
This proves the assertion with the same A for all h.

Finally L is closed under subwords since paths from late cuts
stay late. Any word of L containing a synchronizing word is
itself synchronizing, by applying the definition at the inner
word. Hence a subsystem lacking all synchronizing starts has
the asserted avoidance along entire paths. □

## Exact returns from an isolated parity sequence

The preceding test gives copies through each finite precision at every late cut. The following alternative test uses only histories and gives an exact return in one class. No synchronization assumption is made. Write C_n(x) for the first n bits of C(x). A word w of steps acts in the listed order. Denote the step word’s
action on cuts by Q_w. Write L_n for the set of length-n bit
strings that occur as C_n(x) for arbitrarily large x. Write Y
for the closed set of rays with every prefix in these lists.
A cylinder [u] means the rays beginning with u.

Here are the corresponding actions on bit strings. Starting
with the empty string fixed, use

    T_e(bs)=(1−b) T_(1+b)^e(s),     e=1,2.

These are permutations at each finite length by induction,
compatible with taking prefixes. They give the change of
history on crossing a site of value e, since this crosses
e sites of colour 1+b at the next level. After dropping
the leading bit b use

    g_{−1}(bs)=T_(2−b)^−1(s),   g_0(bs)=s,   g_1(bs)=T_(1+b)(s).

Indeed the letters on either side of cut P(x) have colours
2−b and 1+b respectively. Thus g_w, composition in reading
order, sends C(x) to C(Q_w(x)) for x≥3. It consumes |w| bits
on finite strings. If two inputs agree for exactly j≥|w|
bits the outputs agree for exactly j−|w| bits, by the
permutation property at each step.

**Claim.** The following are equivalent.

1. Some finite union E of cylinders meets Y in exactly M
   rays, 1≤M<∞. There is a fixed B such that actual paths
   of B steps from arbitrarily late cuts have at least M+1
   visits to E, including time zero if applicable. Repeated
   visits count at distinct times, using the current cut's
   history.
2. Some isolated point t of Y has g_w(t)=t for a nonempty w.
3. For some k,p≥1 and u∈L_k there is just one extension
   v∈L_{k+p} of u, and for some step word w of length p,
   g_w(v)=u.
4. For some k≥1 and u∈L_k, all sufficiently late cuts
   starting with history prefix u have the identical whole
   history. One such late cut and its image under a nonempty
   step word w both have that history, where the cut can
   be chosen arbitrarily late.

In 3, **every** sufficiently late actual cut with prefix u
has the same whole history as all its successive images by w.
There are arbitrarily late exact copies of that one actual
cut's history. No hypothesis is asserted to hold in K.

### Proof

Y consists precisely of the limits of histories along cuts
tending to infinity. One direction follows by restriction,
the other by taking ever longer prefixes at increasing cuts.
Every prefix in L_n extends to an element of Y by compactness.
All three steps strictly increase cuts x≥3 since at least two
twos occur through x. It follows by continuity that g_d(Y)⊆Y.

Assume 1. Fix a common step word and M+1 common visit times
by taking a subsequence, then a limit of the initial histories.
The limit path is in Y at all times and still has those visits
because E is closed. Two visits have the same ray t. The step
word between them fixes t. Since E is open and its intersection
with Y is finite, t is isolated in Y. This gives 2.

Given 2, take a prefix u of t of length k≥1 isolating it in Y.
Set p=|w|. The unique extension in 3 is the prefix of t of
length k+p, using extendibility in Y. Its image under w is u.

Assume 3. Choose A≥3 beyond the last occurrence of every
length-(k+p) string with only finitely many occurrences.
For any x≥A with C_k(x)=u we have C_{k+p}(x)=v, so that
C_k(Q_w(x))=u. This repeats indefinitely since cuts increase.
If two such x had histories differing first after j common
bits, choose a pair minimizing the finite j. We have j≥k+p.
Their two images are another such pair, with just j−p common
bits. This is impossible. Thus all these cuts have one whole
history, proving 4 and the additional assertion.

Finally in 4 all limits with prefix u coincide, since all
sufficiently late cuts with that prefix agree forever. Take
E=[u], M=1 and the two visits at times zero and |w|.
The step word is fixed as in 4. In fact once the common
history maps to itself, the same word works at every late
cut of the class. This gives 1. □
