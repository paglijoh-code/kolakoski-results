# Where prescribed split heights occur in successive rows

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** With infinitely many parity histories and finitely many minimal subsystems, a bounded number of successive strips realizes each prescribed split height. For a fixed cycle satisfying the exclusion at locked steps, offsets determine the contributing phases in every sufficiently late row. Each permitted branch has polynomially many disjoint copies.

**Status.** Both conditional arguments were checked directly. The first needs both global hypotheses. The second uses only the stated cycle hypothesis.

**Disclosure.** These results were discovered with AI research tools, directed by the author. The component proofs received independent AI review. The public text consolidates those arguments and their cited inputs.

---

## A common language and periodic split heights in actual strips

Let K start 122112 and read its own run lengths. P sums through
a cut, C(x) is the list of parities of the iterates of P starting
at x, and a strip [a,P(a)) lists the cuts before the corresponding
letters. Let X_K be the two-sided shift space of words of K and D
the operation of reading run lengths from a run boundary.

**Hypotheses.** There are infinitely many different C(x) and a
finite number m of minimal subsystems of X_K. These are not known
for K. No particular cut is assumed to recur.

Use the permutation of minimal systems by D. Write a cycle in the
expanding direction as A_i, with D A_{i+1}=A_i, indices modulo p.
Call i free if A_{i+1} is invariant under letter exchange.

### Statement

Fix L,h,r≥1 and J≥0. For every sufficiently large a one can choose
a cycle and initial phase, written A_0,…,A_{p−1}, with at least one
free step. The following holds **simultaneously** for 0≤j≤J.

In the strip [P^j(a),P^{j+1}(a)) take any word W of length L
in A_j. There are copies of W inside this strip whose starting
columns realize a binary tree with the prescribed split levels

    {t : 0≤t<h and j+t is free modulo p}.

At each of these levels both bits occur over **every** chosen
branch so far. At a level not listed, keep one bit per branch.
The first h bits at a leaf have at least r occurrences. The copies
can be taken disjoint and in any prescribed order of the leaves,
including repeated requests up to r per leaf. All words in A_j
of length L can be accommodated in the same strip.

Thus with J=m−1, any prescribed t<h occurs for all the words of
one component within those m strips. The bound m on the number
of strips is independent of h,L,r. If exactly one cycle has any free
step, one may fix that cycle in advance. Each of its phases
appears in every sufficiently late group of m strips. A word at
a specified phase gets that phase's prescribed levels.

The cycle and starting phase need not be independent of a.
This does not give a split at t for a specified word of an
unrelated phase or a split against C(3).

### Inputs on minimal systems

Use the standard two-colour extension, as in
[Omission markers, §3](../omission-markers/NOTE.md)
and [Balanced hull, §1](../balanced-hull/NOTE.md).
For clarity, over a minimal row system the run-start expansion
is the product of the row and a two-point colour toggled by shift.
Each point of this product is minimal. Indeed a minimal subset
projects onto the base, and together with its colour swap covers
the product. Including the positions inside runs preserves
minimality by the bounded return time to run starts.

Reading runs sends a minimal system to a minimal one. Every minimal
system in X_K has a minimal lift in X_K: expand longer and longer
central words at actual occurrences in K, extract a colour and
take a limit. Here exact self-reading gives the lift in X_K.
Finiteness therefore makes D a permutation. In particular every
lift of a point of A_i that lies in X_K belongs to A_{i+1}.
At a free step both colours of every point are available there.

### Limits of the actual strips

Suppose the assertion fails along a tending to infinity. At each
cut record the two-sided window about that cut with the full
column at each cut. Missing letters to the left of the origin
can be filled arbitrarily, since the cuts considered tend to
infinity. Take the compact limit Q of the sets of these records
in [a,P(a)), passing to a subsequence. Equivalently stabilize
all finite sets of bounded windows with bounded mark precision.
Every point of Q is approximated along this subsequence.

There are infinitely many different central columns in Q.
Otherwise eventually each fixed depth has at most their number
of prefixes, contrary to the [strip criterion](../late-strip-splits/NOTE.md#disjoint-copies-and-rank-in-two-strips) with one extra
prefix allowed for the right endpoint.

Retain those points of Q every neighbourhood of which contains
points of Q with infinitely many different central columns.
This gives a nonempty compact set by a finite subcover argument.
It is invariant under horizontal shift in both directions. To
see this, arrange also convergence of each endpoint record.
The right shift of any point of Q other than the limiting record
of the last cut belongs to Q, and analogously on the left.
In each neighbourhood of a retained point choose infinitely
many different central columns, discarding the possible endpoint
record and fixing the crossed letter on an infinite subset.
Crossing that letter is injective on full columns in either
direction. This proves invariance by shrinking neighbourhoods.

Take a minimal marked subsystem M_0 of the retained set. Its
ordinary projection is a minimal system A_0. Use the actual
expansion on marked rows. At a cut with next letter e and column c,
emit e letters of colour 1+c_0. The first cut has column S c
where S deletes the first bit. The second, if present, has
column T_{1+c_0} S c by crossing. Here T_e crosses letter e by flipping the first bit i and crossing 1+i exactly e times on the remaining bits. The run rule gives this recursion, which is invertible at each precision by induction. Anchor the expansion of a
point at the start of its first run.

Let M_i be the marked system after i expansions, including all
offsets within the images. Each M_i is minimal since moving to
the next run simulates the previous shift and all runs have length
one or two. Its ordinary projection is A_i. All its points are
limits in the i-th actual strips. Indeed the child intervals of
the source cuts cover exactly the next strip. Expansion is
continuous on each fixed window and precision. This also shows
that every fixed number of expansions of a point of Q projects
into X_K, even if that point is not in M_0.

### There is a free step

Take a marked point z of M_0. In Q choose points agreeing with z
on ordinary windows of radius n and at least n central bits, with
different full central columns. This is possible by retention.
Let s_n≥n be the finite first difference. After s_n expansions
anchored at the central boundary, both ordinary windows still
agree to radius at least n. Indeed equal start parities give the
same colours also to the left, and no expansion shortens either
side. The next expansion has opposite colours on the two sides
of the comparison.

Pass to a fixed residue i of s_n modulo p and take a limit of
the common windows. The first row lies in A_i before this extra
expansion. Both complementary lifts of the limiting row lie
in X_K by the preceding paragraph and compactness. By uniqueness
of the next minimal system, both belong to A_{i+1}. The latter
therefore intersects its exchange and, by minimality, equals it.
This gives the required free step.

### Recovering the tree within a single marked system

Fix a point of A_j containing W at its origin. At a free step
choose either expansion colour, and at each other step choose a
colour giving the next component. Continue for h steps. For
each branch the final ordinary row belongs to A_{j+h}, with the
origin at the boundary selected by the chain of anchored lifts.

Take a marked preimage of this final row in M_{j+h}. It decodes
through h steps to a point in M_j with the original word and
exactly the chosen first h column bits. Indeed the first letters
of the chosen runs give these bits in succession. Run boundaries
are visible by the change at the origin at each step, so a
representation using a noninitial child there is impossible.
The marked expansion deletes one column bit at a run start.
This proves simultaneous availability of all branch choices
inside M_j.

Finally each required finite pattern of letters and bits occurs
with bounded gaps in every point of M_j by minimality. The request can be met on either side of any centre
with the same uniform finite length bound. A sufficiently good
approximation to that centre has room on at least one side of
the strip, whose length tends to infinity. There are only
finitely many j and requests. This contradicts failure. □

## Prescribed split heights and their exact row phases

K starts 122112. P sums through a cut, C(x) reads the parities of
P^t(x) from t=0. Write N_j=P^j(2) and I_j=(N_j,N_{j+1}].
D reads the run lengths of a two-sided word from a run start,
and the exchange C on words interchanges 1 and 2.

Fix a cycle of minimal subsystems of X_K, indexed modulo p with
D A_{i+1}=A_i. Step i is free if C A_{i+1}=A_{i+1}. At each
other step assume C A_{i+1} is not contained in X_K.
When the family of all minimal subsystems is finite this holds
on every cycle by the permutation argument above.
No assumption about the other components is otherwise needed.

### A finite set of offsets

There is a fixed L≥3 separating the languages of the phases
at length L, and a nonempty set E of offsets modulo p, with
the following properties. Choose any fixed word length l≥L,
mark precision h and α with 0<α<log(4/3)/log 2.

1. At every sufficiently late row I_j the phases contributing
   l-words wholly in that row are **exactly** A_{j+e}, e in E.
   For each contributing phase every l-word in it occurs there
   with its whole legal tree through h bits. Each leaf gets
   at least N_j^α disjoint occurrences.
2. For x sufficiently large, N_j≤x<N_{j+1}, the strip (x,P(x)]
   has the same abundance (at least x^α per leaf), for at least
   one of A_{j+e} and A_{j+1+e} for each e in E. There is no
   claim of both choices in every strip.
3. For any length-l word of A_i, each legal prefix of length t<h branches exactly when i+t is free. For any two occurrences of that word starting at sufficiently late cuts, even outside the tested strip, if their columns first differ at a finite t≥0 then i+t is free. The cut threshold is independent of t.

The leaf counts allow disjoint copies across a fixed finite menu
of words, leaves and phases. In particular the earliest selected
copy of each word has strictly later witnesses to every indicated
split height. Any fixed number of cycles can be treated together.
This is conditional on the indicated cycles. No assertion about
an actual tie or a split at cut 3 is made.

### The stay and the tree

Use [Finitely many subsystems, Lemma 1.1 and §5](../finitely-many-subsystems/NOTE.md)
(original stay argument in Omission markers, Lemma 4.7). At a locked step the
exchanged next minimal system has a forbidden word of X_K. This
word occurs only finitely often in K. All sufficiently long factors
in that exchanged system contain it by minimality. Choose L large
enough for these finitely many tests and choose a late start
threshold s_0 beyond the exceptions. Distinct minimal systems have
bounded common word length by compactness, so increase L to
separate phases as well.

For each word W of A_i of length at least L, at least one of
its two alternating expansions occurs in A_{i+1}, since
D A_{i+1}=A_i. At a free step both occur, and at a locked step
the other belongs to the excluded exchanged language. Thus every
actual occurrence after a cut ≥s_0 follows a legal choice.
Repeat for the longer output, since P does not decrease cuts or
lengths. This proves the exclusion and describes the legal tree
whose bits choose expansion colours. It works for every two-sided
extension of W in A_i. At a locked step the choice is determined
already by W and at a free step either choice lifts that extension.

For precision h, take a two-sided extension of W and a legal
branch. Expand h times, retaining the two outer neighbours of
the final image of W. The resulting framed word belongs to
A_{i+h}. In an actual occurrence, its inner region consists of
complete runs. Their lengths recover the preceding image of W
and the first colour recovers its start parity. To ensure the
same decoding at each earlier level, start instead with h+1
letters on each side of W in the two-sided extension and expand
them as well. The outermost run on either side may be lost in
decoding, leaving the next shorter frame. More explicitly, the
expanded frame of r letters on one side has at least r runs,
and discarding the outermost loses at most one parent letter.
Thus the word after all h decodings contains W at an identified
offset, matching all h bits.

Consequently in any sufficiently long actual block V of A_i
starting after s_0, every branch of every prescribed l-word
occurs with bounded gaps, apart from bounded end losses. Indeed
its h-th image belongs to A_{i+h}. Every sufficiently long
subword of this image contains the framed target by minimality.
Equivalently apply this argument separately to each sufficiently
long subblock of V. The recovered word lies inside the subblock
because all h run boundaries come from that subblock's ordinary
image with the specified frames. Constants may depend on h,l and
the cycle, not on V. Partitioning V into slots of a fixed large
length and cycling through the finite menu gives linear counts.

### Placement

Define E to consist of offsets i−k from occurrences of length-L
words of A_i wholly in I_k at a cut ≥s_0. This is a definition
using actual occurrences, not an algorithm for finding E. It is
nonempty: take a word of length 2L in any one phase and a
sufficiently late occurrence in K. At most one row boundary can
intervene, since row lengths tend to infinity. At least L sites
therefore lie in a single row.

Fix one witness V_e per offset, at row k_e. Its ordinary image in
row j≥k_e lies in A_{j+e} by the stay. Its length after t steps
is at least 2+(4/3)^t, since width w grows by at least floor(w/3)
and w≥3 initially. In particular these lengths dominate
N_j^α by a factor tending to infinity since N_j≤2^{j+1}.
The preceding slot argument proves the lower bound in 1.
Taking a length-L subword proves the converse by definition of E.

Cut the row-j image of V_e at x, assigning sites ≤x to the left.
Use the right part if at least half survives there. Otherwise
expand the left part once. It lies after N_{j+1} and ends no
later than P(x), and is a subword of the next image of V_e.
In either case the length divided by x^α tends to infinity,
giving 2. If finitely many such intervals are used simultaneously,
one can allot disjoint slots: process the requests in any order,
each using O(x^α) sites in fixed-length slots. Only O(x^α)
slots of any other request can thereby be lost. The same
argument works in whole rows. □

### Scope

Under both infinitely many columns and finitely many minimal subsystems of X_K, the first theorem selects a cycle with a free step. In the second theorem the cycle is given and its locked steps satisfy the stated exclusion. Neither theorem aligns a prescribed phase at every x.
