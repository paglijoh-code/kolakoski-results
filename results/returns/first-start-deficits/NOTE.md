# Near-complete repeats measured at the earlier cut

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** Under omission and finitely many minimal systems, starts of near-complete repeats with unequal histories have density zero. Independently, if sublinear deficits occur but deficits at most twelve eventually disappear, some fixed triple of sites has arbitrarily small relative expansion length.

**Status.** The two implications were checked directly. The last corollary uses the eight-bit separation table from the second-start note.

**Disclosure.** These results were discovered with AI research tools, directed by the author. The component proofs received independent AI review. The public text consolidates those arguments and their cited inputs.

---

## Setup

K=122112… lists its run lengths. A cut x follows x letters, and K(x,z] consists of sites x+1 through z. The hull X_K consists of the two-sided sequences whose finite words occur arbitrarily late in K. A minimal subsystem is a nonempty closed shift-invariant subset with no smaller such subset. A smooth word admits repeated run-length reading over 1 and 2 after trimming incomplete end runs. We use the [crossing rule for parity histories](../marked-endpoints/NOTE.md#an-interior-test). The two results below have separate assumptions.

## Where a long repeat with unequal histories can start and end

Assume K omits a smooth word and X_K has finitely many minimal
subsystems. Let p be a common period of their permutation by
run-length reading D. Write A⁺ for the unique minimal system
mapping to A under D. Say A is exchange-closed if switching the
letters preserves it. Use A^{+u} for u forward steps.

Use cuts, P the prefix sum, N_j=P^j(2) and I_j=[N_j,N_{j+1})
**as a set of cuts**. A split at t between cuts x and y means
their columns of iterated prefix-sum parities first differ at bit t,
from zero. We consider a repeated word K(x,x+n] at y>x having
such a finite split. An exact full column tie is excluded.

### A bound determined by markers, independent of n

Use [Finitely many subsystems (FS), Lemma 1.1 and Remark 1.2](../../structure/finitely-many-subsystems/NOTE.md).
Take a fixed L large enough that every length-L word from a minimal
system identifies that system, and the stay lemma applies beyond
a fixed cut. Call each such occurrence an A-marker for its system
A. Some G≥L works so every G-letter interval contains a whole marker.

For a residue u modulo p, an A-marker is eligible when A^{+(u+1)}
is exchange-closed. Write f_j(u) for the **first cut** in I_j
starting an eligible marker. Use N_{j+1} if none exists, and do
allow a marker to overrun the end of I_j.

**Claim.** For all sufficiently late rows, every repeat as above
with x in I_j, n≥G and split t congruent to u satisfies

    f_j(u)−G ≤ x,                 x+n < P(f_j(u))+L+2G.

Moreover f_{j+1}(u−1)≤P(f_j(u)). Thus at fixed j+u modulo p
the first eligible cut can move to the left of its image but not
to the right.

**Proof.** Every marker wholly in the repeated interval is eligible.
Indeed a split transfers through any equal initial segment by the
crossing permutations. Expand the two marker copies t times. They
agree, and at the next expansion the outputs are complementary.
The earlier occurrence stays in the successive components by FS.
If its (t+1)-st component were not exchange-closed, its exchange
would contain a fixed forbidden word of X_K in every sufficiently
long window. By the same uniform choice of L as in FS this is
impossible at the late second occurrence in K. The argument uses
only the marker inside the compared word, not the entire strip.

The first G sites therefore give an eligible start ≤x+G, or it is
beyond the row end and the sentinel also gives the bound.

If f=f_j(u) is a true marker, the first L sites after P(f)
are in A⁺ by the stay lemma. This new marker is ineligible for
u, because two successive components cannot both be exchange-closed
under omission (the no-consecutive-free-steps consequence of
[Omission markers, Theorem C(c)](../../structure/omission-markers/NOTE.md), as applied in FS §2.2).
Since P(f)≥N_{j+1}>x, the repeated interval must end before
P(f)+L. The new marker is eligible for u−1, proving the inequality
for f_{j+1}.

If f is the sentinel, the inequality for f_{j+1} is automatic.
Take a marker in the first G sites as above. Its start z is
at most f+G. Its own image gives an ineligible marker after P(z)
which is strictly after x (indeed z≥f here). Hence
x+n<P(z)+L≤P(f)+2G+L. □

### A sparsity consequence for any sublinear deficit

For any b≥0 consider starts x in I_j where one of the indicated
unequal-history repeats satisfies

    n ≥ P(x)−x−b,    n≥G.

They lie in the union, over at most p choices of u, of the intervals

    [f_j(u)−G, f_j(u)+b+L+2G].

Indeed P(x)≤P(f_j(u))+L+2G+b and P increases by at least one
per step.

Consequently for any fixed nonnegative function b(x)=o(x), the
cuts with an unequal-history repeat of length at least
P(x)−x−b(x) have upper natural density zero. For large x the
requested length exceeds G. For any ε>0 use b=εN_{j+1} in
each sufficiently late row. These O(εN_{j+1}+1) counts sum up
to O(εX+log X) beyond the fixed threshold through X, since
N_{j+1}≤2N_j and N_{j+1}≥N_j+floor(N_j/3). Let ε tend to zero.

The conclusion locates possible repeats using the first eligible
markers. It gives no example of a repeat at these starts.

## A near-complete repeat either comes from an early seed or loses a fixed block

K starts 122112 and reads its own run lengths. P sums through
a cut, λ=P−1, ρ=P+1, N_h=P^h(2). Two starts have unequal
histories if their sequences of parities of iterates of P,
starting with the cut itself, differ at some finite digit.

Call K(x,z] a repeat here if it has a **later** copy with unequal
starting history. Its deficit is P(x)−z. No hypothesis of
omission, a limiting mean or finiteness of minimal systems is used
in the main implication.

**Claim.** Suppose repeats at x→∞ have deficit o(x), but no
repeats at arbitrarily large x have deficit ≤12. Then for a
fixed u≥3, on a subsequence of heights h→∞,

    [P^h(u+3) − P^h(u)] / N_h → 0.                       (1)

In fact a finite set of candidate triples suffices, independent
of the sequence of repeats. The proof below does not need to
decide which small seeds have bounded gaps.

Thus if every fixed triple after cut 3 or later has positive
lower normalized length, and the bounded-deficit alternative is
absent, **all** sufficiently late repeats have length at most

    P(x)−x−δx

for some δ>0. This is an additional growth premise, not proved
for K here. Within the premise a failure of the uniform margin
gives a sequence as in the claim, since eventually deficits
exceed 12.

### Putting a finite list inside the terminal gap

By [the paired reduction](../second-start/NOTE.md#inputs-and-decoding) reduce the repeated word to
a seed (a,b] of width zero or one in t steps. The earlier cut x
satisfies x≤P^t(a), so for large x we have a≥2. The two copies
of the seed have a finite first disagreement at a height ≥t.
Indeed each step recovers the first bit by the change at the
first pad. The old comparison survives through that equal pad
by a prefix permutation in both directions. The finite first
disagreement therefore gains one, not just a lower bound.
We have t→∞ by the at-most-doubling plus two length bound.
Also

    λ^t(a) ≤ x,                   z ≤ ρ^t(b).            (2)

A fixed seed at a=2 along a subsequence would give unbounded
finite splits at cut 3 by applying P. Starting at cut 3, the
empty word pads to (λ^i(3),ρ^i(3)]. For i≥1 its start tends
to infinity and its end reaches at least P(λ^i(3)) (initially
6=P(4), with the inequality then preserved by padding).
A finite split of height at least i gives a later copy with
unequal history after i paddings. This contradicts the exclusion
of bounded deficits. Thus discard a=2.

If a≥60, enlarge (2) backwards **for containment only** while
a≥λ(60). Choose c with λ(c)≤a<λ(c+1). Replace the seed by
(c,c+1] and increase t by one. This works since b≤a+1≤λ(c+1)
and hence the old interval lies in the new padded one. Stop at
60≤a<λ(60). The left cut decreases strictly. No supply or split
is inferred for an enlarged seed. Its initial gap λ(a)−b is at
least floor(a/3)−2≥18.

For all other seeds 3≤a<60 retain the actual split. For any
seed in the finite list put

    X_i=ρ^i(b),   Y_i=λ^{i+1}(a),   g_i=Y_i−X_i.

Choose the first s with g_s≥12 if it exists. Such s exists
at once for the large-cut list. A smaller seed for which no s
exists cannot occur infinitely often in the reduction: that
would give arbitrarily high finite splits at the same seed.
Padding i times from a split at height at least i then yields
a repeat after λ^i(a) with deficit g_i+1≤12. These starting
cuts tend to infinity.

Thus on a subsequence fix the possibly enlarged seed and s,
with t→∞. Take u=X_s+3. Both margins of (u,u+3] in (X_s,Y_s]
are at least three. Three letters sum to at least four, so
these margins remain at least three on iterating P on the two
inner cuts and ρ,λ respectively on the outer ones. At h=t−s
we get

    P^h(u+3)−P^h(u) ≤ Y_t−X_t ≤ λ(x)−z = o(x).

Finally x≤z≤ρ^h(X_s)≤P^h(X_s+3)≤2^k N_h for a fixed k with
N_k≥X_s+3. This proves (1). The finite list uses at most one
triple per remaining seed. □

### Separating the inputs

* For example the open local comparison (CR_K) implies the
  positive lower lengths here by [FS Lemma 4.2](../../structure/finitely-many-subsystems/NOTE.md).
  Expand the fixed triple a fixed number d of steps until it
  lies wholly beyond the lemma's threshold. It contains a site
  with letter 2. Choose a fixed late row (N_j,N_{j+1}] also
  beyond the threshold. At depth h−d the total of this row's
  descendant lengths is at least floor(N_{j+h−d}/3), which
  dominates a constant times N_h. The lemma bounds each of its
  finitely many lengths by a fixed multiple of the chosen site's
  length. This precludes (1).
* No uniform comparison between moving neighbouring sites is
  needed for the main implication. It is the loss of a particular
  fixed triple, rather than the loss of a tile selected anew at
  each terminal height, that is forced.

### Second-start corollary with explicit finite list

Use the **separate finite input** of
[the eight-bit certificate](../second-start/NOTE.md#inputs-and-decoding)
that cuts 0 through 40 have distinct eight-bit columns, with
P^7(40)=690. The simultaneous descent there shows that if the same
word occurs after x<y with y>690 then the reduced **later**
seed has a≥41. No unequal-history assumption is needed here.

Apply (2) at y instead and enlarge backwards whenever a≥λ(41).
The final cut c lies in [41,λ(41)) and we may enlarge the seed
to (c,c+1]. Its initial gap is at least floor(41/3)−2≥11.
There is no small-seed case. With h the total number of actual
and artificial steps and u=c+4, the identical three-guard proof
gives, for the common length n,

    P(y)−y−n ≥ 1 + P^h(u+3)−P^h(u),    y ≤ P^h(u).

Here h→∞ as y→∞, since u belongs to the fixed finite list
45≤u≤λ(41)+3. Thus if the later-start deficit divided by y can
tend to zero, (1) holds for one of these explicit u. Positive
lower normalized lengths for just these triples give a uniform
linear second-start deficit for **all** sufficiently late y.
This last input remains open. The [second-start theorem](../second-start/NOTE.md) already gives an unconditional linear deficit of at least 0.02y for large y using additional square and prefix estimates. The corollary here isolates a finite list using only the separation test and descent.
