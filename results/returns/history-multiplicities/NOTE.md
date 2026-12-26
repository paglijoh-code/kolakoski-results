# Counting visits to a complete parity history

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** If every complete history in the Kolakoski sequence occurs only finitely often, the visit counts in every tail have greatest common divisor one. A quantitative bound counts classes whose final visit has already taken place. A second test uses only histories with two different following letters. In particular, eventual multiplicities in any interval [q,2q] with integer q ≥ 2 are impossible.

**Status.** We do not know whether any complete history occurs infinitely often. These tests give no frequency estimate for positions and do not identify a return at cut 3.

**Disclosure.** Developed with AI research tools directed by the author. Independent reviewers checked the component proofs and their counting refinements. No numerical inputs are needed.

## The walk on histories

The Kolakoski sequence K starts 122112 and lists the lengths of its own runs. Cut x ≥ 0 follows x letters. Write P(x) for their sum and C(x) for the infinite binary column of parities of x, P(x), P²(x), and so on. Two cuts are in the same class if their entire columns agree.

For a column z write M(z) for its number of visits and wₜ(z) for the number followed by letter t. Unseen columns have count zero. Call z branching if both weights are positive. We use two different divisibility tests for any fixed integer d ≥ 2.

1. **Branching.** Suppose both weights at every branching column seen sufficiently late are divisible by d. Then either all columns are distinct or some column occurs infinitely often.
2. **Class sizes.** If every finite class seen at sufficiently late cuts has size divisible by d, then some column occurs infinitely often with a fixed following letter.

Crossing a letter t acts on a column by a bijection gₜ. Indeed the first bit b flips, and on the remaining bits we cross the letter 1+b exactly t times. This follows because the run after P(x) has length K_{x+1} and colour 1+(x mod 2). Induction gives compatible bijections at every finite depth, hence the claimed bijection on columns. Thus the edge (z,t) has fixed target gₜz, and the target and letter determine the source.

Call an edge active when its weight is nonzero modulo d, and a column active when it has an active exit. Write bz for prepending bit b to z. We prove both tests under the assumption that all classes are finite.

## Branching weights

Assume the branching hypothesis for a fixed integer d ≥ 2 and that all classes are finite. Take as exceptional the classes meeting an initial segment large enough for the rule to hold elsewhere, including cut 0. The set of classes seen through cut N is finite and has a last visit. The walk starts inside and ultimately stays outside. Its signed count across the boundary is 1. Every edge has a fixed target by crossing, so the count uses whole weights. There must be a weight nonzero modulo d crossing this boundary. Every fixed edge eventually lies inside, so there are infinitely many such edges.

At a nonexceptional source, a nonzero residue forces the other letter to be absent, even if a second positive weight could itself be zero modulo d. Thus the chosen weight equals the class size. The total incoming weight equals this size, so some incoming edge has nonzero residue. Its last traversal begins strictly earlier than the last traversal of the sole outgoing edge. The strict decrease ends the backward trace at an exceptional exit.

From each of these finitely many exits follow the unique continuation with nonzero residue while possible, stopping upon reaching another exception. These paths cover every edge with nonzero residue by the backward traces. If every path stopped or cycled, their union would be finite. Hence one traversed exit gives an infinite continuation of nonexceptional vertices, each having only one outgoing letter in the actual walk.

From the target of that exit onward, the walk must follow this continuation. A repeat anywhere of any vertex of the continuation, even before entry, forces identical right tails by determinism at each successive vertex. This would make K eventually periodic. Constant tails violate the run bound, and alternating tails force constant run lengths. Otherwise the number of cyclic changes in a least eventual period p gives a positive smaller eventual period in the run lengths, which are K. Thus each vertex in this tail is visited just once globally. Any equal pair x < y gives equal pairs at all iterates under P by deleting bits. Strict increase of P keeps the cuts distinct, and y ≥ 2 makes the larger cut escape into this tail. This excludes even pairs entirely before entry.

## Counting classes by last visit

For N ≥ 1 let S_N consist of active columns whose last visit is at most N. Let D_N consist of those members whose total M(z) is nonzero modulo d. Write M⁺ for the count restricted to positive cuts. We claim

    2 |D_N| ≥ |S_N| + 2.

We use the following identity for t=1+b, valid also at the beginning of K.

    wₜ(z) = M⁺((1−b)gₜz) + w₂(bz).

For t=1+b the last sites of runs are exactly the copies counted by M⁺((1−b)gₜz). In fact the ending cut is P(v), its column is gₜz and the parity of v is 1−b. Conversely each positive v of this column gives such a site, by inverse crossing. Every remaining site is first in a double, counted exactly once by w₂(bz) at its parent cut. Thus the stated identity holds even at the start.

Assume all classes are finite. Fix d and N, abbreviate the two cardinalities by S and D, and count pairs (z,t) with z in S_N and wₜ(z) nonzero modulo d. Each class in D_N supplies at least one pair. For every remaining active class both weights are nonzero modulo d since they sum to zero modulo d. The pair count is at least 2S−D. This uses no primality assumption.

For a counted pair every positive ending parent v satisfies P(v)−1 ≤ N. If v ≥ 2 then P(v) ≥ v+1. If v=1 the same required bound v ≤ N follows separately. The column of 0 occurs only there, since 1 has opposite parity and a repeat at v ≥ 2 would propagate under P forever. Therefore each ending term nonzero modulo d gives a class in D_N other than C(0). The leading bit recovers b and hence t, then inverse crossing recovers z. This accounts for at most D−1 pairs, because C(0) itself belongs to D_N.

Each remaining pair has w₂(bz) nonzero modulo d. Every visit u to bz gives a visit P(u) to z, even if the parent letter after u is 1. Hence u ≤ P(u) ≤ N, so bz belongs to S_N. The map to bz is injective and omits C(0), whose only next letter is 1. These pairs number at most S−1. Overlap between the two image sets causes no problem since the counted pairs were partitioned before bounding the two parts.

Consequently 2S−D ≤ (D−1)+(S−1), giving 2D ≥ S+2. At N=1 the two singleton classes C(0) and C(1) give equality. The all-ones column C(1) is unique by the same propagation argument.

The signed boundary count of one forces infinitely many active sources, since every fixed edge eventually has both ends inside and each source supplies at most two edges. The sets S_N exhaust the active sources by finiteness of classes, so the inequality forces infinitely many distinct classes with size nonzero modulo d. For every d this is equivalent to gcd one in every tail, since any finite family of finite classes has a last visit. Counting only copies within the tail would alter at most finitely many classes for each fixed deletion. No cut-frequency assertion follows from the displayed count.

This proves the second test. An infinite class has infinitely many visits with one fixed next letter by pigeonhole.

## A restriction on the range of sizes

Suppose every sufficiently late cut belongs to a class of size between q and 2q inclusive, for an integer q ≥ 2. This forces every class to be finite. We show that the assumption leads to a contradiction.

Let a late site after column z have letter t = 1+b. If it starts run u+1, then C(u) = bz. Every cut u′ with that column gives the edge at P(u′), since the run colour is fixed. If the site ends run v, then C(v) = (1−b)gₜz. Each positive v′ with that column gives the edge at P(v′)−1, by the fixed last colour and inverse crossing. Both maps are injective on their respective parent sets. A singleton run needs only one of the two counts. No disjointness of the two families is required.

Run indices tend to infinity, and the class containing 0 is finite, so eventually every counted ending parent is positive and the actual parent has class size at least q. Every late positive edge consequently weighs at least q. The cap 2q forces a late split to be q+q. Indeed every class meeting a fixed initial segment has a finite last visit, so eventually the lower bound applies to every exit at a branching column. The first test with d=q forces injectivity, contradicting the lower bound.

**Finite-precision consequence.** Suppose at every cut beyond one fixed threshold each finite prefix of its column matches at some other cut, which may depend on the precision. Suppose also that all sufficiently late classes have size at most four. Then some fixed cut z ≥ 3 has arbitrarily late matches at every precision. Otherwise at each such cut some precision leaves only finitely many matches. Increasing the precision excludes every inexact one in this finite list. The other-cut assumption therefore gives eventual sizes at least two, contradicting the restriction with q=2. Dropping the first bit transfers the conclusion from z to P(z), giving arbitrarily large choices of the fixed cut.
