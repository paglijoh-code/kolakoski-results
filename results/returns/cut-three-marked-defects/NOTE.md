# Last marked occurrences in the bands around cut 3

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** If an initial segment of the history of cut 3 has no later match, the corresponding expanded band has no later copy. This failure can be traced to one short middle with two flanks. The flanks return separately at the required precision, while the joint occurrence fails. Below this threshold the maximum later-copy endpoint is determined or bounded by the available matches at cut 4.

**Status.** Both deductions in the source notes received independent hand checks. No supply alternative is excluded.

**Disclosure.** These results were discovered with AI research tools, directed by the author.

---

## Last copies in a prescribed band

Work only in the one-based K beginning 122112. Its run n has
length K_n and colour 1 for odd n and 2 for even n. Use cuts,
P(n)=K₁+⋯+K_n, λ=P−1, ρ=P+1 and
C(n)=(Pⁱ(n) mod 2) starting with i=0. Superscripts denote iterates.
Let W_j denote the **interval** (λʲ(3),ρʲ(3)] and also its word.
We ask whether some h bits of C(3) have no match at any y>3.
An exact later match counts as a match at every precision.

A **marked copy** at precision r uses a strictly larger cut and
agrees in the first r bits there. Zero bits impose no condition.
Consider a middle K(x,z] of length zero or one with its two flanks
K_x and K_{z+1}. Its mark is at x, even when testing the left flank.
We test copies of the middle with the left flank, with the right
flank, and with both. The two separate copies may be unrelated.

Call this a defect at r when each one-flank test succeeds but the
joint test fails. No frequency or recurrence is implicit.

## Statement

For each j≥1 the following are equivalent.

1. No cut y>3 agrees with C(3) through j bits.
2. W_j has no later copy.
3. Some d≥1 and r≥0 with d+r=j admit a defect at precision r
   whose middle **and both flanks** lie inside W_d.

For an empty middle the missing object is the actual pair at the
marked cut, despite both incident letters being available. For a
one-letter middle its actual occurrence is a singleton run, and
later matches of the marked letter occur in both positions of a
double but never as a singleton.

For each fixed middle at each fixed d the set of j contributed
by (3) is an integer interval, possibly empty or infinite. If (1)
ever holds, these intervals cover a final ray. Either some fixed
middle contributes a final ray, or along **every** selection of
witnesses as j increases both d and r tend to infinity. In the
second case the originating cuts tend to infinity as well.

## Decoding

Allow any middle (x,z], x≥3. Its padded expansion is
(λ(x),ρ(z)]. It starts with the last site of run x and ends with
the first site of run z+1. The two flanks are now at λ(x) and
ρ(z)+1. At each end the new flank is equal to the adjacent pad
exactly when the corresponding old flank is 2.

A marked copy of the old middle at precision s+1 gives a copy of
the expansion at precision s. Conversely the first and last changes
of a copied expansion identify the two run boundaries, even if
there is just one change. Reading the complete interior runs
recovers the parent middle. The first pad determines the parity
of the recovered parent cut y. It is later since λ(y)>λ(x).
The same equivalence holds if either or both flanks are tested
by the preceding equality rule.

Here are details for the marks. At the run end P(x) the history is
C(x) with its first bit removed. Crossing the pad from λ(x) to P(x)
preserves agreement of any specified number of bits, in both
directions. Indeed crossing a letter a sends a history bq with first
bit b and tail q to (1−b) followed by T_{1+b}^a(q), where T denotes
the same crossing operation on the shorter history. This follows
by reading the run of length a. Induction gives a permutation on
every finite length. Thus the mark on the padded start carries
exactly the required remaining bits.

Starting with the empty middle at 3 and no flank tests proves
(1) ⇔ (2). Containment with both flanks passes exactly between W_i
and W_{i+1}. In fact λ(x)>λ(λⁱ(3)) and ρ(z)<ρ(ρⁱ(3)) are equivalent
to x>λⁱ(3) and z<ρⁱ(3). Thus (3) gives a subinterval of W_j with
no later copy by expanding r times, proving (2).

For (2) ⇒ (3), take a shortest subinterval of W_j without a later
copy. It has length at least two since both letters occur infinitely.
Remove its two endpoints to get the middle. Each one-flank test
succeeds by minimality. The joint test fails. This is at precision
zero. The middle therefore occurs with both possible letters on
either side, counting the original occurrence as well.

Whenever such a middle has length at least two it starts and ends
with a change. Otherwise one of the flanks would be forced by the
absence of triples. It is therefore a padded expansion. The two
outer sites are still available for decoding because they lie
inside the current window. Decode as above, increasing precision
by one. Both one-flank tests still succeed and the joint test still
fails. The middle shortens strictly. It reaches length zero or one
before W₀, which has no sites for the flanks. This yields (3).
In the one-letter case neither original flank can equal the middle
letter, since a double would force the other flank. Each one-flank
copy must extend differently on the other side, giving both double
roles as claimed.

## Locations

At fixed d and fixed cuts x,z the three tests are each decreasing
in r. The two successes and one failure give an interval. At
bounded d only finitely many intervals arise. If none extends
forever, d must tend to infinity, hence x>λᵈ(3) tends to infinity.
At bounded r the full word of length two or three together with
its mark takes finitely many values. Each can have at most one
last occurrence. This excludes bounded r along any subsequence.
The ray itself follows from monotonicity of (1). □

A persistent defect needs no fixed later witness for either
one-flank test. It is also possible for a given finite mark to
occur later only before some finite cutoff. The argument excludes
neither alternative of the statement. It uses no numerical input.

## Three cases for the endpoint below the cut-3 threshold

All sites in K=122112… start at 1. Run n has length K_n, with
odd runs of 1 and even runs of 2. Write P(n) for the sum through n,
λ=P−1, ρ=P+1, and C(x) for the parities of x,P(x),P²(x),… .
Powers of maps mean iterates. A cut x is after x letters.
A match through r bits is at some y>x with the same first r
history bits. A marked word following x must also match after y.
Supply means that for each finite r a match exists. One exact
copy suffices. In all tests the offset is strictly positive.

**Assume cut 3 lacks supply.** Define

    A_j=λʲ(3),    Y_j=ρ^{j−1}(4),    Z_j=ρ^{j−1}(5)    (j≥1).

Let E(c) be the supremum of b≥c for which K(c,b] has a later
copy. There are three alternatives. Each conclusion holds for
every sufficiently large j and every cut A_j≤c<A_{j+1}.

| Actual supply | Endpoint | Persistent obstruction |
|---|---|---|
| Cut 4 with its next letter 1 | E(c)=Z_j | At 5 the pair 1 then 2 fails together |
| Cut 4 alone, lacking supply with that letter | E(c)=Y_j | After 6 the singleton 1 loses its singleton role |
| Cut 4 lacks supply | E(c)<Y_j | Neither endpoint is attained |

In the first two cases each separate side of the obstruction
has marked copies to every precision. The joint copy fails for
all sufficiently large precisions. No hypothesis about the total
number of histories is used.

## Proof

We use the marked-copy decoding rule above. In brief, to
expand (x,z] include the last site of run x and first of run z+1.
The result is (λ(x),ρ(z)]. One bit of agreement chooses the run
colours. The remaining bits transport to the new left cut by
inverting one letter crossing. The first and last changes recover
the cuts, even for an empty parent. Testing an exterior site on
either side recovers that parent flank since a double, and only a
double, gives equality with the adjacent pad. Thus later matches
with either or both flanks correspond in both directions after
one bit is spent. A mark can be moved across an equal letter at
any precision since crossing permutes the bit strings.

First assume cut 4 has supply. At each m≥1 every subinterval of
(λᵐ(4),ρᵐ(4)] has marked copies at every precision. Use m extra
bits for the padded expansions, then move the mark to the desired
cut. This gives a later copy through Y_j starting at A_j for j≥2.
Supply with the next letter gives the analogous bound Z_j by
expanding (4,5]. Deletion gives the same bounds for later starts
in the band, since Y₂=7>A₃=6 and ρ>λ.

If the letter has supply, the incoming 1 at cut 5 is therefore
available with every precision. The outgoing 2 is too, since
(5,7] is the first padded interval from 4. Together these letters
give 12, the padded empty cut 3. A later copy with r bits at 5
would match cut 3 through r+1 bits. This fails for large r.
Expand the empty middle at 5 with both flanks j−1 times. Its
two exterior sites become λ^{j−1}(5)=A_{j+1} and Z_j+1. No later
copy covers both sites and all between. This gives the upper
bound for every c in the band.

If only the cut has supply, use K(5,8]=212. Its left pair is
(5,7] and its right pair lies inside the second padded interval
from 4, beginning after cut 6. Both therefore have marked copies
to every precision. The triple itself is the padded image of
(4,5], so it fails at all large precisions. The marked 1 after
6 thus occurs later in both double roles but cannot stand alone
at those precisions. Expand this middle with its two flanks
j−2 times. Their sites are λ^{j−2}(6)=A_{j+1} and ρ^{j−2}(7)+1
=Y_j+1. The same upper-bound argument applies.

Finally a match through Y_j starting anywhere in this band
would match cut 4 through j−1 bits. To check, choose u with
λ(u)≤c<λ(u+1). Then A_{j−1}≤u<A_j. If c exceeds λ(u) it equals
P(u) and run u+1 is a double. The match includes both sites,
so its preceding opposite letter is forced. Start at λ(u)
and decode to a later copy through Y_{j−1}. Repeat down to
the band [4,5), where the middle is empty. Re-expanding every
left adjustment preserves the displacement at its own level
because equal added letters have equal sums. This recovers a
match of the entire padded interval from 4, with j−1 bits at the original cut.
This proves the strict inequality when cut 4 lacks supply. □

The use of λ(4)=5, λ(5)=6 places the second arm inside the next
interval. These equalities need not continue. This test gives
no supply at 4 and no contradiction in any case.
