# Singleton counts and a one-sided doubling test for tail recurrence

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** Let U(n) count the length-n factors occurring exactly once. For finite lower ratio below 1.99, convergence of U(n)/n is equivalent to the absence in natural density of linear doubling excess on one fixed side. When the lower ratio is below one this criterion implies recurrence of the tail from site 3.

**Status.** Conditional proofs. The endpoint and doubling arguments were checked by hand using the certified prefix and all-factor bounds. The required upper or doubling control of singleton counts remains open.

**Disclosure.** These results were discovered with AI research tools, directed by the author.

---

## The test

Let H be the suffix of K starting at site 3, p=liminf U(n)/n and D(n)=(U(2n)−2U(n))/n. The one-sided condition fixes σ in {−1,1} and asks that, for each ε>0, the set of lengths with σD(n)>ε have natural density zero. For p<1.99 it holds for one fixed sign if and only if U(n)/n converges. The only possible limits in this range are zero and one. A limit less than one forces H to recur. At p=1 the convergence claim allows nonrecurrence.

The geometric spacing of the endpoint lists is an input to the doubling argument. It uses the [computer-assisted all-factor bound](../../density/density-bound/NOTE.md). The separate 0.36 sufficient condition uses the certified prefix estimate.

## Endpoint restrictions from a small upper singleton count

K=122112… lists its own run lengths. U(n) counts words of length n occurring exactly once, F(n) those occurring a positive finite number of times. Use prefix sums P, λ=P−1, ρ=P+1 and the supply and root conventions of [One expansion when cut 3 lacks supply](../ordinary-strip-tests/NOTE.md#one-expansion-when-cut-3-lacks-supply). Here A means that at some precision there is no later match to the history of cut 3. A cut interval has supply if at every finite precision a strictly later copy matches that many bits of the initial history. Roots are maximal supplied intervals of width zero or one among starts at least 4. An integer t denotes an empty root [t,t] and t+ denotes [t,t+1].

Assume A and

    limsup U(n)/n < 1.1.

**Conclusion.** The entire root set is one of

    {4+},    {4},    {5},    {6,7+},    {7+,8+}.

In all five cases [x,P(x)+L] has arbitrarily late marked copies for every fixed L≥0 and all sufficiently large x depending on L. In the two-root alternatives the ordered maximal supplied intervals [a_i,b_i] satisfy b_i≥1.60 a_{i+1} eventually. In those cases at every sufficiently large cut x, [x,floor(1.60 x)] has arbitrarily late marked copies at each finite precision. These are necessary alternatives only. The constant uses the existing computer-assisted density bound.

### Squeezing the endpoints

Use [the certified density and prefix-sum bounds](../../density/density-bound/NOTE.md). Eventually 1.499x<P(x)<1.501x. The negative side of the one-expansion test is impossible since it gives singleton n-words at every cut through floor(1.9n). Thus [A bound on the number of roots](../ordinary-strip-tests/NOTE.md#a-bound-on-the-number-of-roots) and [From one later witness to arbitrarily late witnesses](../ordinary-strip-tests/NOTE.md#from-one-later-witness-to-arbitrarily-late-witnesses) apply. In particular F(n)=U(n) eventually, and on a_i≤x<a_{i+1} the last endpoint with a later copy is b_i for all large i.

Bare 5 supply gives one of the three single-root cases by [The three cases when cut 5 has supply](../one-defect/NOTE.md#when-the-empty-cut-5-has-supply). Eventually b_i≥a_{i+2}, with the surplus growing by at least two at each step under padding. Thus b_i−P(a_{i+1}) tends to positive infinity. This proves the fixed-L assertion by the arbitrarily late witness theorem.

Otherwise [the ordinary-copy tests](../ordinary-strip-tests/NOTE.md) exclude ordinary later copies from t through P²(t) for all sufficiently large t. The same ceiling 1.501² t applies to every ordinary later endpoint there.

Take x=a_{i+1}−1 and z=b_i+1. Put n=ceil(0.557z). Every cut t≤x starts an n-word without later copy. Indeed if t+n≥z, extending the last word at x to the left and right proves this. Otherwise t<0.443z, whence 1.501²t<t+n since 1.501²·0.443<1. Finitely many small cuts have bounded return lengths by the obstruction used in the one-expansion test. Therefore

    a_{i+1} ≤ F(n) = U(n) ≤ 1.1 n ≤ 0.6127(b_i+1)+1.1.

This yields b_i≥1.60 a_{i+1} eventually. In particular b_i exceeds λ(a_{i+1}), and hence every root meets its own next image after enough padding. All roots must come from the eight of [`root-test.md`](../ordinary-strip-tests/root-test.md). There are at least two of them. Otherwise a_{i+1}=λ(a_i), contradicting b_i<1.501²a_i. The claimed supply follows by subintervals and the arbitrarily late witness theorem.

### Ordering the eight candidates

Write T for padding. Consider the first root J and the layers bounded by its successive images. Once no more roots intervene, the ordered list between TⁱJ and Tⁱ⁺¹J repeats by padding. For any consecutive representatives the necessary test is that the earlier end reaches the start of the **next image** of the later representative. A gap of six never closes. We use the traces for (7,11] and (11,16] from the multiple-expansion test, both reaching six.

First exclude roots entering after TJ. For J=6, TJ=[8,10] and T²J=[11,16]. The only later root possible after TJ is 10+, since 11+ starts at the start of T²J. It would be the last before T²J and would have to reach the start 16 of T³J. This fails by (11,16]. For J=7 or 7+, TJ starts at 9 and ends at 11 or 13. Only 11+ may follow it, and then the gap to the start 19 of T³J is seven. For J=8 or 8+, TJ starts at 11 and ends at least at 13. There is no later candidate, likewise for larger J.

Now take the last root D before TJ. Its end must reach λ²(a_J) after simultaneous padding, where a_J is the initial start.

* J=6 gives D=7 or 7+. The empty 7 leaves (7,11], excluded. This leaves 6 and 7+.
* J=7 or 7+ gives D=8 or 8+. The empty 8 leaves (8,13], word 21221, growing to six. Also 7 cannot reach the start of T8 or T8+ by (7,11]. This leaves 7+ and 8+.
* J=8 or 8+ gives D at most 10+, leaving at least (11,16].
* For J=9, 10+ or 11+ the gap is at least seven since λ²(9)=19 and the last candidate ends by 12.

In the surviving pairs the two roots and TJ start at consecutive integers, so there is room for no further root. This proves the claimed necessity. □

## The singleton endpoint formula and oscillation

Let U(n) count length-n words occurring exactly once in K=122112… and let H be the suffix from site 3. Put p=liminf U(n)/n and q=limsup U(n)/n. No return, supply or frequency hypothesis is assumed. Use [Endpoint restrictions from a small upper singleton count](#endpoint-restrictions-from-a-small-upper-singleton-count) and its cited computer-assisted prefix bound.

**If q≤1**, either H is recurrent (then p=q=0), or

    p > 0.24,       q ≥ 1.18p/(1+0.18p).

In the latter case if q<0.97 then

    q > 0.36,       q ≥ 1.49p/(1+0.49p).

Consequently q≤0.36 alone forces recurrence of H. So does existence of a limit below one. In fact **any finite limit below 1.99 must be zero or one**. At one there are just four candidate root sets, with an exact asymptotic test below. Recurrence of H alone does not settle Dekking.

### Endpoint representation

Use P,λ,ρ and A as in [One expansion when cut 3 lacks supply](../ordinary-strip-tests/NOTE.md#one-expansion-when-cut-3-lacks-supply). If H is recurrent only the first two starts could yield singletons, so assume otherwise. For this paragraph suppose p<1.99. There are increasing integer endpoint lists a_i,b_i such that for all sufficiently large i the longest word from cut x with a later copy ends at b_i throughout a_i≤x<a_{i+1}. That word recurs arbitrarily late. Moreover for some fixed R≥1,

    a_{i+R}=λ(a_i),    b_{i+R}=ρ(b_i),    b_i−a_{i+1}→∞.

Under A this is [A bound on the number of roots](../ordinary-strip-tests/NOTE.md#a-bound-on-the-number-of-roots) and [From one later witness to arbitrarily late witnesses](../ordinary-strip-tests/NOTE.md#from-one-later-witness-to-arbitrarily-late-witnesses). Indeed outside their return side, every n-word starting at a cut through floor(1.99n) is a singleton eventually since P(x)≤1.501x for large x.

If A fails, cut 3 has supply and its second pad [5,10] does too. By [the five profiles, ordinary endpoints](../endpoint-profiles/NOTE.md#ordinary-endpoints), under nonrecurrence of H we have R=1, a_i=λⁱ(5) and b_i=ρⁱ(m) with m=10 or 11, with the asserted arbitrarily late copies. Eventually b_i≥a_{i+3}. Indeed ρ(5)=8≤m, and the gap from 5 to λ²(5)=8 closes in four steps under ρ on the left and λ on the right, as shown in [the ordinary return calculation](../ordinary-strip-tests/NOTE.md#returning-the-ordinary-words). Thus ρⁱ(m)≥ρⁱ⁺¹(5)≥λⁱ⁺³(5) for large i.

Every fixed earlier start has bounded ordinary repeat length, since otherwise it gives a recurrent suffix and hence recurrence of H by [the right-to-left determination theorem](../../structure/three-predecessors/NOTE.md). Thus for large n the formula of the arbitrarily late witness theorem applies throughout, with u_i=b_i−a_{i+1}, v_i=b_i−a_i,

    U(n) = a_m + Σ_{i≥m} min(v_i−u_i, max(0,n−1−u_i)).

Here m is fixed and sufficiently late. The same formula counts words with positive finite multiplicity.

The positive u_i and v_i each grow by at least a factor 4/3 every R indices since the image of a width d adds at least floor(d/3)+2 by padding. Hence only boundedly many starts and ends of linear pieces occur between N and 2N for any large N. On some subinterval of length at least cN for fixed c>0, U has constant integer first difference. If U(n)/n has a finite limit, these integer slopes converge to it by evaluating at the two ends. This gives the integer assertion below 1.99.

### Oscillation for q≤1

By [the ordinary-copy tests](../ordinary-strip-tests/NOTE.md), nonrecurrence of H gives b_i<P⁴(a_i)≤1.501⁴ a_i eventually. Thus p≥1/(1.501⁴−1)>0.24, by counting all early starts whose maximal repeat length is below n. When q≤1 only the following cases remain.

* For R=1, the sequence of starts grows by factors between 1.498 and 1.502 eventually. Both u_i and v_i strictly increase by the growth estimate.
* For R>1, the small-upper-count classification gives R=2 and the two pairs in that result, with bare cut 5 unsupplied. Its squeezing proof now gives b_i≥1.79 a_{i+1} eventually since 1/0.557>1.79 and q≤1. We also have b_i≤1.501² a_i<2.254 a_i. Thus a_{i+1}/a_i<1.26 and a_{i+1}/a_i>1.18 by growth over two steps (factor ≥1.498). Moreover b_{i+1}−b_i≥(1.79·1.498−2.254)a_i>0.42a_i. This exceeds both a_{i+1}−a_i and a_{i+2}−a_{i+1} since 0.26·1.26<0.42. Again both endpoint differences u_i,v_i strictly increase.

Consequently U(u_i+1)≤a_i and U(v_i+1)≥a_{i+1} by the formula. In particular q≥limsup a_{i+1}/v_i. For R=1 this is at least 1.498/(1.501⁴−1)>0.36. For R=2 it is at least sqrt(1.498)/1.254>0.97 by the two-step ratio. Further, u_i≤(1/p+o(1))a_i and v_i=u_i+a_{i+1}−a_i. For s=a_{i+1}/a_i this gives

    a_{i+1}/v_i ≥ sp/(1+(s−1)p) − o(1).

The fraction increases weakly in s for p≤1. Using 1.18 in both cases and 1.49 for R=1 proves the bounds.

### Exactly slope one

For nonrecurrent H, U(n)/n→1 forces b_i=a_i+a_{i+1}+o(a_i) by the two evaluations at u_i+1,v_i+1. This excludes failure of A as well as root 4+ under A. In each such case R=1 and b_i≥a_{i+3} eventually, for 4+ by the gap (5,8] in the multiple-expansion test. Yet a_{i+3}≥1.498³a_i exceeds a_i+a_{i+1} by a fixed fraction of a_i.

The only options left are therefore {4}, {5}, {6,7+}, {7+,8+} in the small-upper-count classification notation. In any of them, given A and the endpoint representation above, the displayed endpoint equality up to o(a_i) also suffices for slope one. For R=2 it gives a_{i+1}/a_i≤1.254+o(1) by the P² ceiling, so consecutive ratios are bounded away from one by two-step growth. This already holds for R=1. Replace each interval [u_i,v_i] in the formula by [a_i,a_{i+1}] of the same width. Only boundedly many intervals at scale comparable to n can change the sum, each by o(n), since both endpoints translate by o(a_i). The new sum with the initial constant telescopes to n−1. □

## The six-length test and both signs of excess

Let K=122112… list its own run lengths. H is its suffix from site 3. Write U(n) for the number of words of length n occurring exactly once. Define

    p = liminf U(n)/n,       D(n) = (U(2n)−2U(n))/n.

**Claim.** If p<1 and either D(n)≤o(1) or D(n)≥−o(1) outside a set of natural density zero, then H is recurrent. It suffices, for one fixed sign, that for each ε>0 the set violating the corresponding inequality with tolerance ε have natural density zero. No assumption on the other sign. Conversely recurrence of H gives U(n)≤2.

More quantitatively, suppose H is nonrecurrent and p<1.99 is not an integer. Write δ for its distance to the nearest integer. Then **both** sets

    {n : D(n)>δ/1000},       {n : D(n)<−δ/1000}

have positive upper natural density. No positive lower density is asserted.

### Inputs

Use the endpoint representation of [The singleton endpoint formula and oscillation](#the-singleton-endpoint-formula-and-oscillation), valid under nonrecurrence and p<1.99. In particular U is eventually nondecreasing. Its first difference ΔU(n)=U(n+1)−U(n) counts intervals with u_i<n≤v_i, for all sufficiently large n. Thus an increase ΔU(j+1)>ΔU(j) requires j=u_i for some i. The overlap widths u_i tend to infinity. They form at most five sequences according to index modulo R by [A bound on the number of roots](../ordinary-strip-tests/NOTE.md#a-bound-on-the-number-of-roots) under A, or one if A fails. Each obeys

    u_{i+R} = P(b_i)−P(a_{i+1})+2,     u_i=b_i−a_{i+1}.

Hence consecutive ratios within a sequence eventually lie in [1.499,1.501]. This uses the **all-factor** estimate in [the density bound, Theorem C](../../density/density-bound/NOTE.md). The word between a_{i+1} and b_i is smooth and its mean letter is between 1.49995 and 1.50005 up to an error tending to zero. The additive 2 in the recursion also becomes negligible.

If p<1 and H is nonrecurrent, p is positive even without the hypothesis q≤1 of the oscillation bounds. Indeed the endpoint representation with [the ordinary-copy tests](../ordinary-strip-tests/NOTE.md) gives the P⁴ ceiling and the lower bound p>0.24 exactly as in the singleton endpoint and oscillation theorem.

### Six lengths

Put f(n)=U(n)/n. For all sufficiently large n we have f(n)≥p−0.001δ. For such large N with f(N)≤p+0.006δ there must be some u_i within 1 percent of N. Otherwise, with m=floor(0.009N), the integer differences from N−m to N+m−1 are nonincreasing. If ΔU(N)≥ceil(p), sum backwards over m steps. Otherwise ΔU(N)≤floor(p), so sum forwards. In either case at one of the two endpoints M=N±m,

    U(M)−pM ≤ (0.006N−m)δ < −0.001Mδ,

impossible for large N.

The six lengths N,2N,…,32N cannot all have such a nearby overlap width. Two of the six would use the same sequence. Their width ratio would be in both of

    [(99/101)·2^j, (101/99)·2^j],    [1.499^h, 1.501^h]

for integers 1≤j≤5 and h≥1. These intervals are disjoint. For j=1,…,5 the first interval fits strictly above 1.501^k and below 1.499^(k+1) for k=1,3,5,6,8 respectively, by direct multiplication. Thus at least one of the six has f>p+0.006δ.

### Many violations in both directions

Take arbitrarily large X with f(X)≤p+0.0005δ. For every multiple N of 32 in [(1−0.0001δ)X,X], monotonicity gives f(N)≤p+0.001δ since p<1.99. Among the next five doublings one value exceeds p+0.006δ. The same holds among the previous five by starting at N/32. Since D(n)=2(f(2n)−f(n)), one of the five forward steps has D>δ/1000 and one of the five preceding steps has D<−δ/1000. There are at least cδX choices of N with an absolute c>0 for large X. Any step can be used by at most five N in its direction, and all arguments lie below 32X. Both sets have positive upper natural density. This proves the claim. □

The implication gives no estimate for actual U on K. In particular it does not establish recurrence of H or Dekking.

## From one-sided control to convergence

Use the notation and inputs of [The six-length test and both signs of excess](#the-six-length-test-and-both-signs-of-excess). Let U(n) count length-n words occurring exactly once. Suppose p=liminf U(n)/n < 1.99. Then **the following are equivalent**.

* U(n)/n converges.
* For one fixed sign σ in {1,−1}, and each ε>0, the integers n with σ(U(2n)−2U(n))>εn have natural density zero.

The limit must be zero or one, and [The singleton endpoint formula and oscillation](#the-singleton-endpoint-formula-and-oscillation) applies to both. Thus if U(n)/n fails to converge in this range, both signs have linear excess on sets of positive upper natural density, now even for p=1. This is a criterion only.

Convergence gives the condition for either sign. Conversely we may assume H, the suffix from site 3, nonrecurrent since otherwise U(n)≤2. Use the endpoint representation of the singleton endpoint and oscillation theorem. Interpolate U linearly at real arguments on the integer grid. It is eventually nondecreasing and piecewise affine with integer slopes. Its positive slope jumps occur only at u_i+1 and negative jumps only at v_i+1. Each list, by the six-length doubling test and the identical all-factor argument for v_i, lies eventually on R≤5 sequences with successive ratios in [1.499,1.501]. The shifts by one are harmless since the underlying ratio bounds have strict slack. Count simultaneous changes with multiplicity. The total variation of the slopes on each interval [N/2,128N] is uniformly bounded by a constant since each such sequence has only boundedly many entries there.

### Local limits

Whenever N tends to infinity through integers with U(N)/N bounded, the profiles

    G_N(t)=U(Nt)/N,      1/2≤t≤128

are uniformly bounded and Lipschitz. Indeed the average slope on [1/2,1] is at most 2U(N)/N, and the variation bound controls every other slope. On passing to a subsequence they converge uniformly to a continuous piecewise affine function G with finitely many pieces of integer slope. To see this, fix the number of breaks and the finite tuple of slopes, and take limits of the break locations and one value. Pieces of vanishing length may be deleted.

Writing f(t)=G(t)/t, the density assumption gives

    σ(f(2t)−f(t)) ≤ 0,    1/2≤t≤64.

Otherwise a fixed interval of t would give a positive proportion relative to N of violations with a fixed positive tolerance among integers n=Nt≤64N, by uniform convergence.

If f(2t)=f(t) throughout [1,64], then G(t)=kt throughout [1,128] for some integer k. Indeed a break in (1,2) would repeat with the same sign at t,2t,…,32t, since G(2s)=2G(s). A positive break of G requires some rescaled u_i+1 arbitrarily close along the converging subsequence, because otherwise all slopes nearby could only decrease. Likewise a negative break needs v_i+1. This contradicts the six-length separation in the six-length doubling test on using just that one sign. Thus G is affine on [1,2] and G(2)=2G(1) eliminates the intercept. Dilation gives the rest.

### A scalar on dyadic scales

For N=2^j put

    A_j = (1/63) ∫₁⁶⁴ G_N(t)/t dt.

Its liminf is finite. Take a sequence of large integers M with U(M)/M bounded, and take N the largest power of two ≤M. Then U(N)/N is bounded, so the profile bound applies. Conversely bounded A_j bounds U(N)/N by monotonicity, since G_N(t)/t≥G_N(1)/64 on [1,64]. Also A_j≤2A_{j+1} eventually.

Along any subsequence with bounded A_j we can therefore pass to a common profile limit. The limits of A_j and A_{j+1} are the averages of f(t) and f(2t) on [1,64]. The signed change is nonpositive, and equality forces the two limiting averages to be the same integer by continuity, the sign and the break argument.

Hence A_j converges to a finite limit. Otherwise choose a positive noninteger r strictly between its liminf and limsup, allowing infinite limsup. For σ=1 there are infinitely many crossings A_j≤r<A_{j+1}. For σ=−1 take A_j≥r>A_{j+1}, where A_j is bounded by 2r. In either direction a limiting pair would have to equal r on both sides, impossible.

The finite limit forces equality in every subsequential comparison and hence the same constant f on [1,2] in every profile limit. Convergence there is uniform by compactness. All sufficiently large integers fall in some [2^j,2^{j+1}], proving the claim. □
