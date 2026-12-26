# Five profiles for counts of words occurring finitely often

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** The cumulative counts of singleton words and finitely occurring words obey the same classification. If the tail from site 3 fails to recur and cut 5 has marked supply, five explicit formulas suffice. The two outer cases are separated from these profiles by a growing power margin.

**Status.** The classification and margins were checked directly. The singleton estimate without supply at 5 uses the computer-assisted second-start bound. Which case holds remains open.

**Disclosure.** These results were discovered with AI research tools, directed by the author. The component proofs received independent AI review. The public text consolidates those arguments and their cited inputs.

---

## The counts and the five profiles

K=122112… lists its own run lengths. P(x) sums its first x letters. Write λ=P−1 and ρ=P+1, with powers denoting iteration. The cut interval [a,b] denotes sites a+1 through b. Its mark is the list of parities of a,P(a),P²(a),… . It has supply if for each finite precision a strictly later copy has the required initial mark bits. The witness may change. An empty interval tests only the mark. Padding takes [a,b] to [λ(a),ρ(b)].

F(n) counts distinct length-n words occurring positively but finitely often, U(n) those occurring once. We use [the padded-copy rule including both extra neighbours](../sampled-singletons/NOTE.md#what-an-ordinary-return-would-force). A copy of a pad with r matching bits decodes to a copy of the parent with r+1, in the same order of starts. Agreement of either exterior letter tests the corresponding parent neighbour because runs have lengths one and two.

We make no assumption on omission, frequency convergence or the number of minimal systems.
Here H is the suffix of K starting at site 3.

Set A_i=λⁱ(5), R_i(m)=ρⁱ(m). For m in {5,7,8,10,11} put

    f_m(n) = 5 + Σ_{i≥0} min(A_{i+1}−A_i, max(0,A_{i+1}+n−1−R_i(m))).

This counts cuts below five and the cuts x in the successive strips
A_i≤x<A_{i+1} with x+n>R_i(m). The sum is finite since R_1(5)=A_2
and R_i(5)−A_{i+1} thereafter gains at least two at each step.

For G equal to F or U let S(N) be its sum from 1 through N. Use S_m
for the corresponding sum of f_m and α=log(4/3)/log(5/3).

**Exactly one of the following descriptions applies to both counts.**

* H is recurrent. Then G(n)≤2 and S(N)≤2N.
* H is nonrecurrent and bare cut 5 has supply. Then G(n)=f_m(n)
  eventually for one of the five m, so S(N)=S_m(N)+O(1). The value
  m is the largest b with [5,b] supplied. Cut 3 has supply just for
  m=10,11 in this case.
* Bare cut 5 lacks supply. Then G(n)≥f_5(n) eventually and
  S(N)≥S_5(N)+Ω(N^{2α}).

In increasing order the six reference sums are 0, S_11, S_10, S_8,
S_7, S_5. Consecutive differences are Ω(N^{2α}) at **every**
sufficiently large N. Thus even an error o(N^{2α}) in S(N)
allows separation in the limit since 2α>1. There is no specified
cutoff for an individual finite measurement. The U assertion on
the last case uses the checked computer-assisted input of [the second-start bound](../second-start/NOTE.md).

## Ordinary endpoints

A recurrent H supplies every interval starting at cut ≥2 by copying
its padded images and decoding. Only starts 0 and 1 can be last.

Assume H nonrecurrent. Let E(x) be the furthest endpoint giving
a later ordinary copy from x. Infinite values are excluded by the
eventual upper bounds below, since a sufficiently long copy from
an earlier position includes a forbidden comparison at any chosen
later cut.

When bare 5 has supply let m be the largest supplied endpoint from 5. It exists, since unbounded endpoints would give arbitrarily long returning prefixes of a suffix, so that suffix would recur (the shifts either escape or give a period). Then H would recur by [Corollary C1 on predecessors](../../structure/three-predecessors/NOTE.md). The [full interval of starts theorem](../marked-endpoints/NOTE.md#a-full-interval-of-starts-at-a-supplied-cut) now gives

    E(x) = R_i(m)  for all sufficiently large i, A_i≤x<A_{i+1},

since λ(5)=6. The interval [5,10] is the second pad of cut 3. Thus supply at 3 is equivalent to m≥10.

If m<10, in sufficiently precise matches through site 6 the preceding letter must be 2. Otherwise the matched 12 supplies [4,6], the pad of cut 3, by walking the mark back across 1. The double 22 forces the next letter 1, excluding m=6. Similarly the double at sites 8 and 9 forces site 10, excluding m=9.

If m≥12, a matched [5,12] includes [5,11], the second pad of [3,4], and an extra right neighbour. Decode twice, retaining that neighbour, to obtain [3,5] with arbitrarily many bits. Its word 11 forces the preceding 2. Moving back one letter gives supply of [2,5]. Padding any number of times keeps the left endpoint at λ(2)=2 and sends the right endpoint to infinity. Thus arbitrarily long prefixes of H return, contradicting nonrecurrence. This leaves exactly the five candidate values.

In these five cases every word inside a supplied band [A_i,R_i(m)]
has arbitrarily late copies. Indeed a later copy of [5,m] starting
at y>5 lies inside a later band. Take j≥1 with A_j≤y≤R_j(5),
possible by the touching and overlap above. Then y+m−5≤R_j(m)
by strict increase on integers. Bands have supply by padding,
and so do their subintervals by walking. Thus the copy can itself
be moved later preserving any chosen finite precision. Iterating
and padding gives arbitrarily late copies of each band.

For large n all finitely many early starts outside the endpoint
description have no later copy at length n. Every other start
either has no later copy or lies with its whole n-word in the
displayed band and hence has arbitrarily late copies. A last start
cannot have an earlier copy, since that earlier copy would then
have arbitrarily late copies too. Counting last starts gives
F(n)=U(n)=f_m(n) for large n, absorbing the finitely many early
strips where every term eventually saturates.

## The extra loss without supply at 5

For i=j+1 the strip begins at λʲ6 and ends just before λʲ8.
For all large j,

    E(x) ≤ ρʲ8  throughout this strip,
    E(x) ≤ ρʲ7  in the part λʲ6 ≤ x < λʲ7.

Indeed a copy reaching one further in the first inequality includes
the j-fold pad of empty cut 8 with both additional neighbors.
Decode to [7,9] through j bits. This double 22 forces both outside
letters, so the copy extends to [6,10], the pad of [5,6].
This gives arbitrarily precise later matches at 5 if there are
arbitrarily late violations. In the second inequality use empty
cut 7 instead. The recovered [6,8] is already the pad of cut 5.

Every cut counted by either failure threshold x+n>ρʲ8 or
x+n>ρʲ7 in its indicated range gives a singleton for large j.
It has no later copy, and n>P(x)−x. Indeed ρʲ8≥λʲ⁺¹8 eventually
and the same holds at 7. For 7 the two endpoints meet at 28
at j=3. For 8 they meet at 33
at j=3. These checks use the prefix 1221121221 2211211221 21121221. From x<λʲa we get
P(x)≤λʲ⁺¹a by strict increase. An earlier copy would contradict
[the second-start bound](../second-start/NOTE.md)
at the second cut x. For the finitely many early cuts, sufficiently
large n again gives singletons since all have finite E. This proves
the ordinary lower bound since ρʲ8=R_i(5).

## Summing over lengths

For sufficiently large N choose i largest with R_i(11)≤N.
Then N=O((5/3)^i) by absence of 222. For each two consecutive
finite parameters m<m′, every x in [A_i,A_{i+1}) contributes
R_i(m′)−R_i(m) extra lengths to S_m−S_m′. Indeed those extra
lengths run from R_i(m)−x+1 through R_i(m′)−x. All other
contributions are nonnegative. For S_11 itself, all n in
[R_i(11)−A_i+1,R_i(11)] count the entire strip.

Under failure at 5 take j=i−1. All x in [λʲ6,λʲ7) contribute
ρʲ8−ρʲ7 extra singleton lengths beyond f_5, from ρʲ7−x+1
through ρʲ8−x. The lower endpoint tends to infinity uniformly
there by growth of the padded empty interval at 7. Any negative
contribution from the finitely many small n is bounded.

Each product just used has both factors Ω((4/3)^i). To verify
the width growth, the following values give the first four
iterates starting at level zero, in each case using the
indicated endpoint map.

    λ  5   6   8  11
    λ  6   8  11  16
    λ  7   9  13  19
    ρ  5   8  13  21
    ρ  7  11  18  28
    ρ  8  13  21  33
    ρ 10  16  25  38
    ρ 11  18  28  43

All relevant differences are at least three by the last column.
Offsets cancel for widths under the same map. A width w gains
at least floor(w/3), so its excess over two grows by at least
4/3. The factor A_i itself has the same lower growth by
A_{i+1}≥A_i+floor(A_i/3)−1 once A_i>5, using the excess over
five. This proves the asserted separation.
