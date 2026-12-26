# Matching parity histories to a depth that grows with the row

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** Let F(n) count finitely occurring length-n words. If F(n) is o(n log n), every word of length at most exp(s/250) starting in a sufficiently late row s has arbitrarily late copies matching 7999s parity bits. The precision grows with the starting position. A subsequence version and a proof with weaker constants using only elementary estimates are included.

**Status.** Conditional estimates. The required count assumptions are open.

**Disclosure.** Developed with AI research tools directed by the author. The component proofs received independent hand review.

K begins 122112 and records its own run lengths. Sites start
at 1. Let P be its prefix sum, λ=P−1, ρ=P+1, N_i=Pⁱ(2) and
I_i=(N_i,N_{i+1}]. Superscripts indicate iteration. A later
r-match of (x,z] copies this word after some cut y>x and
agrees on the parities of Pⁱ(x),Pⁱ(y) for 0≤i<r. Write F(n)
for the number of distinct n-letter factors of K occurring a
finite positive number of times. All logarithms are natural.

**Claim.** Assume F(n)/(n log n) tends to zero along an unbounded
sequence of integers n. Let J be least with N_J≥12n. For every
sufficiently large n on this sequence, simultaneously for

    ⌈J/8000⌉ ≤ s ≤ J,

every nonempty word of length at most exp(s/250) starting at
a site in I_s has a later (J−s)-match at that occurrence.
The word may cross the next row boundary. There are arbitrarily late witnesses, which may differ between tests.

If F(n)=o(n log n) on **all** integers, every sufficiently late
row I_s has this conclusion with 7999s bits. In particular any
site without supply in that row still has its letter returning
with those bits. No fixed site is tested at unbounded depth
by either assertion.

The numerical constants use the computer-assisted Theorems
B and C of [the density bound](../../density/density-bound/NOTE.md#4-transfer-to-k)
as published inputs, without a replay. The argument gives a
version by hand with weaker parameters below.

## A finite test

Put B=⌊2F(n)/n⌋+1. For an interval as above, suppose its
padded expansion at height J−s+5(B−1) has length less than n/2.
Then it has a later (J−s)-match.

In fact suppose the match fails. Each padded interval
(λᵗ(x),ρᵗ(z)] for t≥J−s has no later copy by the decoding
in [Counting disjoint failures](../row-counts/NOTE.md#copies-and-order). The first and last changes recover
all complete interior runs, the first colour gives the parent
cut parity and strictly later copies have strictly later parents.
The comparison therefore recovers the t bits at the original cut.

Use t=J−s+5i, 0≤i<B. The padded lengths increase with t, so
all are less than n/2. For large s the source interval with
three sites added at each end lies in (N_{s−1},N_{s+3}].
Indeed N_s grows at least geometrically with eventual ratio
≥13/10, since every three letters include a 2. Thus the following
row is longer than exp(s/250), and each surrounding margin fits.
The margins stay at least three after applying P outside and
padding inside, since three letters sum to at least four.
The tested intervals therefore lie in

    (N_{J+5i−1},N_{J+5i+3}].

The initial margin exceeds n for large n because N_{J−1}≥6n,
and successive containers have at least one unused row between
them of length ≥⌊12n/3⌋. Every tested interval belongs to at
least n/2 length-n windows, each at its last occurrence. Their
starts are distinct across all B tests, so their words are
distinct too. This gives F(n)≥Bn/2, contradicting the choice of B.

## Estimate at the moving height

Take a=1.49997499 and b=1.50005. Theorem B gives N_J≥a^J
for large J, by first bounding the successive ratios below
eventually by a constant strictly between a and 1.499975.
Theorem C for arbitrary factors gives an upper bound bL+1387
on the next padded length from length L. The additive constant
includes the two pads. Thus the length at depth t is at most

    bᵗ (exp(s/250) + 3000).

We have N_J<24n and J is of order log n. Along the chosen
sequence B=o(J). For t=J−s+5(B−1), the logarithm of the last
display divided by a^J (that is, the log of the ratio) is at most

    J log(b/a) − s(log b − 1/250) + 5B log b + log 3001.

It tends uniformly to minus infinity in the claimed range:
log(b/a) < 0.0000501 by log(1+u)≤u, and log b > 0.405
by the first two terms of log(3/2)=2(1/5+1/(3·5³)+…).
Thus log b−1/250−8000 log(b/a)>0. The padded length is
eventually less than n/2. This proves existence of one strictly later match.

In the global case choose n=⌊N_{8000s}/12⌋. Then J=8000s
for large s since consecutive N values differ by more than 12.
This gives the asserted depth.

**Without the computed inputs** take a=13/10 and b=5/3.
The same inequalities hold with these constants by absence
of triples. Use ⌈J/2⌉≤s≤J and in the global assertion use
s bits. The required slack is log(a²/b)>1/250, since
a²/b=507/500.

This argument keeps the actual position and the first and
last colours. The same calculation with U(n), the number of
singletons, would allow earlier competitors and would not
give the asserted later match by this count.

## Why witnesses occur arbitrarily late

Keep n, s, the length bound exp(s/250) and the depth J−s fixed.
The same proof gives one later match for every start in every
I_h with h≥s. Indeed use the container (N_{h−1},N_{h+3}]
for the guarded source, still with the original expansion
heights J−s+5i. Each tested container now has its two indices
increased by h−s, so its left margin and its separation from
the next container still suffice. The uniform upper bound on
padded lengths is unchanged. Apply this result again at the new
start, which still lies beyond N_s. Iteration gives strictly
increasing cuts with the same word and the same J−s bits by
transitivity. They are unbounded. This applies to both rates
and does not fix any one starting site as n tends to infinity.
