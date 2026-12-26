# Testing marked returns by ordinary copies

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** A later copy matching t parity bits can be tested using only a word at explicit positions. At a supplied cut the longest returning endpoint is constant across a whole interval of starts. Failure of supply forces a growing loss at both ends.

**Status.** The proof was independently checked by hand. The hypotheses and consequences are stated separately.

**Disclosure.** These results were discovered with AI research tools, directed by the author.

---

K begins 122112 and reads its own run lengths. Cuts count letters
already read. P sums through a cut, λ=P−1 and ρ=P+1. Exponents
mean iteration. The column C(a) consists of parities of P^i(a)
from i=0. A match of (a,b] through t bits is a later copy of
the same letters whose starting column agrees through t bits.
Supply means such a match at every finite precision. One exact
tie can suffice. Empty intervals are allowed.

Write E(x)=x+L(x) for the furthest end of an ordinary later
match from x, possibly infinity. E is nondecreasing by taking
suffixes. Fix a≥3. Use m=13/9. All intervals of length L have letter sum at least mL−O(1) by [the letter-band estimate, equation (1.4)](../../structure/limit-laws/NOTE.md). This estimate follows by grouping six complete runs. On either parity the three run lengths sum to four or five. Otherwise equal lengths at three alternate positions would force a triple or an alternating five-letter factor, whose three internal singleton runs give 111. Thus at least four ninths of the sites in a group are twos. Discarding partial groups costs a bounded number of sites.

## An interior test

For any b>a and t≥0 define

    X_t=λ^t(a+1)−1,       Z_t=ρ^t(b−1)+1.

Then E(X_t)≥Z_t if and only if (a,b] matches through t bits.
Full padding tests the same property on the containing interval (λ^t(a),ρ^t(b)], which can coincide with (X_t,Z_t]. For the empty interval (a,a] through
t+1 bits use the following endpoints instead,

    X_t=λ^t(P(a))−1,      Z_t=ρ^t(P(a))+1.                 (1)

Indeed for any child word (x,z] of length at least two,
decode after adjoining the forced opposite neighbour at an
initial or final double. The decoded cuts are

    u=max{k: P(k)≤x+1},      v=min{k: P(k)≥z−1}.

If the first two letters differ, the first change is at x+1.
Otherwise it is at x following the addition. The end is
symmetric. The first double cannot be at site one. Even a
two-letter double admits both additions. The two changes may
coincide. Complete intervening runs give the parent (u,v].

A match through s bits gives a strictly later parent match
through s+1. The colour of the first pad gives the lowest
bit. The remaining bits are recovered at P(u) since crossing
a common letter is invertible on finite columns. Conversely
pad a parent match, then trim to the original child. Indeed, crossing a letter e changes a column whose first bit is i by flipping i and crossing 1+i exactly e times on the tail. These are the sites of the corresponding run. Induction on precision gives a bijection, so walking backwards over a common letter also preserves agreement.

For our first endpoints at t≥1, λ^t(a+1)≤ρ^t(b−1), even for
b=a+1 since P(a+1)−P(a)≤2. Thus reduction applies, giving
exactly X_{t−1},Z_{t−1} by strict increase. At t=0 we reach
(a,b]. For the empty interval, first take its two-letter
change (P(a)−1,P(a)+1], and apply the first test. □

## A full interval of starts at a supplied cut

Let J(a) be the greatest b≥a such that (a,b] has supply, or
infinity if unbounded. Leave J undefined at an unsupplied
empty cut. When J is finite, for every sufficiently large t,

    E(x)=ρ^t(J(a))    for λ^t(a)≤x<λ^t(a+1).               (2)

The lower bound follows by full padding of (a,J(a)] and taking
suffixes. Even if J(a)=a the padded end reaches λ^t(a+1).
The upper bound comes from failure on (a,J(a)+1] by the
interior test at the last cut of this range and monotonicity.
If J is infinite the lower argument gives E(x)=∞ there.
Thus each such cell makes a direct contribution at length n
of precisely the cuts with x+n>ρ^t(J(a)) to the count of last
starts. Distinct last starts correspond bijectively to words
of that length occurring positively but finitely often.

## Missing even the empty cut costs two growing margins

If (a,a] lacks supply, eventually E(x)≤ρ^t(a) throughout
the same cell by the singleton test. More strongly, there is
c=c(a)>0 such that for all sufficiently large j,

    E(x) ≤ ρ^j(a)−c m^j     whenever x≤λ^j(a)+c m^j.       (3)

By (1) the only issue is growth of both widths

    λ^t(P(a))−λ^t(P(a)−1),    ρ^t(P(a)+1)−ρ^t(P(a)),

where j=t+1. Under either shifted map widths never shrink.
Width two can persist for one step only if both letters are
ones. Then the shifted two sites include opposite colours,
so the next step increases it. At width at least three the
absence of 111 gives unbounded growth. From there mL−O(1)
gives a positive multiple of m^t by iteration above the
affine fixed point.

If the left width stays one, K at site λ^{i+1}(a)+1 is one
for every i≥0. This site ends run λ^i(a), so every λ^i(a)
is odd. If the right width stays one, K at site ρ^{i+1}(a)
is one for every i≥0. This site begins the run after ρ^i(a),
so all ρ^i(a) are even.

Either itinerary determines C(a) and is unchanged by a step.
Indeed to recover the first h+1 bits from the itinerary, take
the initial parity and recover h bits at the next shifted
cut by induction. Cross the known single letter to P(a) in
the appropriate direction. These h bits are the remaining
bits at a. Thus a and its next shifted cut have identical
columns. Both shifted cuts are strictly later for a≥3.
This contradicts failure of supply, proving (3). □

Consequently supply of the empty cut is equivalent to ordinary
repeats covering the padded interval with losses o(m^j) at
both ends for arbitrarily large j. This concerns one prescribed
source, and (2) gives all starts in its cell. No inference of
supply at any actual cut is made here.
