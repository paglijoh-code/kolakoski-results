# A finite split forces higher rank on long later runs of rows

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** Assume the finite disagreement heights with cut 3 are unbounded. A split at height t≥7 forces arbitrarily long runs of later rows whose two-return rank strictly exceeds the rank of the two rows touching that split. If K omits a smooth word, the row ranks therefore cannot stabilize.

**Status.** Proof by hand. A blind AI reader checked the placement, parity marking and row-boundary argument. The supply of unbounded splits is open. The result does not put a later split in any of the higher-rank runs.

**Disclosure.** These results were discovered with AI research tools, directed by the author.

---

## Statement and notation

Let K=122112… list its own run lengths. P(m) sums its first m letters. Write K(a,b] for sites a+1 through b. Use

    c(x) = (Pⁱ(x) mod 2)_{i≥0},      a_i = Pⁱ(2),   I_i = K(a_i,a_{i+1}],
    λ = P−1,  ρ = P+1,  A_i = λⁱ(3),  B_i = ρⁱ(3),  W_i = K(A_i,B_i].

A split at height t means c(y) and c(3) agree through exactly t initial bits for some y>3. Assume throughout that the set S of such finite heights is unbounded.

Use [two-return rank](../omission-markers/NOTE.md). Rank at least zero means both letters occur. Rank at least r+1 requires two pairs of equal factors of rank at least r, whose return vectors (the two letter counts between starts, modulo two) are independent. Write rank −1 for an unmixed word. Rank passes to containing words as a lower bound.

**Claim.** For each t∈S with t≥7 and each positive integer m, there are arbitrarily late m consecutive rows I_i each of rank strictly larger than the rank of the concatenation I_{t−1} I_t.

Thus if K omits a smooth word, the row ranks cannot stabilize. They attain their maximum on arbitrarily long late intervals, yet at each split t≥7 both rows t−1 and t are strictly below that maximum. No assertion that a later split lands among the higher rows is intended.

## Placing words with their digits

A marked occurrence records a word and the first q bits at its starting cut. Allow an empty word to record a cut. At a match x>3 through i+q bits, W_i translates to (λⁱ(x),ρⁱ(x)] by displacement Pⁱ(x)−Pⁱ(3). All q-bit marks inside are preserved. Indeed, expand the two empty cuts i times adding one site at each end at every step. Colours agree by the first i parities. At their centres Pⁱ(3),Pⁱ(x) the next q digits agree. Moving across identical letters transports equality of q digits in either direction by the [crossing rule](../parity-lock-morphicity/NOTE.md). This also works at a split t=i, with no assertion about preserved marks then. For any fixed required number of agreeing digits, cuts x can be taken arbitrarily large since S is unbounded.

If A_k≤x<A_{k+1} with k≥2, the translated word lies inside both W_{i+k−1} and W_{i+k}, by monotonicity and A_{k+1}≤B_{k−1} (B₁=A₃ and ρ≥λ).

Given finitely many marked occurrences, each in some W_i, they can all be placed in a common W_j. In fact j can range over an arbitrarily long interval. At every round take one match deep enough for the largest current height plus q. Each occurrence available at height i becomes available at heights i+k−1 and i+k. After l rounds an initial height i gives every height from i+Σ(k−1) to i+Σk, using the same list of band indices k for all. The intervals therefore have arbitrarily long common intersections. Within one W_j the chosen occurrences need not have a common shift. Distinct marks on the same word guarantee distinct starting cuts.

## Avoiding row boundaries

For every q there are arbitrarily large x matching c(3) through q bits and satisfying

    a_d+3 ≤ x ≤ a_{d+1}−3

for some d. To prove this take any sufficiently large matching cut z, A_j≤z<A_{j+1}. It belongs to both W_{j−1} and W_j as a marked cut. Take a new match y through j+q bits in band k≥2, arbitrarily large. Translating the two bands gives two q-bit matches inside W_{j+k−1}. Their distance is

    (Pʲ(y)−Pʲ⁻¹(y)) − (Pʲ(3)−Pʲ⁻¹(3)),

which exceeds 6 for large y since every three successive letters include a 2. Fix this finite band. Translate it with both marks preserved arbitrarily far out. As the gaps between row boundaries a_d tend to infinity, the translated band enlarged by three sites at both ends eventually meets at most one such boundary. At least one marked cut therefore has the required clearance.

For this x and every i≤q, the translated W_i fits in I_{d+i}. Indeed if a gap between cuts is at least three, the distance between their P-images is at least four. Even after losing one to an exterior pad the gap is still at least three. Apply this on both sides inductively. Choosing q at least the largest height in any fixed common interval above therefore transfers that whole interval of placements to consecutive rows arbitrarily far out. To retain marks in this last step, increase the required precision at x by the number of bits to be retained.

## Three starts of one word

For t≥7, W_{t−1}∩W_t contains both I_{t−1} and I_t as one interval. Indeed A₇=23=a₆ and B₂=10=a₄ from the first sixteen letters 1221121221221121, then λ≤P≤ρ propagates the inequalities. Put U=I_{t−1}I_t.

At a split witnessed by y the translation of W_t gives a copy of U at odd displacement. The translation of W_{t−1} gives a copy at even displacement but with odd difference of P-values at the two starts. To check this second assertion, the central cuts at level t−1 agree in parity and differ in the next bit. Moving from the centres to corresponding starts preserves exactly this agreement length by bijectivity of the column walk on one and two digits.

So the original and these two copies have three different two-bit marks. Each lies in a band by the placement rule (here y≥5, as cut 4 does not even agree in parity). Place them together in each row of an arbitrarily long late interval by the preceding two sections. For mark difference (b,c) the return vector is (c,b+c), since P modulo two counts 1s. This is invertible, so the two returns from the first marked occurrence are independent wherever all three have been placed. This proves the strict increase.

Under omission the ranks are bounded by [Corollary 0.3 and Lemma 2.1](../omission-markers/NOTE.md#2-two-return-rank-and-the-cap). Every row I_i with i≥2 fits in W_i, since A₂=a₂ and B₂≥a₃. Earlier rows have at most two letters. A maximum-rank row thus occurs as a factor of a band (the later rows include mixed words), and the placement argument puts it in arbitrarily long runs of later rows.

## Limits

The unbounded split hypothesis enables simultaneous placement of marked occurrences without losing rank. It gives no proof of that hypothesis or of unbounded rank. The intervals carrying the three marks may avoid all further splits.
