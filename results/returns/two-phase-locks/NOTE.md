# Return distances when an expansion preserves a parity lock

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** Under the two-phase and omission hypotheses, exchanging letters either preserves the starting parity of all locked pairs or reverses it for all of them. In the first case, each generation that stays locked forces another factor of two in return distances. In the second, locking through the first generation gives a congruence modulo four.

**Status.** Conditional return constraints. The phase hypotheses and uniform locking remain open.

**Disclosure.** Developed with AI research tools directed by the author. The component proofs received independent hand review.

## Hypotheses and result

Let K=122112… list its own run lengths and P(x) sum the letters through cut x. Mark each cut by the parities of x,P(x),P²(x),… . Use the [single-chain setting and exact return hypothesis](../split-residues/NOTE.md#an-exact-return-and-the-residues-of-split-heights). Thus some initial mark segment at cut 3 has no later match. The maximal supplied intervals starting at cuts ≥4 are one of the eleven chains of bands U_i. Supply means later copies matching the starting mark to every finite precision. The seed U₀ has an exact marked placement in a band of positive age k.

For each p let S_p be the ages of bands containing the seed with p matching bits. Assume the gcd of k and the eventual residues of S_p modulo k is two. This condition concerns finite matches at arbitrarily high precision. It does not require the first positive exact age to be two. Assume also that the seed has unbounded finite first disagreements and K omits a smooth word. By [the restriction under omission](../split-residues/NOTE.md#restriction-under-omission), exactly one of the two band languages, indexed by age modulo two, is closed under letter exchange.

Write Y for the exchange-closed phase, Z for the other. A word in
a phase occurs in a band of that phase. A word W is locked in Y
if all its starts there have one parity β(W), measured at the cut
just before it. C exchanges letters.

**Claim.** All locked pairs W,CW in Y have the same value
b = β(W) + β(CW) modulo two. In particular this applies to every
word of maximum Y rank and its exchange.

Take one such pair. Grow a tree in Y. From each word take its
actual padded expansion in Z, then **both** padded expansions
of that word in Y. Start with both W and CW. Stop at an unlocked
word if one appears. A return has positive distance n between two
starts of W in one Y band. Use s for the sum of the n intervening
letters starting just after the first cut.

* If b=0 and the tree stays locked down to and including depth h,
  every return has n divisible by 2^(h+1). Thus some branch
  unlocks by depth v₂(n) (the exponent of two dividing n), where each depth uses two expansions.
  In particular an initial maximum-rank pair loses maximum rank
  along some such branch.
* If b=1 and even the first generation stays locked, every return
  satisfies n ≡ 2s mod 4. In particular some returns have n ≡ 2
  mod 4, since the split at height one is available inside Y.

Consequently if every sufficiently long Y word is locked, only
b=1 can occur. The stronger hypothesis that all sufficiently long
Y words attain the maximum Y rank suffices. Neither uniformity
nor the exclusion of b=1 has been proved.

## Phase facts

Any finite list in one phase fits together in a band with any fixed
number of mark bits preserved, by [availability within a class](../split-residues/NOTE.md#availability-within-a-class). This includes two
already specified returns. Exchange a joint word containing locked
W,V whose exchanges are locked too. The displacement of their
starts is unchanged, proving constancy of b.

Every Y word has a copy at a start of the same parity and opposite
prefix-sum parity inside Y. For clarity, pad the containing band
twice, exchange this second image in Y, and decode twice in a
sufficiently late band, as in [exchange and decoding](../split-residues/NOTE.md#exchange-and-decoding). The recovered copy is in
Y. Place both together preserving two bits. If a maximum-rank Y
word also occurred at opposite start parities, the two independent
differences would raise the rank inside Y. Rank is unchanged by
exchange, proving the assertion for maximum-rank pairs. The cap
is [Corollary 0.3 and Lemma 2.1 on two-return rank](../../structure/omission-markers/NOTE.md#2-two-return-rank-and-the-cap).

A lift replaces letters by runs of those lengths in alternating
colors, with one opposite neighbor at each end. The initial run
color is 1 plus the starting cut parity. A locked word has a
specified first lift. Every Z word has both lifts in Y by exchange.
For a pair in one word, lifting the whole word gives the two padded
subwords even at its ends. Pads translate both starts by the same
amount, so displacement is the sum over the intervening letters.

## Complementary displacements

Suppose a family of Y words closed under C has all identical-word
returns divisible by M. For any member V and any joint occurrence
of V,CV the signed displacement from V to CV has a common value
ε modulo M, independent even of V, with 2ε=0 modulo M.

Indeed take any two such pairs together, inside a word H in Y,
then place H and CH together. The displacement from H to CH
represents both pair displacements modulo M by comparing copies
of the same exchanged word. Taking the reversed pair for CV
proves the assertion about twice the value.

## Descending one generation

Let x₁,…,xₙ be the return segment for two starts of a node,
and c₁,…,cₙ the alternating colors of their first expansion
along this segment. The two lifted words in Z coincide since n
is even. Their distance is s. After another expansion the
displacement is

    m = Σ cᵢ xᵢ.

Indeed, for the original cuts x<y the first padded starts are
p=P(x)−1 and q=P(y)−1. Thus P(q)−P(p) differs from the displayed
sum by K_{P(x)}−K_{P(y)}. These letters agree because n is even,
so the two pad contributions cancel.

Their second images coincide for even s and are complementary
for odd s. Repeat with the exchanged *whole* source word, which
belongs to Y. Its first displacement is 3n−s, of the same parity
as s. Its second displacement is m' computed with 3−xᵢ and
with cᵢ if b=0, or 3−cᵢ if b=1.

For b=0 take M any common divisor of identical returns at the next
generation. This family is closed under C by the two choices of
second lift. Thus m+m' is zero modulo M in both parity cases,
by the complementary displacement fact. But m+m'=9n/2.
Starting with M=2 at the last locked generation, each backward
step gains a factor of two. This proves the first conclusion.
Returns exist by the height-one split and placement above.

For b=1 with locked children, m ≡ s and m' ≡ 3n−s mod 2 by
the common b at the children. Thus among indices with cᵢ=2
an even number have xᵢ=1, and among those with cᵢ=1 an even
number have xᵢ=2. The number of ones is therefore n/2 modulo
two, as asserted.

Compare the pullback of parity under a lift in
[Free levels, Lemma 1](../../structure/free-levels/NOTE.md)
and the repeated gains of powers of two in
[the odometer dichotomy](../../structure/odometer-dichotomy/NOTE.md).
Here there is no choice of invariant law. The test applies to a
single word and its finite tree. It does not put those descendants
back in an actual adjacent overlap.
