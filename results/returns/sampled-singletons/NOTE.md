# A sampled count detects later matches at cut 3

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** At explicit lengths, the number of words occurring only once falls on opposite sides of a computable threshold according to whether cut 3 has later matches at every finite precision. The gap grows at least as a power of the length.

**Status.** The proof was independently checked by hand. The hypotheses and consequences are stated separately.

**Disclosure.** These results were discovered with AI research tools, directed by the author.

---

In K=1221121221… let P sum the letters through a cut and set
λ=P−1, ρ=P+1. The mark of x lists the parities starting with x,
then P(x), P²(x), … . The interval [a,b] denotes K(a,b], sites
a+1 through b. It has supply if for every finite precision a later
copy has that many initial mark bits in common at its start.
The later cut may vary and the interval may be empty.

Let U(n) and F(n) count distinct length-n words occurring exactly
once and positively but finitely often, respectively. Put

    A_i = λⁱ(5),   B_i = ρⁱ(8),   D_i = ρⁱ(10),
    n_i = B_i + 1 − A_i,    g_i = min(A_{i+1}−A_i, D_i−B_i).

**For all sufficiently large i the following bounds hold.**

| Bare cut 3 | Actual starts for length n_i | Counts |
|---|---|---|
| Lacks supply | Every cut 0≤x<A_{i+1} starts a singleton | F(n_i) ≥ U(n_i) ≥ A_{i+1} |
| Has supply | Every start x≥A_{i+1} or A_i≤x<A_i+g_i has a later copy | U(n_i) ≤ F(n_i) ≤ A_{i+1}−g_i |

Here g_i is at least a positive constant times (4/3)^i, hence
Ω(n_i^α) for α=log(4/3)/log(5/3). For example, even one
non-singleton start below A_{i+1} at arbitrarily large sample
indices suffices for supply. Equivalently the strict inequality
U(n_i)<A_{i+1} infinitely often suffices and is necessary. The same
holds with F. The test uses actual positions and no hypothesis on
limiting frequencies. It does not establish which side holds.

## What an ordinary return would force

Padding [u,v] to [λ(u),ρ(v)] displays the complete interior runs
with one neighbor at each end. A later copy matching r bits gives one upstairs matching r+1.
The first and last changes identify the boundaries. The first
pad supplies the parity of u. Moving past the identical pad
preserves the r matching bits, which are now read at P(u).
For the mark walk, crossing a letter e flips bit b at the cut
and acts on the tail by crossing letter 1+b exactly e times.
This is bijective at each finite depth by induction. It also
allows moving back across a matched letter. The same proof works
for the padded empty word with its single change. Conversely the
first bit sets the expansion colors, so supply passes to pads.

A later copy of a padded word with one **additional** letter on
each side recovers the parent with one additional letter on each
side. The outside letters tell whether each pad belongs to a run
of length one or two. Start and end stay strictly later at the
corresponding cuts. The walk preserves the lifted precision on
moving the start back one site. This applies separately through
any number of levels.

For any x<A_{i+1}=λⁱ(6), a later copy from x through B_i+1
contains a later copy from λⁱ(6)−1 through ρⁱ(8)+1. This is the
ith pad of [6,8] with the two additional letters. Decode i times
to obtain [5,9] through i bits. Its last two sites are 22, so
the next letter is forced to be 1. Thus we have [5,10], the
second pad of bare cut 3, and a match at cut 3 through i+2 bits.

Consequently if cut 3 lacks supply then for every large i **no**
start below A_{i+1} admits a later copy through B_i+1. In
particular all cuts in [A_i,A_{i+1}) have no later length-n_i
copy. For earlier strips this persists since n_i increases.
Indeed B_i>A_i and ρ(B_i)−λ(A_i)≥B_i−A_i+2. The finitely many
remaining early cuts have bounded later-copy lengths by even
one of the exclusions through B_i+1 at a fixed sufficiently
large i. So every start below A_{i+1} has no later length-n_i
copy. An earlier copy would itself have a later copy within
this list. This proves the singleton assertion.

## What supply would force

With supply at cut 3, [A_j,D_j] has later copies for every j.
The prefix of g_i starts in the ith strip fits because the last
of them ends at B_i+g_i. It remains to check every strip j≥i+1.
The minimum room there is D_j−A_{j+1}+1, increasing with j by
the same padding inequality. It suffices that

    D_{i+1}−B_i ≥ A_{i+2}−A_i.

For large x we have 1.47x≤P(x)≤1.53x by
[Free levels, Lemma 4](../../structure/free-levels/NOTE.md).
Indeed every subsequential limit of prefix empirical laws is
invariant and supported on the smooth hull. The cited strict
letter band gives the claim. Also B_i≥A_{i+3} eventually. To
check this, start with 5 and λ²(5)=8, then iterate ρ on the
left and λ on the right. The pairs are (5,8), (8,11), (13,16),
(21,23), then equality, by direct summation. Use ρ(5)=8.

Now D_{i+1}−B_i ≥ ρ(B_i)−B_i ≥ 0.47 B_i. The latter is
at least (0.47·1.47³−o(1))A_i, whereas A_{i+2}−A_i is at most
(1.53²−1)A_i. The constants satisfy 0.47·1.47³ > 1.53²−1.
This proves the coverage. Each word counted by F has a
different last start, giving the upper bound.

Finally the two widths in g_i start at 1 and 2. The first
becomes 2 and then 3 (cuts 5,6 become 6,8 then 8,11), and
the second becomes 3 (8,10 become 13,16). A width w gains
at least floor(w/3) sites by absence of 111. Its excess over
two thus grows by a factor at least 4/3. Also B_i=O((5/3)^i)
by absence of 222. This proves the power margin.
