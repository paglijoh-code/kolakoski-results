# How early can a word occur twice?

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** If the same n letters follow cuts x<y in K, then for large y the first y−n sites contain at least n plus a power of y twos. Thus the earliest second start exceeds n plus the position of the nth two by a power of n. When y≥P(x), the sharper bound n<0.315y holds.

**Status.** The three arguments were checked separately by hand. They use a computer-assisted prefix bound, a reported classification of squares and a finite separation test reproduced here.

**Disclosure.** These results were discovered with AI research tools, directed by the author.

---

K=122112… reads its own run lengths, P sums through a cut,
λ=P−1 and ρ=P+1. Write K(x,z] for sites x+1 through z and C(x) for the parities of x,P(x),P²(x),… . Assume

    K(x,x+n] = K(y,y+n],     0≤x<y.

**Claim.** For all sufficiently large y,

    n ≤ 0.46 y       and       P(y)−y−n ≥ 0.02 y.

There is no hypothesis on the mean, recurrence, minimal systems,
columns or their agreement. The proof cites existing finite checks.
It controls the **second** cut y only.

## Inputs and decoding

Use [the density bound, Theorem B](../../density/density-bound/NOTE.md) in the weaker form 1.499u−O(1) ≤ P(u) ≤ 1.501u+O(1). We also use the classification of smooth squares by Carpi and Lepistö as reported by Sing, p. 10 and Table 1, with references in [the discussion of squares](../../structure/unique-or-repeated/NOTE.md). The possible root lengths are 1, 2, 3, 9 and 27. For n≥81 this forces x+n≤y. Otherwise d=y−x<n yields a square of period d, so d≤27. A periodic segment of length n+d≥4d also contains a square of period 2d. Only d=1 allows both periods, contrary to the absence of triples.

For a word of length at least two, adjoin the forced opposite letter before an initial double and after a final double. The sequence begins with 12, so these letters exist. The two outside changes delimit complete runs, possibly none. Read their lengths to obtain the parent. The word shortens because each added site is offset by a double, with a two-letter double reducing to a single letter. The same additions at both copies preserve strict order. The first pad gives the parent cut parity. Crossing a letter e flips the first parity i and acts on the remaining bits by crossing 1+i exactly e times. This follows from the run rule and gives a bijection at each precision by induction. Crossing the pad thus preserves the existing bits at the run boundary and prepending the recovered parity gains one bit.

Run [check.sh](check.sh) for the finite test. The eight initial history bits separate all 820 pairs among cuts 0 through 40, and P⁷(40)=690.

## Keeping both parents

Put z=x+n. Reduce both words by
the same forced additions and run decoding to width zero or one
in t steps. Let the earlier and later reduced intervals be [a,b]
and [c,d] in cut notation. At each step the outer cuts of the
child are P(left) or P(left)−1, and P(right) or P(right)+1.
The ancestor columns agree through t bits and the order is
strict. Thus c≥41 for y>690 by the cited finite test: otherwise
t≤7 and y≤P^7(40)=690.

The margins give the following bounds.

    z ≤ P^t(b+3),      y ≥ P^t(38),
    x ≥ P^t(a−3)       if a≥3.

Indeed b+3 and c−3 have three sites of margin from their
respective ends. Three letters have sum ≥4, so a margin of three
survives a one-site pad at every step. Use c−3≥38.

The prefix
is 1221121221 2211211221 2112122112 1121221.
It gives P²(14)≤38, P²(8)≥18, P(18)≤38 and at least
eight twos through site 15.

* **a≤10.** Then b+3≤14, so y≥P^t(38)≥P²(z). Hence
  n≤z≤y/1.49²+O(1).
* **11≤a≤14.** Then x≥P^t(8), z≤P^t(18), whence
  z≤P²(x) and y≥P(z). Thus
  n≤(1−1/1.51²)z+O(1)≤(1−1/1.51²)y/1.49+O(1).
* **a≥15.** Then λ(a)−b≥8−2=6. A separation of g≥6
  under inward padding becomes at least g+floor(g/3)−2≥g.
  Thus λ(x)−z≥λ^{t+1}(a)−ρ^t(b)≥6.
  Consequently n≤0.51x+O(1)≤0.51(y−n)+O(1).

Each coefficient of y in the resulting bounds for n is strictly
less than 0.46. The lower bound on P(y) gives the other assertion. □

## Counting twos before the second copy

Write T(u)=P(u)−u for the number of twos through u. For every
repeat of length n at cuts x<y with y sufficiently large,

    T(y−n) ≥ n + Ω(y^α),    α=log(4/3)/log(5/3).

Consequently the least cut I(n) whose next n letters have an earlier copy
is ≥ n + position of the nth two + Ω(n^α) eventually, since
T increases by at most one per site. This estimates a moving
cut **n places before the second copy**. It gives no later
witness at a specified early cut.

## Proof

Bounded n is immediate. For n≥81 we have x≤y−n.
As above use the earlier seed (a,b], t decoding steps,
z=x+n and y≥P^t(38). From the same prefix,

    P³(11)=37,   P³(5)=15,   P²(15)≤38.

If a≤7 then z≤P^t(11), so y≥P³(z). If 8≤a≤11 then
x≥P^t(5) and z≤P^t(15), so z≤P³(x) and y≥P²(z).
Thus n/y is at most

    max(1/1.49³, (1−1/1.51³)/1.49²) + o(1) < 0.325

eventually. This leaves linear slack since T(y−n)≥0.49(y−n)−O(1).

For a≥12 compare the fully padded ends, initially separated
by g=λ(a)−b. For a≥15 we have g≥6. For a=12,13,14 take
the worst case b=a+1 by monotonicity. For a=12,13,14 the gap words before first reaching width six are respectively

    12112 → 11212 → 12212
    21122
    11221 → 12211 → 22112.

Expand in alternating colours and strip one letter at each end. At width six to eight there are at least two twos. If exactly two, they occupy opposite parities. Separation at least four leaves 111 between them, and separation two would force an internal 12121, giving three singleton runs. One run of each colour is therefore doubled. At even width g, stripping loses one 2 and leaves g/2 twos. At seven, three runs of colour 2 lose nothing or four lose two sites. Thus the next width increases within two steps, reaching nine in bounded time.

The excess over eight grows by at least 4/3 per step, while
P(u)+3≤(5/3)(u+3). For a≥41 the initial excess is already
≥(a+3)/16. For the finite remaining list the delay is bounded
and n≤3·2ᵗ−2 forces t to grow with n. Since x≤Pᵗ(a), the growth estimate gives

    T(x)−n = P(x)−z ≥ 1+λ^{t+1}(a)−ρ^t(b) ≳ (x+3)^α

for sufficiently large n. Use T(y−n)≥T(x) when x≥y/2.
If x<y/2 then n≤0.51x+O(1) leaves linear slack again. □


## When the second start reaches P(x)

Let K=122112… list its own run lengths. Write P for prefix sum and T=P−id. Suppose the n letters after cut x equal those after cut y>x. Put z=x+n. For all sufficiently large y we obtain the following.

* If T(x)≤y−x≤T(z), choose **any** u between x and z with T(u)=y−x. Both arms have length at most 0.20u, namely u−x and z−u. In particular n<0.309y.
* More generally if y≥P(x) then n<0.315y. Thus every pair with n≥0.315y has y<P(x).

No omission, recurrence or growth hypothesis. These numbers use the existing eight-bit certificate and computer-assisted prefix bounds. The first assertion uses the fact that a match crossing u reads like an initial segment of K in **both directions**.

### Prefix bound in either direction

Let V=K after cut 1, beginning 22112. It is its own expansion from colour 2. Suppose the first L letters of V occur in K when read right from cut v (sites v+1,v+2,…) or left (sites v,v−1,…). Then L≤0.199v for sufficiently large v.

While L≥4, the initial 22 and 11 are complete runs, so v=P(w). In the forward case w is odd, since run w+1 is 2. In the reverse case w is even, since run w is 2. The parent read in the same direction from w begins 22. Put q equal to its matching length with V, capped at L (and at w for a leftward reading). Then q≥2 and

    L ≤ P(q+1),     L+4 ≤ P(q+4).

Indeed q matching runs have total length P(q+1)−1. At the first different run length at most one further symbol agrees before a change in just one word. If the parent ends, no further symbol is needed. The second bound uses at least one two in any three letters. For descent take the smaller of q and L−1 as new length. Both bounds still hold for this choice since P(L)≥L. At each step we retain an actual prefix placement.

After t steps the terminal cut c has its first t parities of c,P(c),… constant, equal to those of 1 (forward) or 0 (reverse). We have v=Pᵗ(c) and L+4≤Pᵗ(7) using the original L. For v>690, necessarily c≥41 by the finite test above. The eight-bit strings are pairwise distinct for cuts 0 through 40, so if t≥8 the only possible small cuts are the fixed points just named, and if t≤7 then P⁷(40)=690. Thus P⁴(L+4)≤v by P⁴(7)=34. Now use 1.499s≤P(s)≤1.501s for large s from Theorem B cited above, with 1/1.499⁴<0.199. Bounded L is harmless.

### Unzipping at u

Since P(u)=u+y−x, read outwards from u and P(u) separately on each side. Through the corresponding arm the two readings agree, while the second consists of alternating whole runs whose lengths are the first reading, truncated at the arm length. Rightwards the first colour is 1 for u even and 2 for u odd, and leftwards the opposite. A word agreeing with its own expansion this far must be a prefix of K for first colour 1, or of V for first colour 2. Indeed the first letter is the colour. After an initial 1 the next colour is forced to be 2. Once a 2 has been read the lengths read so far determine at least one additional letter, up to truncation.

Drop an initial 1 when necessary, moving the cut by one. Since y≤P(u), u grows with y. The prefix estimate on either side now gives the two bounds 0.20u. Hence y=P(u)−(u−x)≥1.299u and n≤0.40u, proving the first assertion.

### The other case

If y≥P(x) but no such u exists then y−x>T(z) since T increases by zero or one. If z≤P(x), then

    y > x + 0.499(x+n),    n≤0.501x

eventually for unbounded n, giving n<0.29y.

To cover the two earliest cuts directly, for x=1 use the forward V bound at y, giving n≤0.199y eventually. For x=0 drop the common first letter and use it at y+1, giving n≤1+0.199(y+1). We may thus take x≥2 below.

For z>P(x), use the paired descent above. At each step extend terminal doubles by the forced neighbouring letters, then decode between changes. This takes both copies down t levels to [a,b] and [c,d] of equal width at most one with c>a. Their first t parities agree. The later cut satisfies c≥41 for y>690 as y≤Pᵗ(c). Each original occurrence lies in the corresponding padded image under [s,r]↦[P(s)−1,P(r)+1]. Thus

    z≤Pᵗ(b+3),     y≥Pᵗ(38),     x≥Pᵗ(a−3) if a≥3.

Three extra letters absorb a pad at each step because their image has length at least four, retaining three letters.

Necessarily a≤11. Otherwise the self-gap P(a)−1−b stays positive under padding by the gap calculation above. This uses no maximality for starts ≥15 or the displayed noncontact cases. For clarity, at cuts 12 through 14 the singleton gaps in order start with 12112, 21122 and 11221. The first two reach width six by the hand test. The third goes to 12211 then 22112 then width six. Empty seeds are smaller. A positive gap after t steps forces z<P(x), a contradiction.

If a≤7 then z≤Pᵗ(11) and P³(11)=37≤38, giving y≥P³(z) and n<0.30y eventually. Otherwise z≤Pᵗ(15), x≥Pᵗ(5), P³(5)=15 and P²(15)=34≤38. Thus z≤P³(x) and y≥P²(z), giving

    n/y ≤ (1−1/1.501³)/1.499² < 0.315

for large z. This concludes the directional estimate. In these small-seed comparisons one can take n unbounded since bounded n already satisfies the assertion.
