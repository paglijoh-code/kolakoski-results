# A growth gap for exceptional starting parities

**Author:** Johnny Paglino

*Version 2.*

**Abstract.** Let E(n) count recurrent words of length n occurring a positive finite number of times at one starting parity. Either E eventually vanishes or E(n)/n^0.9998 is unbounded. Eventual vanishing is equivalent to arbitrarily late marked copies at every precision for all but finitely many occurrences of recurrent words.

**Status.** The dichotomy is unconditional. The exponent uses a computer-assisted bound. Which alternative holds is open.

**Disclosure.** Developed with AI research tools directed by the author. The trimming proof, the equivalences and the numerical deduction received independent checks.

## Counting exceptional parities

K = 122112… gives its own run lengths. Cut x follows the first
x letters. Write P(x) for their sum, C(x) for the list of parities
of x,P(x),P²(x),… and [x,z] for the word on sites x+1 through z.
A word is recurrent if it occurs arbitrarily late in K.

Count in E(n) each distinct recurrent n-letter word for which
the number of occurrences at one parity of starting cut is
positive and finite. The other parity then occurs infinitely
often. No word occurring only finitely often contributes.

**Theorem.** Suppose 1 < a ≤ b and the sum of each sufficiently
long word of K is between a and b times its length. Suppose

    E(n) = O(n^α),       0 ≤ α < log(a)/log(b).

For every fixed width w ≥ 0 there is a cut N(w) such that **every**
[x,x+w] with x ≥ N(w) has arbitrarily late copies agreeing with
C(x) through any prescribed finite precision. The same starting
cut x works for all precisions. Copies can change with precision.

For example a=5/4 and b=7/4 work for the sum condition by grouping
triples and using that no three letters are equal consecutively.
The estimate on E is a hypothesis. The conclusion allows N(w) to grow with w. It gives no fixed cut whose entire right tail recurs and no single copy matching infinitely many bits.

## One trimming step

Take C ≥ 1 with E(n) ≤ C n^α for all positive n. For an actual
interval I of length L carrying a recurrent word let

    k(L) = ⌈C L^α⌉ + 1.

Take L large enough that 3k ≤ L. Delete k sites at both ends.
The remaining interval has arbitrarily late copies at its
actual parity. Otherwise consider the k+1 windows of length
L−k inside I. Each is recurrent and contains the entire
remainder. At the parity of this particular placement each
window occurs only finitely often, since matching that parity
matches the parity of the embedded remainder.

The windows are distinct. Equality at distance d with 1 ≤ d ≤ k
would give a d-periodic stretch of length L−k+d ≥ 3d. This
contains three consecutive copies of a nonempty word. We
use Carpi's cube exclusion for K (A. Carpi, *On repeated factors
in C^∞-words*, Information Processing Letters 52, 1994, 289–294,
also cited in [the finite counting lemma](../../discrepancy/fit-error-rate/NOTE.md#2-a-finite-lemma-with-a-count-of-new-words)).
Thus E(L−k) ≥ k+1, impossible by the choice of k.

For cuts i ≥ 1 and j ≥ i put

    F[i,j] = [P(i)−1,P(j)+1].

This pad shows the last site of run i, all complete runs between
i and j+1, and the first site of run j+1. Its letters are
determined by the parent word and the parity of i. The trimmed
interval therefore has a recurrent pad in its actual orientation.

## Iterate without losing the original source

Choose a large fixed L₀ and place the source J=[x,x+w] centrally
inside a length-L₀ interval I₀, splitting the extra length as
evenly as possible. For every sufficiently late x the word of
I₀ is recurrent, since only finitely many length-L₀ words have a
last occurrence. Take its left cut at least 3, so all future pads
start at positive cuts.

Form I_{t+1} by trimming I_t as above and then padding the
remainder. Independently keep J_t=F^t J, with **no trimming**.
Write L_t for the length of I_t, g_t for the shorter of the two
margins around J_t in I_t, and k_t=k(L_t). Whenever the lengths
in the sum condition are large enough and g_t−k_t is large
enough, the next word is recurrent, contains J_{t+1}, and

    L_{t+1} ≤ b L_t + 2,        g_{t+1} ≥ a(g_t−k_t).

Indeed both intervals receive the same outer padding offsets,
so the two new margins are exactly sums of the corresponding
remaining margin letters.

Here is an explicit induction ensuring the size requirements.
Put B=L₀+2/(b−1). The upper bound gives L_t ≤ B b^t and
k_t ≤ C B^α b^{αt}+2. The sum

    Σ_{t≥0} (C B^α b^{αt}+2) a^{−t}

is finite and o(L₀) as L₀ increases, since b^α<a and α<1.
Choose L₀ so g₀ ≥ L₀/3 and the sum is at most L₀/6. At each
stage the lower bound through the previous step gives

    (g_t−k_t)/a^t ≥ g₀ − Σ_{i=0}^t k_i/a^i ≥ L₀/6.

In particular the two remaining margins and the trimmed interval
all exceed the fixed thresholds if L₀ was chosen large enough.
Also L_t ≥ 2g_t is large enough for 3k_t ≤ L_t. This justifies
the step for all t, starting with t=0.

## Decode

Every J_t recurs by inclusion. In any late copy of a pad the
first and last changes recover the boundaries after runs i and
j in parent coordinates. They are the same change for an empty
parent. Complete intervening runs recover the word. The first
colour recovers the parity of i. To recover more digits, move
the mark at the left cut of the pad across its first letter to
the first change, corresponding to P(i). This deletes the first
digit of the parent history. Crossing a letter e at history hs,
first digit h, changes it to (1−h) T_{1+h}^e(s), where T denotes
crossing. This recursion follows by reading the e letters of run
colour 1+h one level higher. It preserves agreement to each finite
precision by induction. Thus a copy of a pad agreeing at r bits
decodes to a copy of the parent agreeing at r+1 bits.

For any fixed t decode the arbitrarily late ordinary copies of
J_t exactly t times. Their recovered starts still tend to
infinity, since P(i) ≤ 2i. They copy J with t bits, as claimed.

## A common cutoff for recurrent intervals and eventual vanishing of E

An interval has strong supply if it has arbitrarily late copies matching its initial history at every prescribed finite precision. The following are equivalent.

1. The E power hypothesis of the trimming theorem for some admissible a,b,α.
2. Every sufficiently late one-letter occurrence has strong supply.
3. There are only finitely many actual intervals [x,y] with x≥2 whose ordinary word recurs but which lack strong supply. In particular **one cutoff in x works for every width simultaneously provided the ordinary word recurs**.
4. E(n)=0 for every sufficiently large n.

Only 1 ⇒ 2 needs the trimming argument. The key to 2 ⇒ 3 is a forced extension to complete runs. Here we use the same operation for arbitrarily late copies, keeping track of the first failed precision.

For an actual interval I let d(I) be the least r≥0 for which it has only finitely many copies matching r bits of the starting history. Use ∞ if there is no such r. Then d=0 means ordinary transience, 0<d<∞ means ordinary recurrence without strong supply, and d=∞ means strong supply.

Under 2 only finitely many intervals of width zero or one with start ≥2 have finite d. Indeed a copy of a site also supplies its starting cut. Call these finitely many intervals the seeds. Ignore seeds of depth zero for the moment.

Take I=[x,y] with x≥2, y−x≥2 and 0<d(I)<∞. Write λ=P−1, ρ=P+1 and choose u,v by

    λ(u) ≤ x < λ(u+1),       ρ(v−1) < y ≤ ρ(v).

Here u≥2 and v≥u since ρ(u−1)≤λ(u)+1<y. As P has gaps one or two, x is λ(u) or P(u), and y is ρ(v) or P(v). In the second left case the word begins with a double, and in the second right case it ends with one. Thus any missing exterior letter of [λ(u),ρ(v)] is forced at every late copy by the absence of triples. Crossing that common exterior letter on the left is bijective at fixed precision, so extending or restricting preserves agreement. This holds also when the two doubles are the same double.

For each r≥0, arbitrarily late r-bit copies of I therefore exist exactly when arbitrarily late (r+1)-bit copies of [u,v] exist. Indeed extend as above, then decode the pad. Conversely pad the parent and restrict it. Starts escape to infinity in both operations since P is strictly increasing with P(t)≤2t. In particular the parent is recurrent and

    d([u,v]) = d(I)+1.

The parent width is strictly smaller. The pad adds two letters to the sum of the parent letters, and at most two letters have been removed. If both were removed, a complete double contributes at least one more than the parent width. Iteration ends at a seed J after j steps with d(J)=d(I)+j. Thus j<d(J). At each reverse step the interval is the pad with zero or one letter omitted on each side, giving at most four choices. Each seed has finite depth and contributes only finitely many intervals. This proves 3, without a finiteness assumption on the set of histories.

For 3 ⇒ 4 each word counted in E contributes an occurrence at its exceptional parity with d=1. Starts ≥2 are covered by 3. At cuts 0 and 1, if K is nonrecurrent both starting words are transient for all sufficiently large lengths. Indeed arbitrarily long recurrent words after cut 1 would restore the initial 1 before the double 22 at every late copy, giving recurrence of K. If K is recurrent, each prefix has arbitrarily late copies at even cuts. To see this, take late copies of a prefix long enough to include 12211 and to display the first n complete runs and the first letter of the next run. The initial 1 must start a run, since a preceding 1 would give 112211 and hence three consecutive lengths 2. Reading those runs gives the prefix of length n at an even parent cut. Using n+1 and shifting once also gives the actual parity at cut 1. This disposes of both exceptions. Finally 4 ⇒ 1 uses α=0 and the elementary growth band in the trimming theorem.

In particular the result also applies at every sufficiently late occurrence of a recurrent finite record with its own true history. It does not make all ordinary words beyond a common cutoff recurrent. That stronger statement would give a recurrent suffix.

## A one-way comparison at different lengths

Let F(n) count distinct length-n words occurring a positive finite number of times in total. Then for each n≥1,

    E(n) ≤ 1 + F(2n+2).

Choose one exceptional-parity occurrence per word. At most one selected start is zero. Pad each remaining occurrence once. The padded ordinary word is transient since arbitrarily late copies would recover arbitrarily late copies at the exceptional parity. Extend each on the right to length 2n+2. It stays transient. The first n+1 changes of an extended word locate exactly the original pad boundaries and its n complete internal runs, recovering the original n-letter word. Thus the extension is injective on the selected words. The same bound works with ⌊bn⌋+2 for all sufficiently large n under the sum hypothesis. For F(m)≤Cm along an unbounded sequence take n=⌊(m−2)/2⌋ and extend directly to m. This comparison gives only a linear estimate on those n, short of the E hypothesis.

## The growth gap

[Theorem C on all smooth words](../../density/density-bound/NOTE.md#5-every-smooth-word) bounds the absolute difference of the letter counts by 0.0001n+2769. The mean letter therefore differs from 1.5 by at most 0.00005+1384.5/n. For n≥277,000,000 we may take a=1.499945 and b=1.500055.

Using natural logarithms, log(b/a)≤(b−a)/a<0.00008 and log b>0.4, the latter by log x≥2(x−1)/(x+1) for x≥1. Hence log a / log b>0.9998. If E(n)/n^0.9998 is bounded, the equivalence above gives eventual vanishing. Otherwise the ratio has infinite upper limit. No lower limit is asserted in that case.
