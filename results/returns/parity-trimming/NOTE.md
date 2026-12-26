# Marked returns by trimming recurrent words

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** Count recurrent words of length n that occur a positive finite number of times at one starting parity. If this count is O(n^α) for a sufficiently small exponent, every sufficiently late occurrence of each fixed width has arbitrarily late copies matching any finite number of history bits. The cutoff depends on width alone.

**Status.** Conditional criterion. The required estimate on E is open.

**Disclosure.** Developed with AI research tools directed by the author. The proof received independent blind review.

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
