# A root against its next padded image

Let [a,b] be any maximal supplied root, a≥6, b=a+d with d=0 or 1.
Let x_i=ρⁱ(b), y_i=λⁱ⁺¹(a), and g_i=y_i−x_i. Stop at the first
g_i≤0. This compares consecutive images of the same root even when
other maximal intervals lie between them. No assumption on the number
of defects, other roots, or branching is needed.

**Result.** If there is contact, or even if the positive parts of
the self-gaps are bounded, the root belongs to

    [6,6] [7,7] [7,8] [8,8] [8,9] [9,9] [10,11] [11,12].

Conversely the endpoint traces in [the exceptional-start and contact certificates](../meeting-defects/NOTE.md#completeness-of-the-check) give contact in each of
the eight geometric cases, without asserting existence as supplied
roots. Thus no such root has forever positive bounded self-gaps.

## Proof

For positive gap word K(x_i,y_i], expand into alternating runs starting
with 1 for x_i even and 2 for x_i odd, then strip one symbol from each
end. The new gap is g_i plus the count of twos minus two. Once at
least six, gaps grow unboundedly. Indeed 111 is absent, so there are
at least two twos, and from nine onwards at least three. If there
are exactly two at width six to eight, they occupy opposite parities.
Separation ≥4 leaves 111 between them, and separation two forces both
internal and hence 12121, impossible by the three singleton runs.
Thus one run of colour 2 is doubled. For even width g exactly one
symbol 2 is stripped, leaving g/2 twos. For seven either three runs
of 2 lose nothing or four lose two symbols, again leaving at least
three twos. This is the gap argument in [the gap calculation](../one-defect/NOTE.md#widths) and uses no supply.

Write T(a) for the number of twos through a. Then g_0=T(a)−1−d
is positive. In the prefix from the one-root gap argument

    1221121221 2211211221 2112122112 1121221

the seventh and eighth twos are at 12 and 15. Thus d=0 requires
6≤a≤11, and d=1 requires 6≤a≤14. In the latter case a=6,9,14
fail the unequal exterior letter test K_a≠K_{a+2}. Indeed at high
enough precision a singleton witness must reverse both exterior
letters by maximality and bijective transport over a common letter.
Equal flanks would produce a triple at one occurrence.

Besides the eight listed roots only the four rows below remain.
The number following @ is the left cut. Every last word has length
five and three twos, so the very next gap has length six.

    [10,10]  2211@10 → 1221@16 → 2211@25 → 2112@38
                      → 1212@58 → 2212@88 → 12212
    [11,11]  21121@11 → 21211@18 → 12112@28 → 22121
    [12,13]  12112@13 → 11212@21 → 12212
    [13,14]  21122

For the longer row, P(25)=37 and P(37)=55. Run 26 gives K₃₈=2,
so P(38)=57. The number of twos through 57 is the sum of even-index
run lengths through run 38, namely 8+7+8+6=29 grouped by tens.
Run 39 starts with 1, hence P(58)=58+29=87. All other required
sums are within the displayed prefix. This proves necessity by hand.

For the converse only the previously recorded endpoint traces are
needed. In the order listed, the contact pairs (x_i,y_i) in [the exceptional-start and contact certificates](../meeting-defects/NOTE.md#completeness-of-the-check)
are (16,16), (28,28), (13,13), (33,33), (24,23), (994,994),
(43,42), (72,71). In particular the long ninth-cut trace is taken
as given. Once g_i≤0, monotonicity gives g_{i+1}≤−2. The assertion
about boundedness refers to the positive parts. The signed gaps
after contact diverge to minus infinity since g_{i+1}≤g_i−2 there.
