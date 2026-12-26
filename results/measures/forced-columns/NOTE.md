# When one ordinary word determines a whole parity history

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** Suppose an ergodic law fixed by run-length reading gives positive mass to a word whose exchange occurs only finitely often. At unbounded lengths carrying a word of mass at least a fixed multiple of reciprocal length, every sufficiently late occurrence of that word has the same complete starting history, once the length is large enough.

**Status.** Conditional results. The hypotheses have not been established for K. No particular early returning cut is identified.

**Disclosure.** Developed with AI research tools directed by the author. The component proofs received independent blind review. No numerical input is needed.

## Setting

K starts 122112 and lists its own run lengths. The cut x follows x letters, P(x) is their sum and C(x) lists the parities of x,P(x),P²(x),… . A word of width d at cut x occupies sites x+1 through x+d. Its full expansion lies between P(x) and P(x+d) and starts in colour 1+(x mod 2). The two-sided hull X_K consists of rows all of whose finite words occur arbitrarily late in K. Reading lengths of complete runs at a run start preserves the hull, since one can copy a list of runs together with a framing letter on each side.

Crossing a letter e sends a column with first bit i and tail r to (1−i) followed by the result of crossing 1+i exactly e times on r. This follows from the run rule. It is a permutation at each precision by induction, since the new leading bit determines the old one.

Write μ[V] for the probability of seeing V at the origin. The derivative D of a shift-invariant probability law reads run lengths conditional on a run start at the origin. Suppose μ on X_K is shift-ergodic and Dμ=μ. Assume there is a word W with μ[W]>0 and only finitely many occurrences of its letterwise exchange in K, possibly zero. Write b for the mean letter of μ.

**Claim.** Suppose for a fixed δ>0 and unbounded n there is a word V_n of length n with μ[V_n]≥δ/n. For every sufficiently large such n, **all sufficiently late K occurrences of V_n have exactly the same entire starting column** C(x)=(x,P(x),…) mod 2. There are arbitrarily late such occurrences. Neither natural frequencies nor a rate of approach to μ is needed.

## Conditioning on run starts

Use B_j for the event that the origin is a run start through j derivations. By induction μ(B_j)=b^{−j} and a row sampled under μ conditioned on B_T gives aligned rows Y₀,…,Y_T in expansion order, Y_j having law μ conditioned on B_j. Indeed Dμ=μ and run starts have density 1/b by the mean return time. This is just the tower paragraph of [Biased fixed laws, §4](../biased-fixed-laws/NOTE.md), which needs neither bias nor regularity.

More explicitly, if R is the run-start event and r is the derivative there, then B₀ is the full space and B_{j+1}=R ∩ r⁻¹B_j. For every event A, μ(B_{j+1} ∩ r⁻¹A)=μ(B_j ∩ A)/b. Thus start at Y_T conditioned on B_T and take successive derivatives down to Y₀.

Let G_n mean that a copy of V_n has its centre within n/12 of the origin. These placements are disjoint for large n by the spacing argument below. There are at least n/6−1 ≥ n/7 available starts for n≥42. Hence μ(G_n)≥δ/7 and μ[V_n]=O(1/n). Under one horizontal shift G_n changes by measure at most 2μ[V_n]. Thus for every fixed j,

    μ(G_n | B_j) = μ(G_n) + o(1).

Indeed in the joint probability replace the indicator of B_j by the average of its first M shifts, with error o(1) at fixed M by almost invariance of G_n. That average tends in L¹ to μ(B_j) by ergodicity. Take n large first and then let M grow.

## Two aligned occurrences

Fix T so that (1+⌊T/6⌋)δ/7>3. In expectation more than two rows among 0,6,12,… through T have G_n for all large n in the chosen set. With probability tending to one, every row has a whole W within distance n/8 of the origin, by ergodicity, fixed conditioning and the finite number of rows. The count of rows is bounded independently of n, so one sample has the W property and two such visits to G_n, separated by d≥6 levels.

The earlier copy contains at least n/3 letters on each side of the aligned origin. Each margin of length m gains at least ⌊m/3⌋ letters under full expansion, by absence of 111. In fact the excess over two grows by a factor at least 4/3. After six levels each margin is at least 2+(4/3)^6(n/3−2), exceeding 7n/12+1 for n≥42. Thus every intermediate image through age d contains W, and the d-image contains the whole later V_n at some fixed offset. The finite tower used here consists of words of X_K.

## Forcing all bits

Take any K occurrence of V_n past the final exchanged W, with starting cut at least 3. The two possible full expansions differ by exchange. At each of the first d steps the one containing the indicated W is forced, since the other would put its exchange later in K. These first d column bits are therefore common to every such occurrence. If p bits are common, apply that fact to the embedded copy at the fixed offset. Crossing the fixed intervening letters transports its p bits bijectively back to the beginning of the d-image, whose column is the original one with d bits removed. This gives d+p common bits. Induction proves the claim. Positive μ-mass ensures occurrence in X_K, so arbitrarily late in K. □

## Spacing of long copies

Every row of X_K is smooth, meaning that all its iterated run-length readings stay on the alphabet {1,2}. A smooth two-sided word has no constant triple or alternating five, the latter because the three interior runs would give 111 in its derivative. Suppose any such word has a factor of period p ≥ 2 and length at least 6p−7. Choose p minimal over the smooth shift. Period 2 is excluded by the preceding prohibitions, so p ≥ 3. Keep exactly 6p−7 sites. The periodic extension contains every length-five pattern it exhibits already inside that factor, since 6p−7 ≥ p+4. Thus its circular run count q per period is even with 2 ≤ q < p, and the run lengths have no 111.

On a circle of six periods mark the seven omitted sites and the two endpoints of the retained factor. These nine consecutive sites touch at most seven runs. Touching eight would include six whole middle runs of total length at least eight plus one site at each end. The untouched consecutive runs are therefore at least 6q−7 in number. Their two boundaries are witnessed within the factor, so the actual derivative has a factor of period q of length at least 6q−7. This contradicts minimality. Period 1 at the lengths in question is excluded by no triples. In particular two equal length-n windows at positive distance p ≤ n/6 would give a factor of length n+p and period p, which is impossible for large n.
