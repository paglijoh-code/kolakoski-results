# No affine trend: P(n) − βn is unbounded for every real β

**Author:** Johnny Paglino

**Abstract.** Let K = 1,2,2,1,1,2,1,2,2,1,… be the Kolakoski sequence and P(n) = k₁ + … + k_n the sum of its first n terms. We prove that for every real β the residual P(n) − βn is unbounded; equivalently, the count of 2s has unbounded discrepancy about every line. For β = 3/2 this is the range theorem (../range-theorem). For β ≠ 3/2 a bounded error would let every window of K determine the parity of its position; the resulting window substitution forces β to be a Pisot number, and no Pisot number lies in the band [1.499, 1.501] that Chvátal's density bound allows. A second, stronger statement (Part II) says that the logarithmic moments of the increments of P − βn, of P^q − (3/2)^q n, and of P minus certain oscillating trends, diverge. Part II is complete in the form given for the one-step cases (q = 1, linear and oscillating trends) at the level of detail of the refereed text, whose measure-theoretic passages are partly sketched; the case q > 1 (iterated returns) is a sketch.

**Status:** Part I (Theorem 1): proved; independently refereed (blind); computations rerun; relies on one imported computation (Chvátal) and one imported list (Hare–Mossinghoff). Part II (Theorem 2): refereed with no error found; the case q > 1 is sketched, and the construction of the limiting tower is described only briefly (see the Status note at the start of Part II).

**Disclosure:** This result was discovered with AI research tools, directed by the author. The proof was checked by an independent blind AI referee and all computations were rerun.

---

## Notation and imports

K = k₁k₂k₃… (k₁ = 1; the runs of K alternate between the letters 1 and 2, starting with 1, and run i has length k_i). P(n) = k₁ + … + k_n, P(0) = 0, so P(n) = n + #{i ≤ n : k_i = 2}. The *expansion* of a word k_{a+1}…k_b is the word K(P(a), P(b)] formed by runs a+1,…,b; run i has length k_i and letter 1 for i odd, 2 for i even. It is determined by the word and the parity of a; the two parities give *complementary* words (letters 1 ↔ 2 swapped) of the same length ℓ = k_{a+1} + … + k_b.

Imports.
- **[Ch]** V. Chvátal, *Notes on the Kolakoski sequence*, DIMACS Technical Report 93-84 (1993), computer-assisted: the upper density of 1s and the upper density of 2s in K are both less than 0.50084 (u₂₂ = 616904/1231743 ≈ 0.500838). Chvátal's bound is for 22-feasible sequences; K is one. Nilsson (Acta Phys. Polon. A 126 (2014), 549–552) gives a sharper bound (about 0.50008); only Chvátal's is used. *(Referee remark: the argument needs the bound at about this precision. The Pisot number 1.501595 below lies only 0.0006 above the band, so a density bound such as 0.5016 would not suffice.)*
- **[HM]** K. G. Hare and M. J. Mossinghoff, *Negative Pisot and Salem numbers as roots of Newman polynomials*, Rocky Mountain J. Math. 44 (2014), 113–138, equation (2) on pp. 116–117: every Pisot number below the golden ratio is a root of a polynomial in one of the three families listed in Step 7 below. (The reviewer could not open this paper; the three families were checked to reproduce the classical list of the smallest Pisot numbers exactly, and an independent brute-force search in degree ≤ 6 agrees. The exact page pointer is unverified.)
- **[R]** The range theorem (../range-theorem): the height h(n) = #2 − #1 of K in the first n terms is unbounded. Since P(n) = (3n + h(n))/2, P(n) − 3n/2 = h(n)/2 is unbounded.

# Part I. The headline theorem

**Theorem 1.** For every real β, sup_n |P(n) − βn| = ∞.

*Consequence (also proved below).* If K has a limiting frequency of 2s, whatever its value, then the discrepancy about its own trend line is unbounded. The theorem does not decide whether the frequency exists or equals 1/2.

## Proof

Suppose |P(n) − βn| ≤ C for all n.

**Step 1 (the slope).** Then (number of 2s up to n)/n = (P(n) − n)/n → β − 1 and the density of 1s is 2 − β. Both are upper densities, so by [Ch] β − 1 < 0.50084 and 2 − β < 0.50084: β ∈ (1.49916, 1.50084) ⊂ [1.499, 1.501].

**Step 2 (β = 3/2).** Excluded by [R]. From now on β ≠ 3/2.

**Step 3 (windows determine their phase).** For a < b, |P(b) − P(a) − β(b−a)| ≤ 2C ("interval sums are within 2C of β times the length"). Fix L with L|β − 3/2| > 2C. Let w = K(a, a+L]. Its two possible expansions are complementary, of common length ℓ = (sum of w) ≥ L, and have letter sums s and 3ℓ − s. If both were within 2C of βℓ, then adding |s − βℓ| ≤ 2C and |3ℓ − s − βℓ| ≤ 2C gives 2ℓ|3/2 − β| ≤ 4C, i.e. ℓ|β − 3/2| ≤ 2C, contradicting ℓ ≥ L. So at most one expansion of w can occur in K: **every length-L word occurs in K only at positions a of one parity.**

**Step 4 (the window substitution).** Take the length-L forward windows K(a, a+L] of K as letters (finitely many, each with its unique parity by Step 3). Define τ on windows: the window at position a maps to the list of windows at positions P(a), P(a)+1, …, P(a+1) − 1 (the positions of the first run in the expansion). This list has k_{a+1} ∈ {1,2} elements, depends only on the window (by Step 3), and the windows fit: the second child needs ℓ ≥ L + 1, which holds when k_{a+1} = 2 because then ℓ ≥ L + 1. So τ is a well-defined non-erasing substitution with one or two children per letter; the infinite list of windows of K is a fixed point of τ. Write π for the projection to the first letter of the window. Then π(τⁿ(v)) spells a factor of K for each iterate, and |τ(v)| = (sum of the projected letters of v). (A finite check of this on K is `code/window_check.py`.)

**Step 5 (two returns of equal length).** Let G be the finite directed multigraph with one edge for each child of each letter. G has a vertex w with two distinct paths back to w of the same positive length h. Indeed, otherwise every strongly connected component containing a cycle is a simple cycle (in the multigraph sense: a letter with two equal children has two edges), and then the number of paths of length n from a vertex grows only polynomially in n (boundedly many transitions between components, and only a choice of circuit counts). But expanding the first two letters of the fixed list for n steps produces P^n(2) windows, and P^n(2) grows exponentially because P(m) ≥ m + ⌊m/3⌋ and P(2) = 3. In a component that is not a simple cycle, choose a vertex with two distinct outgoing edges inside the component, complete the two returns, and equalize their lengths by repetition.

Let w and h be as above. In τ^h(w) the two returning occurrences of w are preceded by words A and AU, where U is nonempty and begins with w.

**Step 6 (the prefix argument).** Let F(v) = (sum of the projected letters of v) − β|v| for a word v of windows. F is additive under concatenation, and by Step 4, for a prefix of π(τⁿ(·)) that is an interval of K, |F| ≤ 2C. In τ^{hk}(w) one may choose, at each of k successive returns, either occurrence (prefix A or AU, with τ^{hj} applied at depth j); all choices are independent and each ends at a marked copy of w. The same holds after applying τ^s to the whole word, for 0 ≤ s < h. The prefix before the final marked w is a concatenation of τ^{hj+s}(A) or τ^{hj+s}(AU), j = 0,…,k−1. Since every such prefix is an interval of K, its F-value lies in [−2C, 2C]. The difference between the maximum and the minimum of F over all choices is exactly

  Σ_{j<k} | F(τ^{hj+s} U) | = Σ_{j<k} | d_{hj+s+1} − β d_{hj+s} | ≤ 4C, where d_n = |τⁿ U|.

This holds for every k and every 0 ≤ s < h, so Σ_n |d_{n+1} − β d_n| < ∞ and **d_{n+1} − β d_n → 0**. Moreover d_n → ∞: U begins with w, so τ^{hn}(w) contains at least 2ⁿ copies of w (and d_n ≥ 2^{⌊n/h⌋}).

**Step 7 (β is Pisot).** Let M be the integer incidence matrix of τ. Then d_n = 1ᵀ Mⁿ u for an integer vector u, so d_n has a rational generating function and is eventually a sum Σ_μ p_μ(n) μⁿ over eigenvalues μ (algebraic integers), with polynomials p_μ. The difference e_n = d_{n+1} − β d_n tends to 0, so every term with |μ| ≥ 1 in e_n must vanish. (To see this: take the largest modulus and, among those, the largest degree, normalize by their growth, and average the squared modulus over n to separate distinct unit phases; repeat.) For μ ≠ β the polynomial μ p_μ(n+1) − β p_μ(n) has leading coefficient (μ − β)·lead(p_μ) ≠ 0 unless p_μ = 0; for μ = β it equals β(p_β(n+1) − p_β(n)), which vanishes only if p_β is a constant. Since d_n → ∞, the term for β is present with a nonzero constant coefficient: **β is an eigenvalue of an integer matrix, hence an algebraic integer, and d_n = c βⁿ + (terms with |μ| < 1)**, with c ≠ 0. β is not an integer (it lies in [1.499, 1.501]), so its degree is at least 2. The generating function of d has rational coefficients, so its pole at 1/β has Galois conjugates among its poles with nonzero coefficients; therefore every other conjugate of β occurs in d_n and has modulus < 1. **So β is a Pisot number.**

**Step 8 (no Pisot number in [1.499, 1.501]).** By [HM] eq. (2), every Pisot number below the golden ratio is a root of x^r(1 + x − x²) = 1 or x^r(1 + x − x²) = x² − 1 (r ≥ 1) or of x⁶ − 2x⁵ + x⁴ − x² + x − 1 (after removing harmless factors at ±1). On [a, b] = [1.499, 1.501] (all inequalities in exact fractions, `code/pisot_check.py`, `code/identities_check.py`):
- for x > 1 and 1 + x − x² > 0 (true on [a, b]), g_r(x) = x^r(1 + x − x²) increases in r. For r ≤ 3: g_r(x) ≤ g₃(x) ≤ b³(1 + a − a²) < 1 < a² − 1 ≤ x² − 1, so there is no root in either family;
- for r ≥ 4: g_r(x) ≥ g₄(x), and g₄ is decreasing on [a, b] (derivative x³(4 + 5x − 6x²) < 0), so g₄(x) ≥ g₄(b) > b² − 1 ≥ x² − 1 > 1, so again no root in either family;
- the sextic is negative on [a, b] by termwise bounds.

(Margins: 0.148 at r = 3; **0.0058** at r = 4, the closest call; 0.371 for the sextic. The nearest Pisot number above the band is 1.501595, the root for r = 4 in the second family.) Hence no Pisot number lies in [1.499, 1.501], contradicting Step 7. ∎

*Independent confirmations.* Sturm root counts show no root in [1.499, 1.501] for r ≤ 80 in both families and for the sextic; the three forms reproduce the classical list of the smallest Pisot numbers (1.324718, 1.380278, 1.443269, 1.465571, 1.501595, 1.534158, …); a brute-force search over all 32.6 million integer polynomials of degree ≤ 6 that can have a Pisot root ≤ 1.501 finds none in the band (`code/pisot_check.py`). Degrees ≥ 7 rest on [HM].

**Corollary.** No bounded strip about any affine line contains the graph of P. If the density of 2s exists (and necessarily lies in Chvátal's window), the discrepancy about its own trend is unbounded. This is a necessary property of any such limit; it leaves the existence of the limit undecided and gives no rate.

---

# Part II. Unbounded logarithmic moments (stronger statement)

**Status of Part II.** This part is the refereed text of a longer argument. The referee found no error in II.3, II.4, II.5, II.7, II.8 and in the q = 1 cases, and filled several measure-theoretic passages by hand without finding an obstruction. Two things are *not* fully written out: (a) **the case q > 1 (II.6) is a sketch**: three estimates are asserted and not proved (the cost bound for the U-centres in a row, uniformity in j of the predictor error, and consistent versions of the conditional phase vector under all shifts); (b) the construction of the limiting tower (countably many rows, independent anchors, exact translation invariance) is described in a few sentences. Nothing in Part I depends on Part II, and the q = 1 linear and oscillating cases do not use II.6. Part II needs Chvátal's bound ([Ch]) and the Pisot list [HM] exactly as in Part I, and the range theorem [R] for the idea of matching windows.

## II.1. Statements

Index K=122112… from one. Let $P(n)=\sum_{i=1}^n K_i$, $P(0)=0$, and write $P^q$ for composition. Let n have the logarithmic law
$${\mathbb P}_X(n=t)=1/(t H_X),\quad 1\le t\le X,\quad H_X=\sum_{t=1}^X1/t.$$
Let V be uniform on 1 through M independently. Write $\Phi(z)=\log^3(2+|z|)$. All logarithms are natural unless indicated.

**Theorem 2.** In each of the following cases,
$$\lim_{\min(X,M)\to\infty}{\mathbb E}_{X,M}
       \Phi\big(E(n+V)-E(n)\big)=+\infty.                      \tag{1}$$

* **Rational return.** $E(t)=P^q(t)-(3/2)^q t$, for every fixed integer $q\ge1$. *Complete at the level of detail of this note for $q=1$; the case $q>1$ is sketched (II.6): three estimates asserted there are not written out.*
* **Linear trend.** $E(t)=P(t)-\beta t$ for every real β. The conclusion is uniform over β, so β may even be fitted separately for each X,M.
* **Oscillating trend.** $E(t)=P(t)-f(t)$, where f is a fixed nonlinear real-analytic function on the positive reals, $f(\rho t)=\rho f(t)$ for some $\rho>1$, $1<f'<2$, and there exist $1<\beta<2,\ K_0\ge1$ with
$$K_0^{-1}\beta^j\le(f^j)'(t)\le K_0\beta^j
 \qquad (j\ge0,\ t>0).                                         \tag{2}$$

The first case at q=2 says that the increments of $4P^2(n)-9n$ have unbounded logarithmic moment, not merely that an affine approximation to P is impossible. A bounded two-step error by itself would allow very large one-step oscillations for more general maps.

**Corollaries.**

1. In all cases $\mathbb E_X\Phi(E(n))\to\infty$. In the linear case this holds uniformly even after adding an arbitrary constant to the fitted line. Indeed, from any bounded subsequence take $M=\lfloor\log X\rfloor$ and sample n only through $\lfloor X/2\rfloor$. For t=n+V>2M its probability is $O(1/(t H_X))$. For n≤2M bound the difference directly by the Lipschitz constant times M, so its contribution is $O((1+\log M)^4/\log X)=o(1)$. Use $\Phi(a-b)\le C(\Phi(a)+\Phi(b))$. For variable slopes in a bounded affine-fit subsequence the slopes are bounded, as is seen by choosing two good points in widely separated logarithmic bands, or by the argument below.
2. In particular no bounded strip about **any** affine line contains the graph of P. Any existing frequency, biased or balanced, has fluctuations that pass this test. The q=1 centered special case improves the qualitative unbounded-range conclusion by detecting a growing averaged moment. There is no explicit growth rate here.
3. A natural oscillating candidate is $C(x)=x(1+\epsilon\cos(\pi\log_{3/2}x))$ and $f=C^{-1}((3/2)C)$ with small positive ε. This f satisfies (2) by the derivative ratio formula and $f^2(x)=9x/4$. An integer map within bounded distance of it has bounded two-step error by Lipschitz continuity. Both routes exclude K. Condition (2) also includes analytic changes of clock with unrelated logarithmic periods, for which no iterate need be a dilation.

4. One may add an unbounded correction a(n) to the fitted profile if its increments tend to zero, while still ruling out bounded residual error. Indeed for each fixed M take X sufficiently large that the mean log-cube cost of the correction difference is bounded by an absolute constant, using the vanishing increments for the tail and the vanishing logarithmic weight of the fixed initial segment. Diagonalize as M grows. This contradicts (1) if the remaining error is bounded. In particular even adding a fixed multiple of $\sqrt n$ to a straight line cannot leave a bounded residual. Irregular errors of square-root size are a different matter.

**Limitations.** A divergent log moment can be caused by a small fraction of large errors. This theorem does not imply escape in probability. A nonzero limiting bias with a growing error, or an oscillating trend with growing noise, is not ruled out. No packing, occurrence, or uniform-growth hypothesis is assumed.

## II.2. Mechanism and setup for a contradiction

Assume a sequence X,M tending to infinity on which the expression in (1) stays bounded. Write $G=P^q,\ E=G-f$, taking q=1 except in the first case. In the rational case $f(t)=\beta t,\ \beta=(3/2)^q$ and the upper restriction β<2 is not used. In the linear case a sequence of fitted slopes leaving every bounded interval is impossible since $1\le(P(n+V)-P(n))/V\le2$. Pass to a subsequence with slopes tending to β, allowing E and f to use those varying slopes before taking limits. The local limit will use the limiting β. Affine intercepts drop out of (1). To justify the bounded-slope remark in Corollary 1, a uniform bound on the expected log moment of the fitted residual puts its absolute value below some fixed constant outside logarithmic mass less than 1/10. The bands $[X^{1/5},X^{2/5}]$ and $[X^{3/5},X^{4/5}]$ each contain a good point, forcing bounded slope.

The self-reading rule supplies two facts. The image under P of a cut interval spells the alternating runs whose lengths are the letters of the interval. It is determined by that word and the starting parity. Moreover the two possible orientations are complements, so the sum of their letters differs in sign about 3/2 times their common length. Whenever the expansion's next mean is distinguishable from 3/2, this identifies the parity. The second assertion will recover many successive phase bits **without paying one bit for each in a count**.

The proof uses the matching-window idea in the range theorem (../range-theorem). The new ingredients are a stationary random centering, a cost estimate for exceptions, a trigonometric count for nonintegral slopes, and a separate obstruction for algebraic slopes. Randomness only samples existing positions and offsets. There is no assumed phase independence.

## II.3. Horizontal limits and transport

Take subsequential limits of the random real arrays
$$Z^{(0)}(r)=E(n+r)-E(n+V),\quad r\in\mathbb Z,$$
ignoring undefined negative indices by any fixed convention. These exist in the product topology after passage to a subsequence: the zero coordinate has bounded Φ moment and all arrays are uniformly Lipschitz in r. Call the limiting law μ. It is shift invariant. Indeed moving n by a fixed integer d and V by −d preserves the anchor and changes the sampling law in total variation by o(1). In particular
$$\int\Phi(Z(0))\,d\mu<\infty .$$

We need $E(n)/n\to0$ in probability under the logarithmic sampling along the subsequence. For fixed positive h,
$$\limsup_X {\mathbb E}_X \Phi(E(n+h)-E(n))\le C$$
with C independent of h: the difference is bounded for fixed h and its limit is the difference of two μ coordinates. Uniform Lipschitz continuity and splitting at $\epsilon h$ therefore give
$$\lim_{h\to\infty}\limsup_X {\mathbb E}_X |E(n+h)-E(n)|/h=0.$$
Now $\sum_{y=1}^n(E(y+h)-E(y))=hE(n)+O(h^2)$, uniformly for the profiles under discussion (take $f(0)=0$). Divide by hn and log-average. The coefficient of the absolute difference at y is at most $2/(h y H_X)$. This proves the claim in L¹ as well. In the linear case the limiting β must lie in [1.499,1.501] by Chvátal's bound [1] (upper densities of 1s and of 2s below 0.50084, so $\beta\in(1.49916,1.50084)$). This gives (2) in the linear case, with the limiting f.

If A is any fixed iterate of G then $A(n)$ is strictly increasing and $n\le A(n)\le 2^{qj}n$ for the jth iterate. Its logarithmic law is bounded by $2^{qj}$ times the original law up to a tail of mass o(1) at fixed j. Thus the preceding o(n) statement can be used at every such argument. By induction, for every fixed j,
$$G^j(n)=f^j(n)+o_{\mathbb P}(n),                                 \tag{3}$$
now using the limiting f. For nonlinear f, $\theta=\log n\bmod\log\rho$ tends to uniform measure on the period circle by logarithmic sampling. Let
$S_j=(f^j)'(e^\theta)$ and $r_j=S_{j+1}/S_j$. In the linear cases use $S_j=\beta^j$. Then $r_j$ is the limiting local slope at row j. This follows from (3), periodicity of the derivative in log coordinates, and the mean value theorem for bounded offsets.

Take a simultaneous subsequential limit for all fixed rows, including θ when applicable, the local K words, and the arrays
$$Z_j(r)=E(G^j(n)+r)-E(G^j(n)+V),\qquad
 Y_j(x)=G^j(n+x)-G^j(n),\quad x,r\in\mathbb Z .$$
From this point on these denote the limiting arrays. For each j use a separate independent copy of V as its anchor, with V at row zero. Include the local binary words and the marks giving the starting parities through q expansions at every cut. Take μ to include these marks and words as well. The maps $Y_j$ are increasing integer maps with $Y_0(x)=x$. Their fixed coordinates are bounded uniformly in X for fixed j,x. The following transport estimate gives the needed tightness of the other arrays. In the limit, for every fixed j,x the law of $Z_j$ shifted by $Y_j(x)$ is dominated by
$$C_1\beta^j\mu,                        \tag{4}$$
with $C_1$ independent of j,x. Indeed before passage to the limit the center is $y=G^j(n+x)$. By (2),(3), $y\le 2K_0\beta^j n$ except on a set of probability o(1) for each fixed j,x. The map from n to y is injective. In the conditional sampling of V we can recenter the anchor at y by shifting V by an integer of magnitude at most $2^{qj}|x|$, at total variation cost o(1). Compare weights $1/n\le 2K_0\beta^j/y$, dropping y>X at cost o(1) by the fixed-factor tail estimate. This proves (4) first against bounded continuous tests and then as measure domination. It works for any fixed integer shift of the row as well.

The limiting arrays satisfy simultaneously for all integers x,y
$$Y_{j+1}(x)-Y_{j+1}(y)=r_j(Y_j(x)-Y_j(y))
                +Z_j(Y_j(x))-Z_j(Y_j(y)).                       \tag{5}$$
The words in these intervals expand exactly as in K. More explicitly, for any two offsets u<v in row j the Z-difference is the q-fold expansion length of the row segment from u to v, with its recorded phase, minus $r_j(v-u)$. These assertions involve only finitely many coordinates at a time. No uniform-in-j replacement in (3) is made.

## II.4. A center that costs little information

Fix a small failure tolerance δ. For B large and every fixed m,x the following good event has probability at least $1-2\delta$ (one tolerance δ for each of the two endpoints):
$$|Z_j(Y_j(z))|\le b_j=B\beta^j/(1+j)^{3/2}
       \quad\text{for all }j\ge0,\qquad z=x,x+3m.               \tag{6}$$
Here and below all probability estimates refer to the limiting arrays.

**First failure argument.** It suffices to treat a single z. The probability of first failure at j is independent of the input index z. Translation of n by z costs o(1) in total variation, and the changes of anchors at the finitely many rows can be handled in the marginal laws. Use the independent anchors of II.3. Conditional on n the bounded recenterings at each of finitely many rows now have joint total variation cost o(1). This proves exact input translation invariance of the finite lists of marked coordinates in the limit.

If z and z′ have passed through row j−1, solving (5) gives
$$\left|(Y_j(z')-Y_j(z))/S_j-(z'-z)\right|
      \le\sum_{i<j}2b_i/S_{i+1}\le C_2 B.                      \tag{7}$$
Consequently for starts among $0,\ldots,T-1$ first failing at j, intervals of radius $c_2 b_j$ around their images have multiplicity $O(B)$ by (7). Choose $c_2>0$ small enough that throughout each such interval $|Z_j|>b_j/2$. Take B so large that each contains at least $c_2 b_j$ integers.

To use this multiplicity bound one needs a spatial average over an interval of length $O(\beta^j T)$, not the crude domination (4) separately at every location. For fixed j, the law of the whole row $Z_j$ is absolutely continuous with respect to μ but its ergodic component can be size-biased. We spell out the needed bound below.

**Mass of a full row segment.** For nonnegative measurable functions w on a pointed row and any fixed integer T,
$${\mathbb E}\sum_{r=0}^{Y_j(T)-1} w(\sigma^r Z_j)
            \le C_1\beta^j T\int w\,d\mu .                     \tag{8}$$
Here σ shifts the origin. For a single input start z at finite X the interval of output indices is
$[G^j(n+z),G^j(n+z+1))$. As n varies these intervals are disjoint. All positions in each are at bounded offsets from the row origin for fixed j,z. Recenter the independent anchor as in (4). On the good set from (3) each output position y has $1/n\le C_1\beta^j/y$; discard the complementary inputs at cost o(1) for bounded tests since each output interval has length at most $2^{qj}$. The tail and weak-limit steps of (4) apply, yielding the bound per input start. Sum over z. This argument is why the factor is $\beta^j T$, not $\beta^{2j} T$.

For fixed j, first failures among the T starts thus have expected number at most
$$C B b_j^{-1}\{\beta^j T\,\mu(|Z(0)|>b_j/2)+O(b_j+1)\}.$$
The endpoint term covers the two protruding margins. Divide by T and let T tend to infinity. By the input translation invariance already established, the probability at one start is at most
$$C (1+j)^{3/2}\mu(|Z(0)|>b_j/2).$$
These bounds sum to o(1) as B tends to infinity: for fixed B sufficiently large the logarithms of $2+b_j/2$ grow at least linearly in j for large j, and the tail sum with power 3/2 is bounded by a constant times the $5/2$-moment of $\log(2+|Z(0)|)$. Apply dominated convergence and take the union over the two endpoints. This proves (6).

Call x good when (6) holds. For m sufficiently large compared with B, (7) makes the length of the row interval
$$I_j(x)=[Y_j(x),Y_j(x+3m))$$
lie between $c m\beta^j$ and $C m\beta^j$ for all j on good starts. More precisely, its length divided by $3m S_j$ differs from 1 by $O(B/m)$, uniformly in j.

**Centering.** For an interval I of a row Z let $a_I$ be the unique real number with average $\arctan(Z(r)-a_I)$ equal to zero on I. It is equivariant under addition of constants. For μ-almost every row there is a shift-invariant $a_*$ to which these centers converge on every sequence of intervals containing the origin at distances tending to infinity from both ends. Indeed use the two-sided Birkhoff theorem on the countably many rational trial centers. The conditional integral is continuous and strictly decreasing with limits ±π/2, giving its unique zero. By (4) this holds in each row as well. Write $a_{*,j}$ for its value there.

Let $E_c$ be the event in a pointed row that some interval extending at least c sites each way past the origin has center more than ε from the invariant center. Then $\mu(E_c)\to0$ for fixed ε. For a good start, the middle half of $I_j(x)$ has at least $c_3m\beta^j$ sites, each of which sees that interval with both margins at least $c_3m\beta^j$, reducing $c_3$ if needed. For x from 0 to T−1 these intervals have multiplicity at most 3m by monotonicity of $Y_j$. Apply (8) with T+3m and let T tend to infinity, using input translation invariance (the invariant center is unchanged by finite shifts). This gives
$${\mathbb P}(x\ {\rm good},\ |a_{I_j(x)}-a_{*,j}|>\epsilon)
      \le C\mu(E_{c_3m\beta^j}).                               \tag{9}$$
All constants are independent of j,m. To justify input translation invariance for the centers, the recentering argument applies to the entire pointed rows on finite cylinder tests, hence on all Borel sets. Take countable intersections for goodness at all levels, with the null sets chosen shift-invariant.

There is a uniform third log moment for the two centers restricted to good starts. If $|a_I|>t$ for t large, at least a fixed fraction of I has $|Z|>t/2$ by the arctangent equation. Apply the same multiplicity argument to all of I. If $|a_*|>t$, the conditional fraction with $|Z|>t/2$ is at least a fixed constant. The same argument with the shift-invariant event and its μ probability gives the corresponding bound. Integrating the tails proves the moment assertion. Thus the nearest integer to $(a_I-a_*)/\epsilon$ can be recorded with vanishing expected cost per row on good starts as m grows. More explicitly, put
$$z_j(x)=\operatorname{round}((a_{I_j(x)}-a_{*,j})/\epsilon),\quad
 w(z)=1_{z\ne0}(1+\log_2(1+|z|)).$$
Then $\sup_j {\mathbb E}[1_{\rm good}w(z_j)]\to0$ by (9) and uniform integrability. Also at fixed large m, (9) tends to zero as j increases. Both conclusions will be used.

## II.5. How equal codes propagate

Within a single limiting tower take T starts $0\le x<T$. Encode the initial length-3m word, the center indices $z_j(x)$ for $0\le j<I$, and supplementary information described below. All comparisons are within this tower, so the slopes and invariant centers are shared.

Suppose x and x′ have equal words on their corresponding row-j intervals and equal first q−1 starting parities there. Their expanded prefix lengths through q iterations agree: expanding the first q−1 times uses the recorded parities, and the final length just sums the letters. Thus the relative Z-lists agree by the arbitrary-interval version of (5). Equality of the center indices then yields
$$|Z_j(Y_j(x))-Z_j(Y_j(x'))|\le\epsilon.                           \tag{10}$$
If the last starting parity also agrees, the words on row j+1 agree. The issue is to ensure this with few bits.

For q=1 and β=3/2 constant, take ε<1/2. With $D_j=Y_j(x')-Y_j(x)$, (5),(10) give $D_{j+1}=3D_j/2$ exactly by integrality, so $D_j$ is even and the expansion parities agree. No supplementary bits are needed. II.6 handles q>1.

For q=1 and any remaining trend, (7) implies $|I_{j+2}|/|I_{j+1}|$ differs from $r_{j+1}$ by at most $C_4 B/m$ at every good start. Given the row-j word, its two possible expanded words have means summing to 3. The true mean is exactly that length ratio. Hence if $|r_{j+1}-3/2|>C_4 B/m$ the correct orientation is determined on good starts. Record one bit only at the remaining indices, which are common to this tower. For a noncentral constant slope none are needed for m large. For a nonlinear analytic trend their expected fraction tends to zero uniformly in I: the map $\theta\mapsto\log f^{j+1}(e^\theta)$ on the period circle is a diffeomorphism with derivative bounded above and away from zero uniformly by (2) and its integrated version. The set where $f'=3/2$ has measure zero. Thus the estimated orientations suffice to propagate equality.

**Counting convention.** For any small $\xi>0$ and fixed ε, take δ small, then B and m large, and finally I sufficiently large. With probability at least 3/4 at least T/2 starts are good and have codes in a list of size at most $2^{\xi I}$ in the q=1 cases. This holds for every T. Use Markov's inequality on the fraction failing goodness, the fraction exceeding $\sum w(z_j)\le\eta I$, and the fraction of rows needing parity bits. Each can be made as small as required. The count of vectors satisfying the cost bound is at most
$$2^{b\eta I}\left(\sum_{z\in\mathbb Z}2^{-b w(z)}\right)^I.$$
First take b large, then η small. The initial word costs at most 3m bits, negligible since m is fixed before I. This proof needs no complexity estimate. At β=3/2 equal codes give $2^I\mid x'-x$. For T arbitrarily large that contradicts the size bound with $\xi<1$.

## II.6. Rational returns through several levels

Take $q>1,\ f(t)=(3/2)^q t$, and $\epsilon<2^{-q}$. Equal words, first q−1 parities and center codes imply $D_{j+1}=(3/2)^qD_j$ exactly. This gives evenness of the **initial** gap. It does not give the last intermediate parity. We save a fraction of a bit by a separate argument.

The row law μ includes the two-sided binary word W and the first q−1 starting parities α at its origin. The latter range over an alphabet of size $r=2^{q-1}$. Transport of α across any known row word is a permutation. Indeed the first bit toggles per letter, and each successive bit toggles by the length of the corresponding expansion, determined by the earlier bits. Let $p(W)$ be the conditional probability vector of α given the entire W. The vectors are equivariant under these permutations by shift invariance. Fix compatible versions on a common full-measure set for all integer shifts. All these almost-sure assertions pass to a pointed row j by (4).

### II.6.1 When every phase has some mass

Fix a small t>0. On the shift-invariant event $E_t=\{\min p\ge t/2\}$ there is a stationary real height U with increments $W_i-3/2$, having finite Φ moment there. To see this, for each phase α take the lower median of Z(0) conditional on W and α. Call it $m_\alpha(W)$. Under a one-site shift of W and the corresponding transported phase, this median changes by the q-fold output length of that letter minus $(3/2)^q$, since that increment is deterministic given W and α. The median is translation equivariant. Uniformly averaging the output lengths over all r phases gives $(3/2)^{q-1}W_0$: each additional fair orientation complements the preceding choice and multiplies expected length by 3/2. Thus
$$U(W)=(3/2)^{1-q}r^{-1}\sum_\alpha m_\alpha(W)$$
has the claimed increment. The moment bound follows since a median of magnitude >s requires at least half the conditional mass outside [−s,s], and every phase has weight at least t/2. Use U only on $E_t$, setting it to zero elsewhere. Its interval centers relative to its invariant center have the same small coding cost as in (9), using (8) on this row observable. In particular when two equal row words on this event have the same U-center code with precision <1/2, their starting gap is even: the relative U-lists agree and the height difference is an integer minus 3/2 times the gap.

### II.6.2 Choosing the coding mode from a word

Approximate p in μ-mean absolute error by the conditional phase vector on a fixed finite two-sided window. This follows by martingale convergence. For each good interval use the middle half of its sites and pull these local predictions back by the known permutations to the left endpoint, then average. Call the result $\widehat p$. Choose m large enough that all predicting windows fit. This is determined by the row word. By (8) and the same middle-half multiplicity bound as in (9), the expected error on good starts is at most a constant times the μ-mean prediction error, uniformly in j. Thus the probability of error greater than t/2 can be made arbitrarily small. Also the event that the actual α has true probability ≤2t is shift invariant on the marked row and has μ probability at most 2rt. Its probability on good starts is at most a constant times 2rt, again by charging the middle half in (8).

* If $\min\widehat p<t$, omit a least likely phase, with ties resolved deterministically. Record the actual α among the remaining r−1 possibilities and the last bit separately. This works unless the prediction error exceeds t/2 or the actual phase is of true probability ≤2t.
* Otherwise, except for a prediction error, the row lies in $E_t$. Record the U-center code, the remaining q−2 bits of α after the first, and the last bit. The first bit agrees for any two equal codes by II.6.1. This mode needs r possibilities besides the center code.
* Mark exceptions and record all q bits there. Use the original Z-center code in all modes.

The two ordinary modes are determined by the already matched word. They therefore use one shared alphabet of size $2(r-1)\ge r$. The exceptional indices and their bits cost arbitrarily few bits per step on the retained starts: if at most ηI exceptions occur the overhead is bounded by the binary entropy of η times I plus $q\eta I$ and o(I). Take t small, then the predictor accurate, then m sufficiently large for (9) for both centers. The counting convention gives at least T/2 good coded starts in some tower with at most $[2(r-1)]^I2^{\xi I}$ codes. Since $2(r-1)<2^q$, choose ξ small. Equal codes imply $2^{qI}\mid x'-x$, impossible on taking T sufficiently large. This proves the rational-return part.

## II.7. Real slopes: a frequency count

For q=1 outside the central constant case, suppose that for arbitrarily large I there are lists $\mathcal A_I$ of distinct integer vectors in $ [0,L]^I$, L fixed, with
$$|\mathcal A_I|\ge b^I,\quad b>\beta,\qquad
 \sum_{j<I}a_j S_j(\theta)\quad(a\in\mathcal A_I)
 \ \text{pairwise distinct for almost every }\theta.            \tag{11}$$
For constant slopes θ is unnecessary. I claim this contradicts the matching code.

For equal codes put $D_j=Y_j(x')-Y_j(x)$. Then $|D_{j+1}-r_jD_j|\le\epsilon$. Put $z=D_I/S_I$. Summing backwards gives
$$|S_j z-D_j|\le C_5\epsilon \quad(0\le j<I),$$
by the geometric sum of $S_j/S_{h+1}$ for $h\ge j$, since β>1. The same bound with a larger constant holds throughout $|t-z|\le\epsilon\beta^{-I}/K_0$. Fix a reference start x in one code class. The intervals thus obtained for different x′ in that class are disjoint for small ε, by their proximity to the distinct integers $D_0=x'-x$.

A single exponential sum over all I coordinates need not stay large on a tube of fixed precision. Use **independent frequency blocks of fixed size**. The lists below are Cartesian products of copies of a fixed alphabet of vectors on blocks of length h, taking I a multiple of h. Form
$$F(t)=\left|\frac1{|\mathcal A_I|}\sum_{a\in\mathcal A_I}
      \exp(2\pi i t\sum_{j<I}a_j S_j)\right|^2 .$$
It factors over blocks. On the intervals just found, each factor is at least $\cos^2(2\pi h L C_6\epsilon)$, by proximity to integers, choosing ε sufficiently small. Hence $F\ge d^I$ there with d arbitrarily close to 1. For almost every θ the integral mean on [−T−1,T+1] tends to $1/|\mathcal A_I|$ at fixed I, by integrating the exponentials and using (11).

Choose ε and ξ with $2^\xi\beta<bd$. Fix m, then I sufficiently large. Choose T so large that with probability at least 3/4 the integral is at most $5T/|\mathcal A_I|$; this is possible by almost-sure convergence at fixed I. Intersect with the event from II.5. Each code class has size at most
$$\frac{5K_0T}{2\epsilon}\left(\frac{\beta}{bd}\right)^I .$$
Multiplying by the code count gives less than T/2. This proves the claim.

**Nonlinear profiles.** Here is a supply of the required blocks. For any j and real u,v,
$$\|u S_j+v S_{j+1}\|_\infty\ge c_7\beta^j\max(|u|,|v|).$$
Indeed the ratio of the functions is $f'(f^j(e^\theta))$, whose range contains two fixed distinct values since the phase map is onto and f nonlinear. The reverse estimate with another constant follows from (2). Pick h large and an integer L of size $c_8\beta^h$ with $c_8>0$ sufficiently small. On each block allow independent digits 0 through L in its first two slots and zeros elsewhere. In any difference the last nonzero block, starting at j, has norm at least $c_7\beta^j$, whereas all preceding blocks together have norm at most $C_7 L\beta^j/(\beta^h-1)$. Choose $c_8$ so the latter is strictly smaller. Thus no two frequency functions are identical. Analyticity gives distinct values almost everywhere. Finally $(L+1)^2>\beta^h$ for h large. This proves (11) and excludes every nonlinear profile in the theorem.

**Constant slope.** If β is transcendental the binary product alphabet, h=1, gives (11) since $\beta<2$. The same argument works unless β is a root of a nonzero polynomial with coefficients in $\{-1,0,1\}$. In particular the remaining β is algebraic. The next step uses that β is an algebraic integer (shown here from the binary relation above).

## II.8. A repeated gap for a biased straight line

Here β is constant, β≠3/2. Take m so large that every good start has its orientations determined at all levels by its successive words. Goodness has probability at least 9/10 at each start. Among sufficiently many fixed starts there is a pair x<x′ having positive probability of both being good and having the same initial word of length 3m, by pigeonhole and expectation. Fix such a pair, and restrict further to a positive-probability event fixing the finite word between them. No center code is fixed.

On this event the expansion of the common word is identical in the two positions, with its orientation prescribed at every step, independently of the realization. Therefore the image of the gap word is prescribed as well: its first orientation is known at x and it expands inductively with that same prescribed starting phase at each step. Consequently
$$D_j=Y_j(x')-Y_j(x)$$
is a single deterministic sequence of positive integers on this event. It tends to infinity, since every interval of length at least three grows by at least a third of its length rounded down in each expansion (no 111). We may simply require a gap of at least three in the pigeonhole step by taking starts spaced three apart.

At fixed m equation (9) gives convergence in probability of the two centers to the **same** row-dependent invariant center in the sense that their difference tends to zero on this event. The equal words make the difference of the two centers exactly the corresponding Z height difference. By (5) this says
$$D_{j+1}-\beta D_j\longrightarrow0.      \tag{12}$$
The expression is deterministic, so convergence in probability on an event of fixed positive probability is enough.

Let p be the primitive minimal polynomial of β with integer coefficients. Applying $p(\mathrm{shift})$ to D gives integers tending to zero by (12) and $p(\beta)=0$. Thus D eventually obeys this recurrence exactly. The binary relation in II.7 already makes β an algebraic integer (normalize the leading sign). The eventual expansion into exponentials over the distinct roots of p has a nonzero β coefficient since D is unbounded and (12) makes every other coefficient of modulus-≥1 roots vanish. For that last fact use a finite Vandermonde inverse on consecutive values of the error sequence. All conjugate coefficients must also be nonzero: solve the Vandermonde equations from rational starting values and apply the Galois automorphisms of the splitting field. Therefore every other conjugate has modulus strictly below one. Thus β is a Pisot number.

There is no Pisot number in [1.499,1.501]. For explicit verification use the list in [2], equation (2), of polynomials containing all Pisot numbers below the golden ratio. After removing harmless factors at ±1 their candidates satisfy one of
$$x^n(1+x-x^2)=1,\qquad x^n(1+x-x^2)=x^2-1,\qquad
 x^6-2x^5+x^4-x^2+x-1=0.$$
Over this interval the first two equalities are impossible: the n=3 left side is below 1, and already at n=4 the minimum $1.501^4(1+1.501-1.501^2)$ exceeds $1.501^2-1$. Here $x^4(1+x-x^2)$ decreases since the derivative is $x^3(4+5x-6x^2)<0$. Monotonicity in n finishes. For the final polynomial the termwise upper bound is negative. These signs are checked by exact fractions in `code/identities_check.py` and `code/pisot_check.py`. This contradiction completes the argument.



## II.9. Remarks on scope

A balanced K with growing ordinary fluctuations, or a biased K with growing fluctuations, is fully consistent with Theorem 2. The result excludes candidate asymptotics; it gives no density bound and no growth rate. The nonlinear exclusion and the straight-line result do not use II.6.

## References

1. [Ch] V. Chvátal, *Notes on the Kolakoski sequence*, DIMACS Technical Report 93-84 (1993). https://archive.dimacs.rutgers.edu/TechnicalReports/abstracts/1993/93-84.html (computer-assisted; only the two upper-density bounds below 0.50084 are used).
2. [HM] K. G. Hare, M. J. Mossinghoff, *Negative Pisot and Salem numbers as roots of Newman polynomials*, Rocky Mountain J. Math. 44 (2014), 113–138. https://doi.org/10.1216/RMJ-2014-44-1-113
3. [R] The range theorem, `../range-theorem` in this repository.
4. J. Nilsson, *Letter frequencies in the Kolakoski sequence*, Acta Phys. Polon. A 126 (2014), 549–552 (sharper density bound; not used).
5. Related (context): J. Cassaigne, R. Henry, *The complexity of smooth words over binary alphabets*, arXiv:2603.10733 (preprint), Theorem 1.40(ii), a window substitution obtained from non-complement-invariance and uniform recurrence; B. Adamczewski, *Balances for fixed points of primitive substitutions*, Theoret. Comput. Sci. 307 (2003), 47–75 (balance for primitive substitutions; not applicable to K).

## Files

`code/identities_check.py` (Pisot interval inequalities in exact fractions; phase transport and run-expansion identities on K), `code/pisot_check.py` (Sturm counts, the classical list, brute force in degree ≤ 6), `code/window_check.py` (the window substitution on the real sequence). `check.sh` reruns them (about 12 seconds; needs python3 with sympy and numpy). These test finite pieces only; they are not part of the proof.
