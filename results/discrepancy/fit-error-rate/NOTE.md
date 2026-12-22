# How closely can a prefix of the Kolakoski sequence follow a biased trend?

**Author:** Johnny Paglino

**Abstract.** Let K = 1,2,2,1,1,2,1,2,2,1,… be the Kolakoski sequence, P(x) the sum of its first x terms, and R_N(b) the width (maximum minus minimum over 0 ≤ x ≤ N) of the residual P(x) − bx. We prove that for all sufficiently large N, simultaneously for all real b, R_N(b) ≥ ⌊(log₂N)^0.58488⌋·|b − 3/2|, and more generally for trends with slowly changing slope. We also prove inf_b R_N(b) > log₂log₂⌊(log₂N)^0.58488⌋/24600: even refitting slope and intercept at every N cannot keep the error bounded. The proof combines a finite "parity-locking" lemma with a count of new factors, the polynomial complexity bound of Cassaigne and Henry (a preprint), the range theorem for the slope 3/2 (../range-theorem), and, in the locked branch, a window substitution together with a Pisot-number obstruction (cf. ../no-affine-trend). The bounds are asymptotic and not effective, and the result says nothing about whether K has a density.

**Status:** Proved; independently refereed (blind); computations rerun. Depends on a preprint (Cassaigne–Henry, arXiv:2603.10733, Corollary 1.38 and Proposition 5.1) for the exponent 0.58488 and the density window; see §7.

**Disclosure:** This result was discovered with AI research tools, directed by the author. The proof was checked by an independent blind AI referee and all computations were rerun.

---

## 1. Statements

Cuts are positions 0, 1, 2, …; K begins 1,2,2. Put P(x) = sum of the first x letters (P(0) = 0), S(x) = 2P(x) − 3x, λ = 3/2. (S is exactly the discrepancy h(x) = #2 − #1 of ../range-theorem: P(x) = (3x + h(x))/2, so S(x) = h(x) = 2(P(x) − λx).) For a real trend f on {0,…,N} write

    R_N(f) = max_{0≤x≤N} (P(x) − f(x)) − min_{0≤x≤N} (P(x) − f(x)),
    V_N(f) = Σ_{i=1}^{N−1} |f(i+1) − 2f(i) + f(i−1)|,
    t = ⌊(log₂N)^0.58488⌋.

R_N(b) means R_N for f(x) = bx. The best uniform absolute error after fitting the intercept is R_N(f)/2.

**Theorem 1.** For every sufficiently large N, simultaneously for all real b,

    R_N(b) ≥ t·|b − λ|.   (1)

More generally, for any trend f with V_N(f) ≤ (log₂N)^0.99, let I be the closed interval from the smallest to the largest secant slope (f(x+t) − f(x))/t over integers x ∈ [t, N−t]. Then

    R_N(f) ≥ t·dist(λ, I).   (2)

Any prescribed o(log N) bound on V_N is allowed, at the price of a larger starting N. Slopes need not be fixed as N varies. In particular, if all these secants stay at least δ on one side of λ, even a fit with many pieces costs at least δt/2 in maximum absolute error.

**Theorem 2.** Let W(t) be the range of S on cuts 0,…,t. For all sufficiently large N,

    inf_b R_N(b) ≥ W(t)/4 > log₂(log₂t)/24600.   (3)

Thus even refitting both slope and intercept at every N cannot keep the worst error below a constant times log log log N. Both estimates hold for all sufficiently large N, not just along a sequence.

**Balance form.** Let A_N be the largest difference in counts of 2s between any two equal-length subwords of K[1..N], and q_N = (#2 in K[1..N])/N. Then eventually

    A_N ≥ max{ t·|q_N − 1/2|/2, W(t)/8 }.   (4)

**Qualifiers (important).**
- *Not effective.* The proof does not decide which of the two branches (§3, §4) K is in. In the "conflict" branch, "sufficiently large N" means roughly N > 2^(10^237000) even if the unstated constant in the Cassaigne–Henry bound were 1 (§3). In the "locked" branch the constants depend on an unknown substitution.
- *Content only inside the density band.* By Cassaigne–Henry Prop. 5.1 (§7), which is a strict inequality, there is η > 0 such that every sufficiently long factor of K, of length m say, has letter sum between (3/2 − 0.00008 + η)m and (3/2 + 0.00008 − η)m. So for |b − 3/2| ≥ 0.00008 the trivial bound R_N(b) ≥ |P(N) − bN| ≥ ηN is linear in N, uniformly in b, and makes (1) pointless; the same holds for moving trends whose secants stay at least 0.00008 on one side of λ. Inside the band, (1) is at most 0.00008·(log₂N)^0.585. For each fixed b ≠ 3/2 in the band it is a real asymptotic statement: at every large N, R_N(b) is at least a positive constant times (log₂N)^0.58488.
- *Scope.* A remainder smaller in absolute value than (|b − λ|/2)·⌊(log₂N)^0.58488⌋ on the whole prefix is excluded for large N. A biased line plus square-root fluctuations is compatible with everything here. This is a fluctuation result: it has no bearing on whether the density of 1s exists or equals 1/2.
- *The exponent* 0.58488 rests on an unrefereed preprint (§7). With the elementary complexity bound p(ℓ) ≤ 64ℓ⁵ proved in ../range-theorem (F4), the same proof gives every exponent below 1/4 (in general every exponent below 1/(κ − 1) for a bound p(n) = O(n^κ)).

## 2. A finite lemma with a count of new words

Write w_n(x) = K[x+1..x+n] for the length-n window at cut x, and p(n) for the number of distinct such words in K. A *conflict* is the equality of the n-windows at two cuts of opposite parity. For n ≥ 16 put U₀ = 8n, U_{j+1} = P(U_j). Consider all length-n windows at cuts 0 ≤ x < U_H (with full right lookahead). Let E_j be the set of adjacent window pairs at cuts x, x+1 with 0 ≤ x < U_j − 1; equivalently E_j is a set of length-(n+1) words. The tag of an n-word is the parity of the cuts at which it occurs; "no conflict through U_H cuts" means that, among cuts below U_H, each n-word has a unique tag. (For the certificate in the first alternative below, only "no conflict through U_{j+1}" is needed.)

**Finite lemma.** If there is no conflict through the cuts below U_H, then either there is no length-n conflict anywhere in K, or

    (H − 2)·⌊n/8⌋ ≤ 2|E_{H−1}| ≤ 2|E_H| ≤ 2·p(n+1).   (5)

The first alternative is certified by a single equality E_j = E_{j+1} with no conflict through U_{j+1}. The factor ⌊n/8⌋ on the left is important; counting just one new pair per step would give a smaller exponent.

**Proof.** Tag each observed n-word by its unique cut parity. Define τ(w) by expanding w with this parity into literal alternating runs, and taking the list of n-windows beginning at each position of the first run. This gives one or two child windows. There is room since K has no 111 and the expansion length is at least n + ⌊n/3⌋. On the actual list of the first U_j windows, τ gives exactly the first U_{j+1} windows when j < H. The first-run positions at cut y are P(y) through P(y+1) − 1.

*Certificate.* If E_j = E_{j+1}, the alphabet of the first list is closed under τ, since every window belongs to an adjacent pair. Every internal child adjacency and every adjacency across an allowed pair occurs in E_{j+1} = E_j. Iterating from the first list gives lists with only allowed pairs. Their first window stays w_n(0). Allowed adjacencies overlap by n − 1 letters and their tags alternate. Thus first-letter projections expand exactly with the required alternating rule starting at cut zero: the projection of a list equal to K[1..m] expands to K[1..P(m)], since its tags are correct. Projection lengths grow without bound by P(m) ≥ m + ⌊m/3⌋. The overlaps show that each window is the true window once its next n − 1 projected letters lie in the list. All occurrences in K therefore have the assigned parity. This uses the initial list of K (anchored at cut 0), not an unanchored closed language.

*Counting.* Suppose there is a later conflict. Then every inclusion E_j ⊂ E_{j+1} for j < H is strict. For 2 ≤ j < H take a new pair at x < U_{j+1} − 1 with x ≥ U_j − 1. Let P(y) ≤ x < P(y+1) and r = x − P(y) ∈ {0, 1}. Then y < U_j and y ≥ U_{j−1} − 1. For every s = 1, …, ⌊n/8⌋, take the word w_{n+1}(y − s). It belongs to E_j, including when y = U_j − 1 (here s must be positive). If it also occurred at some z < U_{j−2} − 1, then v = z + s < U_{j−1} − 1, since U_{j−1} − U_{j−2} ≥ ⌊U_{j−2}/3⌋. The equal length-n prefixes at z and y − s force equal cut parities, so v and y have equal parity. The identical suffixes of length l = n + 1 − s starting at v and y expand identically, to at least l + ⌊l/3⌋ ≥ n + 2 symbols. Consequently the entire new pair at x already occurs at P(v) + r ≤ U_j − 2, which is impossible. So all these shifted words belong to E_j minus E_{j−2}.

They are pairwise distinct: equality at shifts differing by d with 1 ≤ d ≤ n/8 would give a d-periodic segment of length n + 1 + d ≥ 3d, hence a cube, and K is cube-free (Carpi 1994; recorded also in the introduction of Cassaigne–Henry). Summing over j counts each birth at most twice (the sets E_j minus E_{j−2} for even j, and for odd j, are each disjoint), and the count lands in E_{H−1} ⊂ E_H, proving (5). □

(`code/finite_lemma_check.py` checks the counting exhaustively, with no sampling, for n ∈ {128, 512, 768, 1024, 1280, 1536, 2048}: every new pair in every epoch before the first conflict (424,696 pairs) and every shift (75,061,536 checks). For n ≤ 32 the first conflict occurs before U₀ and the lemma is vacuous. For these n inequality (5) is very slack.)

## 3. Where opposite signs occur (the conflict branch)

Use the estimate of the Cassaigne–Henry preprint (arXiv:2603.10733v6, Corollary 1.38, which rests on the computer-assisted frequency bound of its Proposition 5.1): the number of length-n factors of smooth words over {1,2} is p_smooth(n) = O(n^a), with a = log 3/log 1.5 + 0.00023. Every factor of K is a smooth word, so p_K(n) ≤ p_smooth(n); (5) uses p = p_K. The exact check (`code/audit.py`) gives 0.58488·(a − 1) < 1 (it equals 0.99999349…).

Assume first that conflicts exist at every length. Set n = 3t and H = ⌊log₂(N/(64n))⌋. Then U_H ≤ 8n·2^H ≤ N/8 and P(U_H + n) ≤ N for large N. If there were no conflict at these cuts, (5) would give H = O(n^(a−1)) = o(log N), which is impossible. So there are cuts u, v of opposite parity with identical n-words. Their expansions, which start at P(u) and P(v), are exact letterwise complements through at least n + ⌊n/3⌋ = 4t letters.

In particular, with x = P(u) + t and y = P(v) + t, for every 1 ≤ m ≤ t,

    P(x+m) − P(x) + P(y+m) − P(y) = 3m.   (6)

The dependence on the true P(u), P(v) is essential: there are no multiplicity or frequency estimates. At m = t, replacing P by f at both cuts costs at most 2R_N(f), because writing e = P − f, (6) reads e(x+t) − e(x) + e(y+t) − e(y) = 2t(λ − s̄) where s̄ is the mean of two secant slopes and so lies in I. Hence R_N(f) ≥ t·dist(λ, I), which is (2) in this case, with no restriction on variation.

*Finite criterion.* If the first inequality of (5) is violated for the actual E_H with no conflict seen, then some inclusion E_j ⊂ E_{j+1} is an equality, which is the certificate of the Lemma: length n is globally locked. If there is a conflict, the complement property at the indicated descendants is certified independently of (5). This is a decision at one specified n; no claim is made that testing increasing n terminates with a lock.

*Remark (not used in the proofs).* Such a stabilization (a certified lock at some length, before any conflict) would already refute Keane's conjecture that the density of 1s is 1/2. Indeed the lengths P^j(2) are lengths of iterates of the first two windows, hence obey a monic integer recurrence (Cayley–Hamilton); under the conjecture their consecutive ratios tend to 3/2, and dividing the recurrence by P^j(2) and passing to the limit would make 3/2 a root of a monic integer polynomial, which is impossible. No stabilized pair set before a conflict is known; the unconditional rate proved here does not assume one.

## 4. If some length is locked

We prove a stronger assertion for this branch. There are constants c > 0 and N₀ depending on the fixed representation such that

    R_N(f) + V_N(f) ≥ c·log₂N   for N ≥ N₀ and every f.   (7)

The lock is used only in this branch. No uniform recurrence, primitivity or existence of a density is assumed.

Take a fixed globally locked length, increased to at least 16. Use the substitution τ of §2 on all its windows. Let π be projection onto the first letter. The infinite window list is fixed by τ and each occurrence at cut i expands under τ^r to the cuts in [P^r(i), P^r(i+1)). This is the window construction in the proof of Cassaigne–Henry, Theorem 1.40(ii), applied directly to the parity tag.

### 4.1. Two choices and a gap

The directed graph with one edge per occurrence in a substituted letter has a vertex w with two distinct paths back to w of the same positive length h. Otherwise every cyclic strongly connected component is a simple cycle: two internal choices give two return paths with different first edges, and repeating gives a common length. With only simple cycles the number of paths of length r would be polynomial in r (by the finite acyclic graph of components and the possible time in each). But the first two letters of the fixed list have P^r(2) descendants, growing exponentially. (This is the same calculation as in ../no-affine-trend, Section 4.4, Steps 3 and 4.)

Write the prefixes before the two marks in τ^h(w) as A and AU, where U is nonempty and starts with w. Define d_j = |τ^j U|, so d_{j+1} = sum of the letters of π(τ^j U). Then d_j grows at least like 2^⌊j/h⌋. Also d_j has a rational generating function, by its integer incidence matrix. There are at least three occurrences of w in the fixed list, since the two choices iterate. Fix one at cut i ≥ 3 preceded by another w, enlarging the chosen occurrence as necessary.

For any m ≥ 1 and 0 ≤ s < h, in a copy of τ^(hm+s)(w) the choices at the m successive marks give the following exact range, over projections of the prefixes before the final marked subtiles, of (sum of letters − b·length) for a slope b:

    range = Σ_{j=0}^{m−1} |d_{hj+s+1} − b·d_{hj+s}|.   (8)

The prefix is the concatenation, from larger to smaller j, of τ^(hj+s) of A or AU. At every mark both choices end at the same letter w. The difference is τ^(hj+s)U and the choices are independent.

### 4.2. Keeping different residues at nearly the same slope

Suppose (7) fails. Along a sequence N → ∞ take R_N(f) + V_N(f) = o(log N), allowing a different f at each cutoff. Put X = log₂N. Use integers X/(4h) ≤ k ≤ X/(2h). For each k put a_k = P^(hk)(i). The occurrences of τ^(hk+s)(w) at the chosen marks, for all 0 ≤ s < h, fit inside the cut interval

    [a_k, 2^h·a_k].

Indeed |τ^(hk)(w)| ≤ a_k by the earlier occurrence of w, and after s more substitutions the upper endpoint is at most 2^s·2a_k. The intervals fit inside [0, N] for large N since a_k ≤ i·2^(hk). They have bounded overlap as k varies, because a_{k+1} ≥ P(a_k) ≥ (5/4)a_k for large k. Hence for at least one such k the total variation of the first differences of f within this interval is o(1). (Variation within a cut interval uses only increments with both endpoints in it.)

Set m = ⌊k/(2h+2)⌋. In each τ^(hk+s)(w), the two marks produce at least 2^(k−m) disjoint interiors of copies of τ^(hm+s)(w). Pick one such copy for each s with internal variation at most o(1)/2^(k−m). Its length is at most 2^(hm+s), so the trend there differs from a line of slope b_s, its first increment on the copy, by at most 2^(hm+s)·o(1)/2^(k−m) = o(1). (This uses the displacement bound obtained by summing differences of increments.) All b_s differ by o(1), since they were chosen in the same larger interval. By (8),

    Σ_{j<m} |d_{hj+s+1} − b_s·d_{hj+s}| = o(m)   (0 ≤ s < h),   (9)

because m is proportional to X. The b_s stay bounded, since d_{j+1}/d_j ∈ [1, 2] and by (9). Pass to a subsequence with a common limit b. Simply replacing b_s by b inside (9) is invalid because d_j grows exponentially.

### 4.3. A finite-dimensional argument for the moving slopes

For each s, write d_{hj+s+1} − u·d_{hj+s}, for all sufficiently large j, as a finite sum of z^j·Q_z(j, u) with distinct nonzero complex z, polynomials in j of bounded degree, and coefficients affine in u. This follows from the integer-matrix expression for d, merging equal h-th powers. The zero eigenvalue only gives an initial transient.

Fix z with |z| ≥ 1. Apply the shift-polynomial product of (T − z′)^(D+1) over all other roots z′, where D bounds the degrees and T is the forward shift. This kills all other terms. The selected term becomes z^j·B_z(j, u), with an invertible linear transformation Q_z → B_z on degree ≤ D polynomials: each factor acts there by Q(j) → zQ(j+1) − z′Q(j), triangular with nonzero diagonal. The sum of absolute values after applying this fixed filter is still o(m) on the shortened interval, by (9). Hence the polynomial B_z(j, b_s) itself has sum of absolute values o(m) there.

Choose D + 1 disjoint subintervals of (0, 1) of fixed positive widths with positive gaps. In each, at some j/m, the value of B_z(j, b_s) is o(1), since otherwise the sum bound would fail. Polynomial interpolation in j/m, with nodes uniformly separated, shows that every coefficient of B_z(mx, b_s) in x is o(1). The unscaled coefficients therefore tend to zero too. Invert the filter and pass to the limit. This proves Q_z(·, b) = 0 for each |z| ≥ 1 in each residue. Consequently

    d_{j+1} − b·d_j → 0.

### 4.4. Arithmetic contradiction

The projected words π(τ^j U) are factors of K of lengths tending to infinity. Cassaigne–Henry, Proposition 5.1 (preprint; liminf of the mean letter of smooth words is > 1/2 − 0.00008 for the density of 1s, from two machine computations quoted there), applied also to complements, puts b in [1.49992, 1.50008] ⊂ [1.499, 1.501]. No further numerical density search is needed.

In the exponential polynomial for d_j itself, every term with a root of modulus ≥ 1 must disappear after differencing at b. This follows by the same filter argument, now with errors tending to zero. Only a constant polynomial times b^j can survive in d_j among such roots, and since d_j → ∞ the constant is nonzero: d_j = c·b^j + (terms with roots of modulus < 1), c ≠ 0. So b is an eigenvalue of an integer matrix. All its conjugates occur in d_j, since the reduced rational generating function has rational coefficients and a pole at 1/b. Every other conjugate thus has modulus < 1, so b is a Pisot number (not an integer, since it lies in the band).

By Hare–Mossinghoff (Rocky Mountain J. Math. 44 (2014), eq. (2), pp. 116–117), below the golden ratio every Pisot number satisfies, for some positive integer r in the first two families, one of

    x^r(1 + x − x²) = 1,   x^r(1 + x − x²) = x² − 1,   x⁶ − 2x⁵ + x⁴ − x² + x − 1 = 0.

At x ∈ [1.499, 1.501] the first left side is below 1 for r ≤ 3 and above x² − 1 for r ≥ 4. For r = 4 use that the derivative x³(4 + 5x − 6x²) is negative. The sextic is negative by termwise bounds. The script `code/audit.py` checks these inequalities in exact rationals, and `code/pisot_enclosure.py` gives interval enclosures for r < 200; the only case the crude enclosure leaves open is the second family at r = 4, settled by the monotonicity argument above (its root is 1.501595, just above the band). This proves (7). □

## 5. Combining the branches

In §3, the same two cuts work for all m ≤ t. In §4, if V_N(f) ≤ (log₂N)^0.99, then R_N(f) ≥ (c/2)·log₂N eventually. This proves (2) when dist(λ, I) ≤ 1, since t = o(log N). For d = dist(λ, I) > 1, all t-secants in question exceed 2 by at least d − 1/2 or fall below 1 by at least d − 1/2. Two successive t-intervals starting at t suffice: their errors have the same sign, so R_N(f) ≥ 2t(d − 1/2) ≥ td. This proves (2) uniformly in f, hence (1).

For any b,

    W(t)/2 = range_{[0,t]}(P − λ·id) ≤ R_N(b) + t|b − λ| ≤ 2R_N(b),

the last step by (1). The explicit bound W(t) > log₂(log₂t)/6150 is the range theorem (../range-theorem, Theorem 1), valid for all t ≥ 2, which is what (3) needs. This proves (3). In particular, with an arbitrary affine intercept, the maximum absolute error exceeds log₂(log₂t)/49200.

For (4), fit the chord b = P(N)/N = 1 + q_N. Compare any ordinary length-m block with the N circular blocks of length m in this prefix. The nonwrapping counts differ from the chosen count by at most A_N. For a wrapping block, split the chosen block into pieces of the same lengths as the two linear parts of the wrapping block; the difference is at most 2A_N. The circular average count is m·q_N. Taking the largest absolute deviation over all ordinary blocks gives R_N(b) ≤ 2A_N. Apply (1) and (3).

A finite observation: any opposite-parity match whose two expansions end by N gives (1) with t replaced by their actual common expansion length (by (6) without the initial shift). The theorem does not extrapolate the observed sizes of such matches.

## 6. What is and is not claimed

Relative to the range theorem (../range-theorem), which gives the rate log log N for the fixed slope 3/2, this note gives (i) a power of log N for every fixed slope b ≠ 3/2 inside the density band, uniformly in b, at every large N; (ii) the same for N-dependent trends of small total variation; (iii) a rate log log log N for refitting. The ../no-affine-trend result gives unboundedness for every β but no rate. Assuming a limiting bias δ ≠ 0 yields an error o(N) about the corresponding line, and Theorem 1 forces that error to be at least |δ|t/2 in the prefix; these are compatible, and the theorem is not a route to the density. Whether K is locked at some length is left open.

## 7. Sources and computations

Imports.
- [CH] J. Cassaigne, R. Henry, *The complexity of smooth words over binary alphabets*, **preprint**, arXiv:2603.10733 (v6). Corollary 1.38: over {1,2}, the factor complexity of smooth words satisfies p(n) = Ω(n^ρ) and p(n) = O(n^(ρ + 0.00023)), ρ = log 3/log(3/2) (used here: the upper bound only). Proposition 5.1: the mean letter of long smooth words lies in [1.49992, 1.50008] (quoted there from two machine computations). Introduction: Carpi's theorem that smooth words are cube-free. Proof of Theorem 1.40(ii): the window construction (used here only after a lock, never with a uniform-recurrence hypothesis). Corollary 1.38 comes from Theorem 1.35(i) of the same preprint, which its Remark 1.36 calls a rectification of an earlier published claim; the exponent 0.58488 is therefore only as secure as that preprint. If it were withdrawn, any polynomial bound p(n) = O(n^κ) gives every exponent below 1/(κ − 1), e.g. below 1/4 from the range theorem's F4.
- [Ca] A. Carpi, *On repeated factors in C^∞-words*, Inform. Process. Lett. 52 (1994), 289–294: K is cube-free.
- [HM] K. G. Hare, M. J. Mossinghoff, *Negative Pisot and Salem numbers as roots of Newman polynomials*, Rocky Mountain J. Math. 44 (2014), 113–138, eq. (2). (The referee could not open this paper; the three polynomial forms reproduce the classical list of the smallest Pisot numbers exactly: 1.324718, 1.380278, 1.443269, 1.465571, 1.501595, 1.534158, …. The exact page pointer is unverified. The neighbours of the band are 1.465571 and 1.501595, with a margin of 0.0006 above.)
- [R] The range theorem, ../range-theorem (Theorem 1: W(N) > log₂log₂N/6150 for all N ≥ 2).
- Related context: B. Adamczewski, *Balances for fixed points of primitive substitutions*, Theoret. Comput. Sci. 307 (2003), 47–75 (primitive substitutions; no result of it is imported).

Computations (`check.sh`, about 40 s; python3 with numpy). They exercise finite pieces of the proof and are not part of it:
- `code/audit.py`: exact checks of the Pisot-interval inequalities and of 0.58488·(a − 1) < 1; literal checks of the finite lemma's shifts and substitutions on K (n up to 1536); sensitivity controls on perturbed sequences; exact anchored comparisons of (6).
- `code/finite_lemma_check.py`: the exhaustive counting check of §2 described there.
- `code/pisot_enclosure.py`: interval enclosures excluding roots of both families and the sextic in [1.499, 1.501].
