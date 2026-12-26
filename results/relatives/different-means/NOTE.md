# Smooth sequences whose derivatives have different letter frequencies

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** A sequence over two positive integers is smooth if its sequence of run lengths, the *derivative*, can be taken again and again without leaving the alphabet. We give cycles of derivatives along which the letter frequencies change: four sequences over {1,3}, a case of known results, and, for 16 | b, three over {1,b} with three different uniform frequencies of b. For b ≡ 16 mod 32 there is also a cycle of six with six frequencies. In it the letters below a place, read down through all rows (its *column*), form finitely many patterns, although some runs of length b have different columns at their ends. For 16 | b, two recipes of 18 expansions can be used in any order. Every infinite sequence of choices gives its own minimal and uniquely ergodic space, and the letter frequencies of the derivatives determine the choices. So exact expansion does not force one letter frequency. **Nothing follows for {1,2}.**

**Status.** Theorem 1 is proved by hand. Theorems 2 to 4 are computer-assisted: finite tables are checked with exact integers for all k at once. AI readers checked all four on earlier write-ups, Theorems 2 to 4 with separate programs. An independent AI reader read an earlier version of this text once and found no gap in the proofs of the theorems. Its repairs are entered; the same reader then checked the changed passages only. It did not open [CH], [JMPR], [MWW] and [Q].

**Disclosure.** These results were discovered with AI research tools, directed by the author.

---

## 1. Definitions

Let a < b be two positive integers. For a sequence x over {a,b}, infinite to the right, whose runs all have lengths in {a,b}, let 𝒟(x) be the sequence of its run lengths. The initial run counts. x is *smooth* if 𝒟 can be applied for ever. A letter has the *uniform frequency* f in x if its share in a factor w of x tends to f as |w| → ∞, uniformly over all factors.

In Section 4 sequences are two-sided, with 𝒟 defined up to translation. A *space* is a nonempty closed translation-invariant set of smooth two-sided sequences. It is *minimal* if it contains no smaller space, and *uniquely ergodic* if it carries only one translation-invariant probability measure.

The *cut* n lies after the first n letters. If 𝒟(z) = y, each letter of y gives a run of z, the run *below* it.

## 2. Four sequences over {1,3}

> **Theorem 1.** There is exactly one list Y₀, Y₁, Y₂, Y₃ of sequences over {1,3} with first letters 1, 3, 3, 1 and 𝒟(Y_{j+1}) = Y_j, indices modulo 4. They are smooth and morphic. Y₀ and Y₂ have the same factors, and so have Y₁ and Y₃. Let α = 0.340665… be the positive root of
>
>  2α³ + 5α² + α − 1 = 0.  (1)
>
> The letter 3 has the uniform frequency (1+2α)/(2+2α) = 0.62705… in Y₀, Y₂ and 1/(2+2α) = 0.37294… in Y₁, Y₃.

*Proof.* *States.* Mark each letter c of Y_j with the letter m of the run below it: c_m. Marks alternate along a row. Both letters are odd, so a cut of Y_j and the corresponding cut of Y_{j+1}, where the run below begins, have the same parity. The mark at even cuts is the first letter of the next row. So the first letter of the run below c_m has again the mark m if Y_{j+1} and Y_{j+2} have the same first letter, and otherwise the other mark. This gives in turn the substitutions A, B, A, B:

| | 1₁ | 1₃ | 3₁ | 3₃ |
|---|---|---|---|---|
| A (mark kept) | 1₁ | 3₃ | 1₁1₃1₁ | 3₃3₁3₃ |
| B (mark exchanged) | 1₃ | 3₁ | 1₃1₁1₃ | 3₁3₃3₁ |

*Existence.* Let θ be A followed by B. As θ(1₃) = 3₁3₃3₁ and θ(3₁) = 1₃3₁1₃, θ² has a fixed point V₀ that starts with 1₃. Put V₁ = A(V₀), V₂ = B(V₁), V₃ = A(V₂); then B(V₃) = V₀. The four begin with 1₃, 3₃, 3₁, 1₁. All images have odd length and alternating marks, and different marks give images beginning with different marks. So marks alternate in all four rows. The letters of an image are equal, as many as the letter above says, and differ from those of its neighbours. This gives Y₀, …, Y₃. *Uniqueness:* the initial states are given, and their images grow without end.

*Primitivity.* θ(1₁) = 1₃, the state 3₃ occurs in θ(1₃), 1₃ in θ(3₁), and all four in θ(3₃). So θ is primitive, V₀ and V₂ = θ(V₀) have the same factors, and so have V₁ and V₃. All frequencies are uniform [Q].

*Frequencies.* Put s = 2α(1+α), μ = (1+α)/α and p = ½(1−s, 1−α, s, α), in the order 1₁, 1₃, 3₁, 3₃. Let pA count the states in the images under A, with weights p. Then 2pA = (1+s, s, α, 1+α), and

  2pθ = (α, 1+4α+2α², 2(1+α)², 1+α).

This is 2μp, by definition in the last two entries and by (1) in the first two. By (1), 1−s = α/μ > 0, so also α < 1. So p is positive, with sum 1, and gives the frequencies in V₀. The frequency of 3 in Y₀ is (s+α)/2 = (3α+2α²)/2, which is (1+2α)/(2+2α) by (1). In Y₁ it is (1+2α)/(2(1+α+s)) = 1/(2+2α). ∎

## 3. Three sequences over {1,16k}

> **Theorem 2.** Let k ≥ 1 and b = 16k. There is exactly one list X₀, X₁, X₂ of sequences over {1,b} with first letters b, 1, 1 and 𝒟(X_{i+1}) = X_i, indices modulo 3. They are smooth and morphic. The letter b has in them uniform frequencies f₀, f₁, f₂ with
>
>  f₁ < f₀ < 1/2 < f₂.

For b = 16 they are .479906, .477148, .522010, rounded.

*Proof.* *The table.* A line of [code/table.txt](code/table.txt) gives a phase i ∈ {0,1,2}, a symbol x, a letter π(x) ∈ {1,b} and a word w of symbols of phase i+1 (modulo 3). There are 35, 44 and 37 symbols. If π(x) = 1, then |w| = 1; put σ(x) = w. If π(x) = b, then |w| = 16; put σ(x) = wᵏ. So |σ(x)| = π(x). Checked by program:

- (i) All symbols of w have the same π. Call it h(x). The word of the symbol `a` of each phase begins with the `a` of the next, and h(`a`) = 1, 1, b in the phases 0, 1, 2.
- (ii) Take all pairs of neighbours in the words w, and the pair (last, first) of each w of length 16. With xy add the pair (last symbol of σ(x), first symbol of σ(y)), until nothing changes. This gives 60, 66, 52 pairs in the three phases, and h(x) ≠ h(y) for each pair xy.
- (iii) After 15 steps every symbol leads to every symbol of its phase.

By (i) and (iii) the words obtained from `a` of phase i by 3, 6, 9, … steps have a limit ξ_i, and σ(ξ_i) = ξ_{i+1}. Put X_i = π(ξ_i). By (ii) neighbouring images have different letters, so they are the runs of X_{i+1}, with the letters of X_i as lengths. The first letters are b, 1, 1 by (i). *Uniqueness:* as the first letters are given, a known beginning of X_i gives one of X_{i+1}, made of its runs. X₀ begins with b, so these beginnings grow without end. By (iii), σ³ is primitive on each phase. So X_i is morphic and has uniform frequencies [Q].

*Order.* Let N(x) be the length of σ¹⁵(x), and Z(x) the number of its symbols y with π(y) = b. ξ_i is made of blocks σ¹⁵(x) with x in phase i, so f_i lies between the least and the greatest Z(x)/N(x) in phase i. N and Z are polynomials in u = k−1. For all pairs x, y with phases (1,0) or (0,2), 2,835 in number, the polynomial Z(y)N(x) − Z(x)N(y) has a positive constant term and no negative coefficient. The same holds for N−2Z in the phases 0, 1 and for 2Z−N in phase 2. As u ≥ 0, this gives the claimed order. ∎

**Remark (columns).** The *column* of a cut of X_i lists the letters after the corresponding cuts in X_{i+1}, X_{i+2}, …. *Every run below a letter b returns: the columns before and after it are equal.* *Proof:* a symbol determines the column of the cut before it. The program compares these infinite columns exactly, for every pair xy in (ii) with π(x) = b. ∎ In the terms of [TA] these rows give a finite returning table. The column of the cut 0 of X₀ is 1, 1, b, 1, 1, b, …, so the condition 16 ∤ b in [TA, Theorem 2(ii)] cannot be dropped.

## 4. Two loops that can be used in any order

> **Theorem 3.** Let k ≥ 1 and b = 16k. There are two disjoint closed intervals I₀, I₁, depending on k, and for every sequence e = (e₀, e₁, …) of zeros and ones a space X_e of smooth two-sided sequences over {1,b}, such that
>
> - (a) X_e is minimal and uniquely ergodic;
> - (b) for every j ≥ 0 and z ∈ X_e the letter b has a uniform frequency in 𝒟^{18j}(z), and it lies in I_{e_j}.
>
> So X_e ∩ X_{e′} = ∅ for e ≠ e′. The smooth two-sided sequences over {1,b} have exactly continuum many minimal subsystems and ergodic measures.

**We do not claim different letter frequencies in the rows themselves.**

*Proof.* *The two loops.* A state is a word x = x₀x₁…x₇ of digits; 0 stands for the letter 1 and 1 for b. It codes the letter π(x) of x₀. In a step with the digit d put t = x₁…x₇d. If π(x) = 1, the image is the one state t. If π(x) = b, it is the word t⁽¹⁾…t⁽¹⁶⁾, written k times, with t⁽¹⁾ = t. Here t⁽ʲ⁺¹⁾ arises from t⁽ʲ⁾ so: the initial digit stays; if it is 1, change the next digit; if it is 0, change the next digits up to the one after the first 1 among them. (So the column changes when one letter is crossed [TA, (1)]; the proof uses only (i) to (iv).) So the image has π(x) states, all coding the letter of x₁. Let T₀ and T₁ be the products of the 18 steps with the digits, from left to right,

  T₀: 101011010100100100,  T₁: 100100100100100100.

Let S be the set of the 44 states listed in [code/loops.py](code/loops.py). For both loops the programs check:

- (i) From S the rule is defined, it gives t⁽¹⁷⁾ = t⁽¹⁾, and after 18 steps the states that occur are those of S.
- (ii) Follow the neighbours as in Section 3, with the pairs (t⁽¹⁶⁾, t⁽¹⁾), through both loops in any order, until no new pair over S appears. This gives 66 pairs over S, and before every step the states of each pair have different digits x₁.
- (iii) For x ∈ S each of T₀(x), T₁(x) contains all 44 states.
- (iv) Let N_i(x) be the length of T_i(x) and Z_i(x) the number of its states that code b. For all x, y ∈ S the polynomial N₀(x)Z₁(y) − Z₀(x)N₁(y) in u = k−1 has a positive constant term and no negative coefficient.

Let I_i be the interval from the least to the greatest Z_i(x)/N_i(x), x ∈ S. By (iv), I₀ lies below I₁.

*The spaces.* Let B_m(x) = T_{e₀}T_{e₁}⋯T_{e_{m−1}}(x) for x ∈ S; T_{e₀} is applied last. By (ii) neighbouring images have different letters at every step. So the images are the runs, and their lengths are the letters of the row before. Let X_e be the set of all two-sided sequences all of whose factors occur in coded words B_m(x), m ≥ 0, x ∈ S. It is closed and invariant, and not empty, since |B_m(x)| ≥ 44^m by (iii).

*Tiling.* B_M(x) = B_m(T_{e_m}⋯T_{e_{M−1}}(x)) for M > m, and by (iii) B_m(x) occurs in every B_{m+1}(y). So each factor of z ∈ X_e occurs in B_M(x) for arbitrarily large M. By compactness z is, for every m, a concatenation of coded words B_m(y).

*Smoothness.* A run of z ∈ X_e is a complete run in some B_M(x), so its length is 1 or b. The factors of 𝒟(z) occur in the row one step before, and so on. After 18 steps this row is a B_{M−1}(x) for e⁽¹⁾, where e⁽ʲ⁾ = (e_j, e_{j+1}, …). So 𝒟^{18}(z) ∈ X_{e⁽¹⁾}. By induction z is smooth, and 𝒟^{18j}(z) ∈ X_{e⁽ʲ⁾}.

*Minimal.* A factor of an element of X_e occurs in some B_m(x), so in every B_{m+1}(y), so in every element of X_e.

*Uniquely ergodic.* Fix a word w. Let p_m(x) be the number of occurrences of w in the coded word B_m(x), divided by |B_m(x)|, and ℓ the greatest length of the words T₀(x), T₁(x). B_{m+1}(x) is made of at most ℓ words B_m(y), and each y ∈ S occurs. So the lengths |B_m(x)|, x ∈ S, differ at most by the factor ℓ, and p_{m+1}(x) is a weighted mean of the p_m(y) with all 44 weights at least δ = ℓ^{−2}, plus an error between 0 and |w|/44^m from the joints. So the difference r_m of the greatest and the least p_m(x) satisfies r_{m+1} ≤ (1−2δ)r_m + |w|/44^m, and tends to 0. The least value does not fall, so both converge to the same limit. By the tiling this is the uniform frequency of w in every z ∈ X_e. So X_e is uniquely ergodic [Q].

*Frequencies.* For z ∈ X_e, 𝒟^{18j}(z) ∈ X_{e⁽ʲ⁾} is a concatenation of coded words T_{e_j}(x). The share of b in each lies in I_{e_j}, so the uniform frequency does too. If e_j ≠ e′_j, no z lies in both X_e and X_{e′}. So there are continuum many minimal subsystems and ergodic measures. A compact metric space has no more closed subsets or Borel probability measures. ∎

## 5. A finite table with runs that do not return

The *type* of a letter is the letter with the column of the cut before it. A run *returns* if the columns before and after it are equal.

> **Theorem 4.** Let b = 16(2k+1), k ≥ 0. There is exactly one list W₀, …, W₅ of sequences over {1,b} with first letters b, 1, 1, 1, b, 1 and 𝒟(W_{i+1}) = W_i, indices modulo 6. They are smooth and morphic, and:
>
> - (a) the letter b has in them uniform frequencies f₁ < f₄ < f₅ < f₀ < 1/2 < f₃ < f₂;
> - (b) only finitely many types occur in all six together;
> - (c) in W₂ and in W₅ a positive share of the runs of length b does not return; in the other four rows all of them return.

The exceptions lie below letters b of W₁ and W₄. Crossing one changes only the ninth letter of the column. For b = 16 their shares among the runs of length 16 in W₂ and W₅ are .001491 and .000352.

*Proof.* *The table.* [code/six.py](code/six.py) lists 641 symbols x, each with a phase i modulo 6, a letter π(x), and words U(x), V(x) of symbols of phase i+1. If π(x) = 1, then |U(x)| = 1; put σ(x) = U(x). If π(x) = b, then |U(x)| = |V(x)| = 16; put σ(x) = U(VU)ᵏ. So |σ(x)| = π(x). Checked by program:

- (i) All symbols of U(x) and V(x) have the same π. Each phase has a seed; the seeds have the letters b, 1, 1, 1, b, 1, and U(seed) begins with the next seed.
- (ii) Follow the pairs of neighbours as in Section 3, starting from those in UVU for π(x) = b. For each pair the images have different letters.
- (iii) With U alone, every symbol leads in 30 steps to every symbol of its phase.

All joints in U(VU)ᵏ occur in UVU, and every image begins and ends with U. So (i)–(iii) serve for all k, and give the six sequences, their uniqueness and uniform positive frequencies of the symbols as in Section 3.

*(a)* is proved as in Section 3, with 42 steps and polynomials in k; all quotients of two phases with successive frequencies are compared with one ratio (1,700 polynomials).

*(b)* As in Section 3 a symbol determines its column. So at most 641 types occur.

*(c)* Let ℓ_h(x) be the length of the word after h steps from x. Letters alternate from run to run. So crossing the run below x changes the h-th letter of the column if and only if ℓ_h(x) is odd. Modulo 2, σ(x) counts as U(x) for even k and as V(x) for odd k. So modulo 2 the vector of all ℓ_h(x) is Mʰ applied to the vector of ones, with a 641×641 matrix M that depends only on the parity of k. By Cayley–Hamilton a coordinate that is 0 for 641 successive h stays 0. For both parities and h = 1, …, 650 (641 values after h = 9) the program finds odd ℓ_h(x) with π(x) = b only for h = 9 and the same 12 symbols, eight of phase 1 and four of phase 4. ∎

This answers the second point of [TA, §8] for b ≡ 16 mod 32 only: a finite table need not be returning.

## 6. What the examples show

*Cycles.* The rows of a cycle can be put into one sequence: expand one symbol again and again, and write the rows one after the other. Only the joints, about log N among N letters, disturb the run lengths. Take beginnings of length N that end with a row. The lengths of successive rows have quotients that tend to mean letters > 1. So each row of the last round has a share of at least w > 0 of the N letters, w independent of N. Let m_i be the limits of their mean letters, and m the mean of the whole beginning. For fixed L the means of L successive letters inside row i have the average m_i + o(1) as N → ∞. So the mean of L letters from a uniform place differs from m, on average, by at least wΣ|m_i − m| − o(1) ≥ wd − o(1), where d > 0 is the difference of two of the m_i. So this average is at least c = wd/2 > 0, independent of L, once the beginning is long enough, depending on L.

For the Kolakoski sequence K = 1221121221…, its own derivative, it is open whether this average tends to 0 as L → ∞, for beginnings much longer than L; see [FC, Proposition 8]. Exact expansion alone cannot suffice: a proof has to use something that the examples lack, for instance the alphabet {1,2}, or that K is its own derivative.

*Minimality.* It is open whether the space of all smooth two-sided sequences over {1,2} is minimal [MWW, p. 1]. Over {1,b} it is not if 8 | b [MA], and has continuum many minimal parts if 16 | b. So a proof for {1,2} cannot rest on the parities alone.

## 7. What is not claimed

**Nothing about {1,2}:** we know no such cycle or finite table there and exclude none. Nothing about sequences over {1,3} or {1,16k} that equal their own derivative, or about even b that 16 does not divide.

## 8. Prior work

*{1,3}.* By [JMPR] every smooth sequence over {1,3} has frequencies, which depend only on a sequence of types. [CH, Theorem 1.42] gives the letter frequencies over two odd letters when the first letters of the sequence and its successive derivatives are periodic from the second one on, and so the values in Theorem 1: **Theorem 1 is a case of known theory**.

*Many subsystems.* Such a family is known over {1,3}: by [JMPR] the space of smooth two-sided sequences is the disjoint union of uniquely ergodic spaces, one for each sequence τ of zeros and ones, minimal if and only if τ has infinitely many zeros (Theorem 4.3, for a recoding); see also [MWW, pp. 2–3]. For a + b even, [OD, Proposition 8] gives uncountably many ergodic measures.

*{1,b}, b even.* For 8 | b, [MA] has a cycle of two sequences with one frequency. We did not find Theorems 2, 3 or 4 in a short search (December 2026).

## 9. Checks

`check.sh` takes less than a minute (Python 3, standard library). `check.py`, `loops.py` and `six.py` make the checks for Theorems 2, 3 and 4. `columns.py`, `loops_second.py` and `six_second.py`, written separately, repeat them by other methods, except check (ii) of Theorem 2, and test the coded rows on the letters alone. Only `columns.py` checks the Remark, and only `six_second.py` goes beyond h = 641. `odd.py` tests Theorem 1.

## References

- [CH] J. Cassaigne, R. Henry, *Smooth sequences over two letters of same parity*, arXiv:2611.38850 (preprint, 2026).
- [FC] J. Paglino, *Repeats before the first parity conflict: a test for density 1/2 in the Kolakoski sequence, under a condition on averages*, [structure/first-conflict](../../structure/first-conflict/NOTE.md).
- [JMPR] D. Jamet, I. Marcovici, L. Poirier, T. de la Rue, *Frequency of patterns in smooth sequences over the alphabet {1,3}*, arXiv:2604.11387v3 (preprint, 2026).
- [MA] J. Paglino, *Unbalanced smooth words over {1,8}*, [relatives/mixed-alphabets](../mixed-alphabets/NOTE.md).
- [MWW] A. C. Mitchell, J. J. Walton, M. F. Whittaker, *Self-similarity and chain mixing of the full Kolakoski shift*, arXiv:2611.06878v2 (preprint, 2026).
- [OD] J. Paglino, *Letter frequency exactly 1/2, or a 2-adic odometer under every ergodic law on smooth sequences*, [structure/odometer-dichotomy](../../structure/odometer-dichotomy/NOTE.md).
- [Q] M. Queffélec, *Substitution Dynamical Systems – Spectral Analysis*, Lecture Notes in Mathematics 1294, Springer, 1987.
- [TA] J. Paglino, *When does crossing a run return? Smooth sequences over {1,b} and the divisibility of b by 2, 4 and 8*, [relatives/two-adic](../two-adic/NOTE.md).
