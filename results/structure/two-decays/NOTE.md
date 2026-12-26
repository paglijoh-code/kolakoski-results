# Decay conditions under which the Kolakoski sequence has density one half

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** Let K = 1221121221… be the Kolakoski sequence, which starts with 1 and equals its own run-length sequence. Whether the letter 2 has a density in K is open. We prove that it has density 1/2 if two quantities decay fast enough. One is the probability p_t that two random places of a long beginning have the same next letter and the same first t parities in their histories; it should be O(e^{−rt}). The other is the difference between the bias (#2−#1)/length of a block of 2^k letters and that of the whole beginning. Its mean may be C/k, if C·log(0.842/r) < 3.06; or differences beyond ε on one side should have frequency at most e^{−aεk+o(k)}, with any a, r > 0. **None of these conditions is proved for K.** The first excludes that a substitution generates K. We give a criterion for this first condition by counting pairs, whose hypothesis is open too, and show a limit of the first method.

**Status.** The proofs printed here are by hand and complete. Computer-assisted are only the numbers from [DB] in Proposition 4 and in the remark on [WE] in Section 9, and the bound 0.67285 in Section 7, which also uses [DB]. **The hypotheses of Theorems 1 and 5 and of Proposition 4 are open for K.**
- *Sources.* Unpublished write-ups made with several AI research tools. Theorems 1 and 5 and Propositions 2 to 4 were each rebuilt by at least one other AI reader.
- *Reading of this text.* An independent blind AI referee read the whole text line by line, rebuilt every proof, read and ran the checking programs, and tested Propositions 3 and 4 with a short program of its own. No gap was found. The referee did not open [BGM], [DC], [JÖP], [JW], [Ly], [Sh] and [WW]. Repairs were made after this reading; the same referee then checked the changed places only, and found them right. They concern one unnamed import, one bound in the proof of Proposition 3, the range of one claim in Section 6, the sentences on the search, one reason in the proof of Proposition 4, and notation and wording. The remark on [WE] in Section 9 was added after this. The same referee rebuilt its proof, tested its steps by a short program for t ≤ 6, and found no gap; the sentence in it that uses [DB] and the reason why at most three cuts are lost were supplied by the referee and have not been read by anyone else.

**Disclosure.** These results were discovered with AI research tools, directed by the author.

---

## 1. Definitions and result

Logarithms are natural unless written log₂. K(x, y] = K_{x+1}…K_y, and the *cut* x is the place after the first x letters. P(x) = K₁+…+K_x, P(0) = 0, and P^i is the i-th iterate. The run number y+1 of K occupies (P(y), P(y+1)]. It has the letter 1 if y is even and 2 if y is odd.

*Bias.* For a block I, β(I) = (#2−#1)/|I|, so its letter sum is |I|(3+β(I))/2. Put β_M = β(K(0, M]). Density 1/2 means β_M → 0.

*Windows.* For k ≥ 0 let

  D_k = limsup_{N→∞} (1/N)·Σ_{0≤x<N} |β(K(x, x+2^k]) − β_N|.

*Types.* The type with t digits of a cut x is u = (K_{x+1}; y₀, …, y_{t−1}) with y_i = P^i(x) mod 2. **Law of the cut:** x is uniform in {0, …, N−1}; share_N(u) is the probability of u. Up to the names of the digits these are the types of Shen [Sh]. Put

  p_t = limsup_{N→∞} Σ_u share_N(u)².

The sum is the probability that two independent cuts have the same type.

> **Theorem 1.** Suppose that p_t ≤ C′e^{−rt} for all large t, with some r > 0, and that for some A > 0.842/r
>
>   liminf_{s→∞} Σ_{s≤k<As} D_k < 3.06,
>
> where s runs through the integers. Then the letter 2 has density 1/2 in K. The second condition holds if D_k ≤ C/k for all large k, with C·log(0.842/r) < 3.06.

**What is not claimed.** For K neither D_k → 0 nor p_t → 0 is known. If a *column* (the infinite list y₀, y₁, …) has upper density d > 0, then p_t ≥ d²/2 for all t. K is morphic, that is, a letter-by-letter image of a fixed point of a substitution, if and only if only finitely many columns occur [PL, §3]. So the condition on p_t fails for a morphic K. It also fails over the alphabet {1, 3}, where P(x) ≡ x mod 2 and p_t ≥ 1/4.

## 2. Four facts

**Fact 1.** *For factors of K of length n, |β| ≤ 1/9+O(1/n), and the mean letter lies in [13/9−O(1/n), 14/9+O(1/n)].*

*Proof.* K has no factor 111 or 222. It has no factor 12121 or 21212, since the inner letters would give 111 in the run lengths. So K_x, K_{x+2}, K_{x+4} are not all equal: 2?2?2 contains 222 or is 21212, and 1?1?1 contains 111 or is 12121. So among the places of one parity in a factor the share of 2s is in [1/3, 2/3], up to O(1/n). Up to its end runs, a long factor is the expansion of a factor. Let p and q be the shares of 2s in the parity classes of the latter, p for the runs of 2s. Then the share of 2s is (1+p)/(2+p+q)+O(1/n), and (1+p)/(2+p+q) is in [4/9, 5/9]. ∎

So m\* := limsup_M |β_M| ≤ 1/9.

**Fact 2.** *D_{k+1} ≤ D_k.* A window of 2^{k+1} letters consists of two of 2^k letters, and a shift by 2^k changes the average by O(2^k/N).

**Fact 3.** *Under the hypotheses of Theorem 1, D_k → 0.* There are at most 2^{t+1} types with t digits, so p_t ≥ 2^{−t−1} and r ≤ log 2. Hence A > 1.2. If the sum over s ≤ k < As is less than 3.06, its last term is at most 4/((A−1)s) for large s. Use Fact 2.

**Fact 4.** *If D_k → 0, then β_M − β_{P(M)} → 0.* Compare both with β(window) and average over the cuts x < M. The first mean has limsup at most D_k. The second is at most P(M)/M ≤ 2 times the mean over x < P(M). So limsup|β_M−β_{P(M)}| ≤ 3D_k for every k.

## 3. Tiles and the change of law

*Tiles.* The t-tile of a cut x is T_t(x) = K(P^t(x), P^t(x+1)]. We call t its *height*. Let L_t be its length and F_t its bias. T₀(x) is the letter K_{x+1}. The letters of T_t(x) are the run lengths of T_{t+1}(x), and the parity of P^t(x) gives its first letter. By induction:
- T_t depends only on the type with t digits, and L_{t+1} = L_t(3+F_t)/2 also depends only on t digits.
- *Sibling signs.* Changing only the last digit y_{t−1} exchanges 1 and 2 in T_t. So F_t(u′1) = −F_t(u′0), also for strings that do not occur.

*The laws Q_t.* Fix N. The tiles T_t(x), x < N, fill K(0, P^t(N)] exactly. Let β_{(t)} be the bias of this prefix and

  Q_t(u) = share_N(u)·N·L_t(u)/P^t(N).

This is a probability on the types with t digits (the ancestor of a uniform place of K(0, P^t(N)]), with E_{Q_t}F_t = β_{(t)} and P^{t+1}(N) = P^t(N)(3+β_{(t)})/2. So for a type u′ with t digits and a further digit y

  Q_{t+1}(u′y) = Q_t(u′)·(3+F_t(u′))/(3+β_{(t)})·share_N(u′y)/share_N(u′).   (3.1)

Let δ_t(N) = E_{Q_t}|F_t−β_{(t)}| and δ_t = limsup_N δ_t(N).

*Choice of N.* Suppose D_k → 0 and m\* > 0, and fix t. Take M_n → ∞ with |β_{M_n}| → m\*, and let N be the largest number with P^t(N) ≤ M_n. As P^t(N+1)−P^t(N) ≤ 2^t, |β_{(t)}| → m\*. Fact 4 with M = P^i(N), i = t−1, …, 0, gives |β_{(i)}| → m\* for all i ≤ t, with one common sign. So for large N of this sequence, for all i ≤ t,

  |β_{(i)}| ≥ m := m\*/2, 3+β_{(i)} ≥ 3−m\*−o(1), δ_i(N) ≤ δ_i+o(1).   (3.2)

## 4. Few types carry a share of the cuts

> **Proposition 2.** Suppose D_k → 0 and m\* > 0, and let 0 < κ < 1. There are c₀, C₀ > 0, depending only on κ and m\*, such that for all integers 1 ≤ s < t with
>
>   Σ_{s≤i<t} δ_i ≤ 2(3−m\*)(1−κ)
>
> we have p_t ≥ c₀(t+1)^{−C₀}·b^{−s}, where b = 2(14/13)² = 2.3195…

*Proof.* Take N as in (3.2) and let Δ = Σ_{s≤i<t}δ_i(N). For large N, Δ ≤ 6. Put B = 24/κ,

  A_r = Σ_{s≤i<r}|F_i−β_{(i)}|, g_r = min(A_r/B, 1), Φ_r = E_{Q_r}g_r.

So Φ_s = 0.

*One step.* g_{r+1} depends on r digits only. Sum (3.1) over the last digit: Φ_{r+1} = E_{Q_r}[g_{r+1}(3+F_r)/(3+β_{(r)})]. The factor is 1+(F_r−β_{(r)})/(3+β_{(r)}) and lies in [0, 2]. Also g_{r+1} ≤ g_r+|F_r−β_{(r)}|/B. Hence

  Φ_{r+1} ≤ Φ_r + E_{Q_r}[g_r(F_r−β_{(r)})]/(3+β_{(r)}) + 2δ_r(N)/B.

As 0 ≤ g_r ≤ 1 and F_r−β_{(r)} has Q_r-mean 0, the expectation on the right is at most E_{Q_r}(F_r−β_{(r)})⁺ = δ_r(N)/2.

*Sum.* Φ_t ≤ Δ/(2(3−m\*−o(1)))+2Δ/B ≤ (1−κ)+κ/2+o(1). Let 𝒢 be the set of types with t digits and A_t < B. Then Q_t(𝒢) ≥ 1−Φ_t ≥ κ/3 for large N.

*Count.* If F_i does not have the sign of β_{(i)}, then |F_i−β_{(i)}| ≥ m. On 𝒢 this happens for at most J = ⌊B/m⌋ heights s ≤ i < t. At each other height the letter and y₀, …, y_{i−2} determine y_{i−1}, by the sibling signs. So a type in 𝒢 is determined by its letter, y₀, …, y_{s−2}, y_{t−1}, the set of exceptional heights, and the digits there. Hence |𝒢| ≤ 2^{s+1}·2^J(t+1)^J.

*Back to the uniform cut.* Let u ∈ 𝒢, and let v be its type with s digits. By (3.1)

  Q_t(u) = share_N(u)·[L_s(v)N/P^s(N)]·Π_{s≤i<t}(3+F_i)/(3+β_{(i)}).

The product is at most e^{A_t/2} ≤ e^{B/2}. By Fact 1, L_{i+1} ≤ (14/9)L_i+O(1), so L_s ≤ C₁(14/9)^s, and P^s(N) ≥ ((13/9)^s−o(1))N for fixed s. So for large N the bracket is at most 2C₁(14/13)^s, and share_N(𝒢) ≥ c(13/14)^s with c = κe^{−B/2}/(6C₁). By Cauchy–Schwarz Σ_u share_N(u)² ≥ share_N(𝒢)²/|𝒢|, for infinitely many N. The factors that depend on s give (13/14)^{2s}2^{−s} = b^{−s}. ∎

Here log b = 0.8413… < 0.842.

**From heights to windows.** Let θ < θ\* := log₂(13/9) = 0.5305…, n = 2^{⌊θi⌋} and M = P^i(N). If a tile T is moved by j places, its #2−#1 changes by at most 2j. The mean over 0 ≤ j < n gives

  |T|·|β(T)−β_M| ≤ Σ|β(K(x, x+n])−β_M| + n,

where x runs over the |T| cuts before the letters of T. Sum over the N tiles and divide by M. As limsup N/M ≤ (9/13)^i,

  δ_i ≤ D_{⌊θi⌋}+q^i, q = (9/13)·2^θ < 1.   (4.1)

Let D(y) = D_{⌊y⌋} for real y ≥ 0; it does not increase. Given s and A, put i₀ = ⌈s/θ⌉ and i₁ = ⌈As/θ⌉. Then

  Σ_{i₀≤i<i₁}D(θi) ≤ D(θi₀)+(1/θ)∫_{θi₀}^{θi₁}D(y)dy ≤ D_s+(1/θ)Σ_{s≤k<As}D_k+D_{⌊As⌋}.

If D_k → 0, then

  Σ_{i₀≤i<i₁}δ_i ≤ (1/θ)·Σ_{s≤k<As}D_k+o(1) as s → ∞.   (4.2)

*Proof of Theorem 1.* Suppose m\* > 0. By Fact 3, D_k → 0. By Fact 1, 2(3−m\*) ≥ 52/9. Take θ = 0.53; then θ·52/9 > 3.062. By hypothesis and (4.2) there are a fixed κ > 0 and arbitrarily large s with Σ_{i₀≤i<i₁}δ_i ≤ 2(3−m\*)(1−κ). Proposition 2, for i₀ and i₁, gives with i₀ ≤ i₁/A+1

  p_{i₁} ≥ c·(i₁+1)^{−C₀}·exp(−(log b/A)·i₁)

with c > 0 independent of s. But p_{i₁} ≤ C′e^{−r·i₁}, and r > 0.842/A > log b/A. For large s this is a contradiction. So m\* = 0.

If D_k ≤ C/k for large k, then Σ_{s≤k<As}D_k ≤ C·log A+o(1). If C·log(0.842/r) < 3.06, some A > 0.842/r has C·log A < 3.06. ∎

## 5. A condition on large window errors

> **Theorem 5.** Suppose that p_t ≤ e^{−rt} for some r > 0 and infinitely many t. Suppose that for some a > 0 and each fixed ε > 0, as k → ∞,
>
>   limsup_{N→∞} (1/N)·#{0 ≤ x < N : β(K(x, x+2^k]) ≤ β_N−ε} ≤ e^{−aεk+o(k)}.   (T)
>
> Then the letter 2 has density 1/2 in K. The same holds with "≥ β_N+ε" in (T).

In the window length n the bound is a power n^{−cε+o(1)}. As conditions on the errors alone, (T) and that of Theorem 1 are independent: (T) allows slow decay of D_k, but not errors of fixed size with probability c/k.

*Proof.* (T) for a implies (T) for every smaller a, so let a ≤ 1/100. Let X_k(x) = (β_N−β(K(x, x+2^k]))⁺, and let B_k be the limsup over N of the logarithm of the mean of e^{akX_k}. For η > 0, (T) for the finitely many ε = jη ≤ 2, j ≥ 1, gives B_k ≤ akη+o(k). So B_k = o(k). By Jensen the mean of X_k has limsup at most B_k/(ak). The signed errors have mean O(2^k/N), so D_k ≤ 2B_k/(ak) → 0. Suppose m\* > 0.

Let A > 1. For large t let k = ⌊t/(2A)⌋ and s = 2k, and take N as in (3.2), so large that log mean e^{akX_k} ≤ B_k+1/2 for the prefixes of length P^i(N), s ≤ i < t. For i ≤ t put Q_i(u) = share_N(u)·N·L_i(u)/P^i(N) on the types u with t digits. So Q_{i+1} = Q_i·(3+F_i)/(3+β_{(i)}). Let Y_i = (β_{(i)}−F_i)⁺.

*Heights.* Let s ≤ i < t. As for (4.1), Y_i is at most the mean of X_k, for the prefix of length P^i(N), over the cuts before the letters of the tile, plus 2^k/L_i. A tile can be short: the letter 1 with digits 0, …, 0 stays 1. But there are N tiles, so for large N those with L_i < 4ak2^k have together Q_i-weight at most 4ak2^k·N/P^i(N) ≤ 8ak2^k(9/13)^i. As Y_i ≤ 2, e^{akY_i} ≤ e^{2ak} there. As i ≥ 2k and 2(9/13)²e^{0.02} < 0.98, they add at most 8ak(0.98)^k to E_{Q_i}e^{akY_i}. For the other tiles ak2^k/L_i ≤ 1/4. Jensen in each of them, and the sum with the weights L_i/P^i(N), give for large t

  log E_{Q_i}e^{akY_i} ≤ B_k+1.

*Entropy.* Let Z_i = Σ_{s≤j<i}E_{Q_s}Y_j, and let

  H_i = Σ_{s≤j<i}E_{Q_s}log((3+β_{(j)})/(3+F_j)),

the relative entropy of Q_s with respect to Q_i. So H_i ≥ 0. As 2 ≤ 3+F_j ≤ 4, a positive logarithm is at most Y_j/2, and a negative one is at most −(F_j−β_{(j)})/4. Hence

  H_i ≤ Z_i/2 and Σ_{s≤j<i}E_{Q_s}|F_j−β_{(j)}| ≤ 3Z_i.

Jensen under Q_s gives log E_{Q_i}e^{akY_i} ≥ ak·E_{Q_s}Y_i−H_i. So ak(Z_{i+1}−Z_i) ≤ Z_i/2+B_k+1. As Z_s = 0,

  Z_t ≤ 2(B_k+1)·e^{(t−s)/(2ak)} = o(t).

*Count.* Let 𝒢 be the set of types with Σ_{s≤j<t}|F_j−β_{(j)}| ≤ 6Z_t. So Q_s(𝒢) ≥ 1/2. On 𝒢 at most J = 6Z_t/m = o(t) heights have the wrong sign. As in Proposition 2, |𝒢| ≤ 2^{s+1}Σ_{j≤J}C(t, j)2^j = 2^s·e^{o(t)} (binomial coefficients) and share_N(𝒢) ≥ c(13/14)^s. By Cauchy–Schwarz p_t ≥ b^{−s}e^{−o(t)} ≥ e^{−(log b/A)t−o(t)}. This holds for every A > 1. So p_t ≥ e^{−o(t)}, a contradiction.

*The other side.* Change the sign inside ( )⁺ in X_k and Y_i; the steps up to *Heights* do not change. Take expectations under Q_t, and let R_i = Σ_{i≤j<t}E_{Q_t}Y_j. The relative entropy of Q_t with respect to Q_i is at least 0 and at most R_i/2. So ak(R_i−R_{i+1}) ≤ R_i/2+B_k+1. With c = 2(B_k+1) and 2ak > 1 this is R_i+c ≤ (1−1/(2ak))^{−1}(R_{i+1}+c). From R_t = 0 downwards, R_s ≤ c·(1−1/(2ak))^{−(t−s)} = o(t). As before Σ_{s≤j<t}E_{Q_t}|F_j−β_{(j)}| ≤ 3R_s. On a set 𝒢 with Q_t(𝒢) ≥ 1/2 the sum of the |F_j−β_{(j)}| is at most 6R_s. So Q_t ≤ e^{3R_s}Q_s there, and Q_s(𝒢) ≥ e^{−3R_s}/2 = e^{−o(t)}. The count ends the proof as before. ∎

## 6. The border of the method

The number 2(3−m\*) is best possible, at least for m\* ≤ 1/100, for a proof of Proposition 2 that uses only (3.1), the sibling signs, the stable bias and bounds for the lengths.

A *tree of masses* is a probability U on infinite strings (a; y₀, y₁, …), a ∈ {1, 2}, y_i ∈ {0, 1}, with functions F_t of the letter and the first t digits: F₀(1) = −1, F₀(2) = 1, |F_t| ≤ 1, and F_t(u′1) = −F_t(u′0) for t ≥ 1. Let L₀ = 1, L_{t+1} = L_t(3+F_t)/2, Q_t = L_t·U/E_U L_t, β_t = E_{Q_t}F_t, δ_t = E_{Q_t}|F_t−β_t|, and let p_t be the sum of the squares of the U-masses of the strings with t digits. Then (3.1) holds with U for share_N. **There are no words or windows here.**

> **Proposition 3.** Let 0 < m ≤ 1/100 and 0 < η ≤ 1/5. There is c₁ = c₁(m, η) > 0 such that for every integer ℓ ≥ 2 there is a tree of masses with β_t = −m for all t, |F_t| ≤ 5m for t ≥ 1, p_t ≤ C′e^{−rt} for r = c₁/ℓ, and
>
>   2(3−m)/log ℓ ≤ liminf tδ_t ≤ limsup tδ_t ≤ 2(3−m)(1+3η)/log ℓ.

So no number g > 2(3−m) will do. Put A = 2(log b)/r. For small η and then large ℓ the sums of δ_i over s ≤ i < As have limsup below g. With g in place of 2(3−m\*), Proposition 2 would give p_t ≥ e^{−rt/2} up to a power of t, which is false.

*Proof.* Put c = m/(3−m), M = 1/(2c·log ℓ), d = 4/c and x_t = M/(t+d). Then x₁ < 1/5. Masses below are under Q_t, and strings of mass 0 get any values of modulus at most 5m with the sibling signs. A string with value f passes the factor (3+f)/(3−m) to its two children together: 1+2c for f = m, and 1 for f = −m. Let U(1) = (1+m)/2. The letters 1 and 2 pass on (1+m)/(3−m) ≥ 1/3 and 2(1−m)/(3−m).
- *The string X.* X_t, t ≥ 1, starts with the letter 1, is a child of X_{t−1}, and has value m and mass x_t.
- *Waiting strings.* The sibling E_t of X_t has value −m and, for t ≥ 2, mass r_t = (1+2c)x_{t−1}−x_t > 0. For j ≥ 2, E_j is continued through height ℓj by the child with value −m, with probability 1; so its mass stays r_j. Then its children are coin strings. The children of E₁ are coin strings.
- *Coin strings.* All children of the letter 2 and of coin strings are coin strings. Let y_t be their total mass, u_t = x_t/y_t. The two children have the values ±v_t, v_t = m(1+2u_t)/(1−2ηu_t), and v_t has conditional probability ηu_t.

*Bias and errors.* Below we show 0 < u_t ≤ 1. Then m ≤ v_t ≤ 5m. The coin strings have mean −m(1+2u_t), so β_t = mx_t−m(1−x_t−y_t)−my_t−2mx_t = −m, and by induction Q_t is a probability. As F_t+m has mean 0, δ_t is twice the mean of its positive part. This comes from X_t and from the coin strings with value v_t, of mass ηx_t. So δ_t = 2x_t(2m+η(v_t+m)) lies between 4mx_t and 4mx_t(1+3η), and 4mM = 2(3−m)/log ℓ.

*The mass y_t.* y₁ = 2(1−m)/(3−m) > x₁. For t ≥ 2 put a = max(2, ⌈t/ℓ⌉)−1. The waiting strings come from E_j, a < j ≤ t. The sum of these r_j telescopes, and 2cM = 1/log ℓ, so

  y_t = 1−x_a−(1/log ℓ)·Σ_{a≤i<t}1/(i+d).

The sum is at most log((t+d−1)/(a+d−1)). With t ≤ ℓ(a+1) and log z ≥ 1−1/z,

  y_t ≥ (M/(a+d−1))·(2c((ℓ−1)d−2ℓ+1)/ℓ−1) ≥ (M/(a+d−1))·(3−4c) ≥ x_t.

The sum is at least log((t+d)/(a+d)). With ℓa ≤ t+ℓ and log z ≤ z−1, y_t ≤ 2cM(ℓ(a+d)−t)/(t+d) ≤ Gx_t, G = ℓ(8+2c). Also y₁ ≤ Gx₁. So 1/G ≤ u_t ≤ 1.

*Decay.* Given a string, the next digit has the same law under U as under Q_{t+1}. X goes on with probability less than 1/(1+2c). A choice in a coin string has probability at most 1−η/G. A string with t digits agrees with X up to height ⌊t/(2ℓ)⌋, or consists of coin strings from height t/2+1 on, at the latest. So its U-mass is at most a constant times e^{−rt}, r = min(c/(2ℓ), η/(2G)). This bounds p_t too. As G ≤ 9ℓ, c₁ = min(c/2, η/18) will do. ∎

**This is not an example for K.** If K_{x+1} = 1, the (t+1)-tile of x is the t-tile of the cut P(x). So F_{t+1}(1; y₀, …, y_t) = F_t(1+y₀; y₁, …, y_t), and the same for L. In the tree only X has F_t = m for all t ≥ 1. So X would equal its shift, and its lengths would not grow, which is false.

**The tree violates (T) on both sides,** read at heights: F_t under Q_t for the windows, t for k. The error F_t+m is 2m on X_t, of mass M/(t+d), and −(v_t−m) ≤ −2m/G on coin strings of mass (1−ηu_t)y_t ≥ 0.8x_t. Neither mass decays exponentially in t.

## 7. Pairs of cuts, and a test for the condition on p_t

In this section D_t(N) and Q_t(N), also written D_t and Q_t, are counts, not the quantities of Sections 1 and 3, and T(n) is a weight. Let E_t(N) be the number of ordered pairs of cuts below N whose first t parities agree, and D_t(N) the number of those with different next letters. Put Q_t = E_t−2D_t ≥ 0, e_t = limsup E_t(N)/N², z_t = limsup Q_t(N)/N² (N → ∞ at fixed t) and a_t = z_t/e_t. The pairs with equal types number E_t−D_t = (E_t+Q_t)/2, so

  e_t/2 ≤ p_t ≤ e_t.   (7.1)

> **Proposition 4.** Let Λ ≥ (limsup P(N)/N)², Λ < 3.44, a⁎ = 0.7(3.44−Λ)/Λ and a < a⁎ (this a is not the rate in (T)).
> - (a) If a_t ≤ a for all large t, then p_t ≤ C′e^{−rt} with r = log(3.44/(Λ(1+a/0.7))) > 0. If this holds only for a set of t of lower density d > 0, every rate below dr is possible. Upper density d > 0 gives such a rate for infinitely many t, enough for Theorem 5.
> - (b) If a_t ≤ a for infinitely many t, then p_t → 0. No rate follows.
>
> By hand Λ = (14/9)² and a⁎ > 0.295. With the computer-assisted bound limsup P(N)/N ≤ 1.50005 [DB, Theorem C], a⁎ > 0.370, and a = 0.370−ε gives r ≥ 0.934ε.

**The hypotheses on a_t are open.**

*Comparison with [Consecutive matches](../column-match-runs/NOTE.md).* That test takes h_t = limsup (Q_t(N)/E_t(N)), whereas a_t divides two separate upper limits. We have a_t ≤ h_t by bounding Q_t(N) by (h_t+ε)E_t(N) for all sufficiently large N and then sending ε to zero. The sixteen-lift result gives e_t → 0 if liminf h_t < 0.43253, hence p_t → 0 by (7.1). This last implication uses the equivalence of decay of e_t and p_t, and gives no exponential rate. The larger threshold for h_t cannot simply be applied to a_t.

*Proof.* *Components.* For a fixed next letter, the first t parities of x+1 are a permutation of those of x, by induction on t. So over equal letters equality passes in both directions. The pairs counted by E_t(N) form segments on diagonals: n equal letters, n+1 pairs, different letters before and after. All but O(N) avoid the border. There are D_t+O(N) components, so Σ(n+1) = E_t and Σ(n−1) = Q_t+O(N).

*Children.* Let u be the common word of a component, with A letters 2 and B letters 1. Under P it goes to a component for P(N) and t−1 digits. At each end the two outer runs have one letter and the lengths 1 and 2, so one more letter agrees, and the child has n+A+2 equal letters. Its common run boundaries determine the parent: all letters of the child agree, so the boundaries common to both places are exactly the pairs (P(x), P(x′)) of one parent.

*3B−4A ≤ 4 away from the border.* If u has two runs or more, its end runs are single letters, since the letters before and after differ and triples do not occur. Remove inner runs in groups of six. The three runs of one letter in a group have total length 4 or 5, by the proof of Fact 1; so a group adds at most 15−16. With j = 0, …, 5 inner runs left, the maxima of 3B−4A are −1, 2, 1, 4, 3, 2 (Fact 1 again for j = 5). A word with one run is a single letter. So the child has at least m(n) = ⌈10(n+1)/7⌉ equal letters; at the border this holds up to O(1).

*A weight.* Let T(n) = 1.7n−0.3, except for T(0)=0, T(2)=3.44, T(3)=4.82, T(5)=8.4, T(9)=15.14, T(10)=16.86, T(16)=27.05, T(20)=33.72.

T increases. Put G(n) = T(n)−n+1. Then G(n) ≥ 0.7(n+1), and T(m(n)) ≥ 3.44·G(n). For the unchanged n the second claim follows from (17/7−2.408)(n+1)+1.7(m(n)−10(n+1)/7) ≥ 0.3, which holds for n ≥ 14, and for n ≥ 2 if 7 does not divide n+1. The cases n = 0, 1, 2, 3, 5, 6, 9, 10, 13, 16, 20 are one multiplication each.

*Contraction.* Let G_t(N) be the sum of G(n) over the components and g_t = limsup G_t(N)/N². With one more digit a component survives whole or disappears, so g_{t+1} ≤ g_t. Also 0.7e_t ≤ g_t < ∞. The sum of T(n) over the components for P(N) and t−1 digits is G_{t−1}(P(N))+Q_{t−1}(P(N))+O(N), and T ≥ 0. So this is at least 3.44·G_t(N)−O(N), and

  3.44·g_t ≤ Λ(g_{t−1}+z_{t−1}) ≤ Λ(1+a_{t−1}/0.7)g_{t−1}.

Each t with a_{t−1} ≤ a gives a factor e^{−r}. With (7.1) this proves both parts. ∎

*What is known:* a_t < 0.67285 for every t ≥ 2. This is computer-assisted twice: by an exact certificate, and by the bound liminf P(N)/N ≥ 1.49995 from [DB, Theorem C]. With 13/9 from Fact 1 instead, the same certificate gives 0.72806. The argument by hand is written at the head of [code/pairs.py](code/pairs.py), which checks [code/certificate.txt](code/certificate.txt). Proposition 4 needs much more.

## 8. Numerical evidence

Computed twice, with two programs written separately by AI tools that agree on every number given here; used in no proof (one of them is [code/numbers.cpp](code/numbers.cpp)). For the prefix of length N = 2²⁸, the mean of |β(K(x, x+2^k])−β_N| over x < N is

|k|2|5|10|15|20|
|---|---|---|---|---|---|
|mean|0.2222|0.03550|0.003066|0.000482|0.0000823|
|k·mean|0.4445|0.1775|0.0307|0.0072|0.0016|

The sum over 2 ≤ k ≤ 20 is 0.462. For N = 1,677,721,600 the number 2^{t+1}·Σ_u share_N(u)² lies between 1.0000 and 1.0200 for 6 ≤ t ≤ 24. This proves nothing about the limsups.

## 9. Comparison

- **[FC, Proposition 8, Corollary 5].** The window condition there is ΣW(k) < ∞, W(k) being the supremum over N ≥ 2^k of the mean in D_k. It implies that of Theorem 1. On columns less is asked: upper density 0 of each. It is open too, as are all conditions below.
- **[FG, Theorem 1a].** The condition (W4), on guessing three hidden digits of an old ancestor, also implies density 1/2.
- **[AS, Theorem B(d)].** For an ergodic law equal to its own run-length derivative and not invariant under 1 ↔ 2, and under a tightness condition, the collision probability of n-letter words is not O(n^{−s}) for any s > 1.

**Remark on [WE].** Let H(n, N) be the Shannon entropy of the word of n letters at a uniform place among the first N places of K. *If p_t ≤ C′e^{−rt} for infinitely many t, with some r > 2·log(14/13) = 0.148…, then H(n, N) − log n is unbounded over the pairs n ≤ N.* With [DB, Theorem C] in place of Fact 1 the same proof covers every r > 0.000134 (computer-assisted). For smaller r we do not know this, and we know no converse.

*Proof.* Fix t and let n = 8·max L_t + 1, the maximum being over all t-tiles. Let the windows of n letters at x and x′ be equal. Take run lengths t times, using only run boundaries inside the windows. At each height the boundaries that remain correspond, with equal parities and equal letters. If at most three cuts are lost at one end at some height, those lost there at the next height are the run boundaries among at most four successive cuts. Four boundaries in a row would give 111 one height further up, so again at most three are lost. A window of n letters contains P^t(z) for at least eight cuts z, so two successive cuts z, z+1 of height t remain, and the corresponding cut z′ has the type of z with t digits. At most n pairs (x, x′) lead to one pair (z, z′). Let M be the least cut with P^t(M) ≥ N+n. For large N the two windows at independent uniform places are therefore equal with probability at most 2n(M/N)²p_t, and M/N ≤ 2(9/13)^t by Fact 1. By Jensen's inequality the entropy is at least the negative logarithm of this probability. As n = O((14/9)^t) by Fact 1,

  H(n, N) − log n ≥ log(1/p_t) − 2t·log(14/13) − C₀

with a constant C₀ independent of t. ∎

We know no implication between our conditions and those of [FG] or [AS].

*Earlier work.* The types are those of Shen [Sh, Conjecture 2.1], who conjectures that each type with t digits has density 2^{−t−1}; this contains density 1/2. The parity histories also occur in [DC]. Theorem 5 there proves density 1/2 if the density exists, the sequence has k-normal prefixes for arbitrarily large k, and certain blocks are represented by their beginnings. Choosing an ancestor with probability proportional to its length is standard for branching random walks and cascades [Ly], [WW]. Conditions in which an error c/n is allowed up to a critical c are known for g-measures [JÖP]. Linear equations for pair correlations are known for substitutions [BGM]. In a short search on 24 December 2026 we did not find Theorem 1 or Propositions 2 to 4. The proof of Theorem 5 uses the entropy inequality of Donsker and Varadhan together with a Gronwall recursion, a scheme known from work on particle systems [JW, Lemma 1 and the proof of Theorem 1 there]; in a second short search on the same day we found neither Theorem 5 nor an upper tail bound for the window errors of the Kolakoski sequence.

## References

- [BGM] M. Baake, F. Gähler, N. Mañibo, *Renormalisation of pair correlation measures for primitive inflation rules and absence of absolutely continuous diffraction*, Comm. Math. Phys. 370 (2019), 591–635, arXiv:1805.09650.
- [DC] A. Della Corte, *Kolakoski sequence: links between recurrence, symmetry and limit density*, arXiv:2002.08306v7.
- [JÖP] A. Johansson, A. Öberg, M. Pollicott, *Unique Bernoulli g-measures*, arXiv:1004.0650.
- [JW] P.-E. Jabin, Z. Wang, *Quantitative estimates of propagation of chaos for stochastic systems with W^{−1,∞} kernels*, arXiv:1706.09564.
- [Ly] R. Lyons, *A simple path to Biggins' martingale convergence for branching random walk*, arXiv:math/9803100.
- [Sh] B. Shen, *A uniformness conjecture of the Kolakoski sequence, graph connectivity, and correlations*, arXiv:1703.00180v3.
- [WW] E. Waymire, S. Williams, *A general decomposition theory for random cascades*, Bull. Amer. Math. Soc. 31 (1994), 216–222.

Notes of the author in this repository:

- [AS] [The sorted address spectrum of smooth words dilates by the mean letter](../../measures/address-spectrum/NOTE.md)
- [DB] [The frequency of 2s in the Kolakoski sequence lies in [0.499975, 0.500025]](../../density/density-bound/NOTE.md)
- [FG] [Four guesses for three phase bits: a zero-or-one-half dichotomy for the Kolakoski sequence](../../density/four-guess-dichotomy/NOTE.md)
- [FC] [Repeats before the first parity conflict: a test for density 1/2 in the Kolakoski sequence, under a condition on averages](../first-conflict/NOTE.md)
- [PL] [Parity lock is equivalent to morphicity for the Kolakoski word](../parity-lock-morphicity/NOTE.md)
- [WE] [The entropy of a window of the Kolakoski sequence at a uniform place](../../entropy/window-entropy/NOTE.md)
