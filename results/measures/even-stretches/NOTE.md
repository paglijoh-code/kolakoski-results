# How often does the stretch between two letters stay even? One count that would prove Dekking's law ergodic

**Author:** Johnny Paglino

*Version 1.2 (24 December 2026). New in version 1.2: a better bound by hand for the constant D in (1.1). So the rates 0.402 and 0.598 in Theorems 1 and 2 are now proved by hand (before: 0.554 and 0.446 by hand). New in version 1.1: a report on a literature search in Section 7.*

**Abstract.** Expand a letter 1 or 2 again and again: each letter becomes a run of that length, runs alternate, and the first letter of each new row is free. After d steps this gives a *tile* of height d. Choose a random tile, with probability proportional to its length, and two random letters in it. Take the stretch between them and expand it n − 1 times with fair first letters. This gives n words, the stretch itself being the first. Let F(n,d) be the probability that the two letters are equal and that all n words have even length. Dekking's law is a natural shift-invariant probability on the smooth sequences, and it is open whether it is ergodic. We prove: **if F(n,n) ≤ 2^{−0.402n} for infinitely many n, then Dekking's law is ergodic**, and then almost every sequence drawn from it has equally many 1s and 2s in the limit. A much weaker bound, F(n,n) ≤ 2^{−cn} for infinitely many n with one c > 5.03·10⁻¹⁰, would give smooth sequences in which both letters have frequency exactly 1/2. The rate 0.402 is proved by hand. The number 5.03·10⁻¹⁰ is computer-assisted; by hand it is 1.76·10⁻⁴. A signed form of the count needs less. If the height d may be chosen freely for each n, the condition is equivalent to ergodicity, so the content is a rate. **No such bound is proved here.** For n ≤ 12 the count is close to its trivial part (2/3)ⁿ = 2^{−0.585n}, which proves nothing about large n. Nothing follows for the Kolakoski sequence itself.

**Status.** Theorems 1, 2, 3 and Proposition 4 are proved by hand from results of our earlier notes, which are named where they are used. The exception is the value 5.03·10⁻¹⁰ in (1.1) and in Theorem 1(b): it is [DZ, Theorem 23], which is computer-assisted. The thresholds 0.402 and 0.598 do not use it. *The bound D < 1.76·10⁻⁴ by hand* is new in version 1.2. One AI reader proved it, and a second one rebuilt the proof. The wording of the changes in version 1.2 has been read by nobody else. *The other parts.* The criterion in both forms (Theorems 1 and 2) was found by a second AI tool that worked in parallel. One AI reader checked that write-up, repaired the proof of (2.2) and added Theorem 3. An independent blind AI referee then read the text of version 1 line by line, including (2.2), (3.2), Theorem 3 and the model of Section 5. It compared the cited statements with the public versions of [SR], [FL], [OD], [DL], [DZ] and [AG], recomputed the counts for n ≤ 8 with a separate program, and ran `check.sh`. It found no gap, and its repairs are applied. This referee did not repeat the proofs of the cited notes and did not open [De]. The comparison with [EP] and with [SR, Corollary 7] in Section 7 was added after this reading. The same referee then read it against both notes and corrected it; these corrections have had no second reader. A literature search made in December 2026, after this reading, is reported in Section 7.

**Disclosure.** This result was discovered with AI research tools, directed by the author.

---

## 1. The count and the results

**Expansions.** Letters are 1 and 2. For a word w and a letter a let E_a(w) be the word whose run lengths are the letters of w, whose first letter is a, and whose letters alternate from run to run. So E₁(211) = 1121 and E₂(211) = 2212. A *tile of height d* is a word

t = E_{a_d}(… E_{a₂}(E_{a₁}(r)) …), r, a₁, …, a_d ∈ {1,2}.

We count tiles by the string (r; a₁, …, a_d), so there are 2^{d+1} of them. Since E₁(w) and E₂(w) are complementary, their letter sums add up to 3|w|; so the 2^{d+1} tiles of height d have total length 2·3^d [SR, (1.3)].

**Staying even.** Let w be a word and s₁, s₂, … independent fair letters. Put w⁰ = w and w^j = E_{s_j}(w^{j−1}). Let

Even_n(w) = the probability that w⁰, w¹, …, w^{n−1} all have even length.

So Even₀(w) = 1, and Even_n(empty word) = 1.

**The count.** Choose a tile t of height d with probability |t|/(2·3^d). Choose two places i, j in t independently and uniformly. Let w_ij be the stretch from the first of the two places (included) to the second (excluded); it is empty if i = j. Put

F(n,d) = Pr(t_i = t_j, and w_ij stays even in the sense above) = (1/(2·3^d)) Σ_t (1/|t|) Σ_{i,j: t_i = t_j} Even_n(w_ij),

Z(n,d) = (2^{n−1}/3^d) Σ_t (1/|t|) Σ_{i,j: t_i = t_j} (2·Even_n(w_ij) − Even_{n−1}(w_ij)) for n ≥ 1.

By (2.1) below 0 ≤ Z(n,d) ≤ 2ⁿF(n,d).

**Dekking's law** ν [De] is the shift-invariant probability on two-sided sequences for which, for every h, the tile of height h around place 0 and the position of place 0 in it are uniform on all 2·3^h pairs [SR, (1.5)]. Let 𝔟 be the ν-mass of its ergodic components that are invariant under the exchange of 1 and 2. If ν is ergodic, 𝔟 = 1. If it is not, then 𝔟 ≤ 81/202 [FL, Theorem A(b)]. If 𝔟 > 0, there are smooth sequences in which both letters have frequency exactly 1/2 [OD, Theorem 1].

All logarithms have base 2. Let ℓ_h be the mean of log(length of the tile of height h around place 0) under ν. By [DL, Theorem 6.1(a)] ℓ_h/h has a limit g ≥ log(3/2). Put D = g − log(3/2). Then

0 ≤ D < 5.03·10⁻¹⁰ (computer-assisted), and D < 1.76·10⁻⁴ by hand.  (1.1)

The first bound is δ/ln 2 with δ = ln 2 − d₀ < 3.48·10⁻¹⁰ [DZ, Theorem 23, (11.9)]. Here d₀ ≤ ln 2 is the dimension, in natural units, of the orientation law of [DL, Section 6]. It is not Dekking's law, although [DL] calls it ν; the law ν of [DZ] is its image under a reflection and has the same dimension. By [DL, Section 6 and Theorem 6.1(a)], g = (ln 3 − d₀)/ln 2, so D = (ln 2 − d₀)/ln 2.

*Proof of the second bound in (1.1).* Let ξ be the ergodic component of a sequence drawn from ν, e(ξ) its mean letter, and u = (2e(ξ) − 3)/3. By [DL, (7.4)], δ is the mean of φ(|u|) over ξ, where φ(z) = ½[(1+z)·ln(1+z) + (1−z)·ln(1−z)]. By [FL, Lemma 4], which is proved by hand, |2e(ξ) − 3| < 0.0468 for every ergodic law ξ on the smooth sequences. So |u| < 0.0156. The power series φ(z) = Σ_{k≥1} z^{2k}/(2k(2k−1)) gives φ(z) ≤ z²/(2(1−z²)) for 0 ≤ z < 1. So δ < 1.2172·10⁻⁴, and D = δ/ln 2 < 1.76·10⁻⁴. ∎

> **Theorem 1.** F(n,d) ≥ 2^{−(𝔟+D+o(1))n} as n → ∞, uniformly in d ≥ 0. Hence:
> (a) If for infinitely many n there is a d with F(n,d) ≤ 2^{−0.402n}, then ν is ergodic, and in ν-almost every sequence both letters have frequency 1/2.
> (b) If for some c and infinitely many n there is a d with F(n,d) ≤ 2^{−cn}, then 𝔟 ≥ c − D. So any c > 5.03·10⁻¹⁰ gives smooth sequences with frequency exactly 1/2; by hand, any c ≥ 1.76·10⁻⁴.

> **Theorem 2 (signed form).** If 𝔟 < 1, then Z(n,d) ≥ 2^{(1−𝔟−D−o(1))n} uniformly in d ≥ 0. So if for infinitely many n there is a d with Z(n,d) ≤ 2^{0.598n}, then ν is ergodic.

> **Theorem 3 (d free).** If ν is ergodic, then for each fixed n ≥ 1, as d → ∞, 2^{n+1}F(n,d) → 1 and Z(n,d) → 0.

> **Proposition 4.** F(n,d) and Z(n,d) do not increase when d grows.

Always F(n,d) ≥ 2^{−(n+1)}, by (2.1) and the Cauchy–Schwarz inequality. So *with d free the criterion is equivalent to ergodicity*: if ν is ergodic, inf_d F(n,d) = 2^{−(n+1)} and inf_d Z(n,d) = 0 for every n; if not, inf_d F(n,d) > 2^{−0.402n} and inf_d Z(n,d) > 2^{0.598n} for all large n. The content of Theorems 1 and 2 is that a bound at *one* height d(n) for infinitely many n is enough. The natural choice is d = n. By Proposition 4 a larger d is a weaker hypothesis, at the price of longer words.

## 2. Types, and two ways to choose a place

**Types.** Let t be a tile of height d, and expand it n more times, with first letters y = (y₁, …, y_n). Below the place i of t lies a tile of height n, the *cell* of i. Its *type* is u_i = (t_i; x_i), where x_i ∈ {1,2}ⁿ lists its first letters in the n rows. So x_i = y for the first place. Passing over a word w changes the entry number k of the column if and only if w^{k−1} has odd length, where w^{k−1} is computed with the first letters that stand at the start of w [SR, Section 1]. This map of columns is a bijection. So if y is fair, every x_i is fair. For i < j with t_i = t_j the types u_i, u_j are equal exactly if w⁰, …, w^{n−1} are even. They are *twins*, that is, they differ in the last entry only, exactly if w⁰, …, w^{n−2} are even and w^{n−1} is odd. This has probability Even_{n−1} − Even_n.

**Cell law U.** Choose t with probability |t|/(2·3^d), then y fair and a place i of t uniform. For given (t,y) let N_u be the number of places of type u. Write u = (v,1), (v,2) for two twins, where v consists of the letter and the first n − 1 entries. Then

F(n,d) = 𝔼_U Σ_u (N_u/|t|)², Z(n,d) = 2ⁿ·𝔼_U Σ_v ((N_{(v,1)} − N_{(v,2)})/|t|)².  (2.1)

Indeed the two places in the count are independent given (t,y), and Z = 2ⁿ[Pr(equal types) − Pr(twins)]. Equivalently, 2^{n+1}F(n,d) = 2ⁿF(n−1,d) + Z(n,d) for n ≥ 1.

**Site law P.** Draw a sequence from ν, let (t;y) be the tile of height n+d around place 0, and let i be the cell that contains place 0. The triple (t,y,i) has the probability L_n(u_i)/(2·3^{n+d}), where L_n(u) is the length of a cell of type u. Under U it has the probability 1/(2·3^d·2ⁿ). So

**[Change of law]** P/U = L_n(u_i)/(3/2)ⁿ.

Both laws are used below. Results on ν are results under P. L_n(u) does not depend on the last entry of u.

**The growth of tiles.** Let G_h = ℓ_h − ℓ_{h−1}. Then

G_h does not increase in h. So G_h ≥ g, hence ℓ_{n+d} − ℓ_d ≥ ng for all n, d, and ℓ_n − ng = o(n).  (2.2)

*Proof.* A tile of height h consists of one or two tiles of height h−1. Given a tile, the place is uniform in it. So G_h is the conditional entropy of the number k of the smaller tile that contains the place, given the type (r; a₁, …, a_h) of the large one. For r = 1 it is 0. Let r = 2, h ≥ 2, let W be the row number h−1 of the tile, and W′ the part of W that belongs to the first smaller tile. Let χ be the sum of letters and H₂ the binary entropy. The lengths in the row h are χ(W) and χ(W′), so (r; a₁, …, a_{h−1}) has probability χ(W)/3^h and contributes (χ(W)/3^h)·H₂(χ(W′)/χ(W)) to G_h. Changing a_{h−1} replaces W, W′ by their complements, and the letter sums of a word and its complement add up to 3 times its length. The function (x,z) ↦ z·H₂(x/z) is concave and homogeneous. So the two complementary words contribute together at most (|W|/3^{h−1})·H₂(|W′|/|W|). This is exactly what they contribute to G_{h−1}. As ℓ_h/h → g, also G_h → g. ∎ (Another proof is in [DL, proof of Theorem A(i)].)

## 3. Proofs of Theorems 1 and 2

Given (t,y) and i, put u = u_i, q = N_u/|t| and p = N_uL_n(u)/L, where L is the length of the tile (t;y). So q is the share of the type u among the cells of t, and p its share among the places of the long tile. We have

q = p·2^Y, Y = log(L/(|t|·L_n(u))).  (3.1)

**Two means.** Under P the tile t of height d has the probability χ(t)/3^{d+1} (for n ≥ 1; sum L over y). Complementary tiles have equal length, and their letter sums add up to 3|t|. So 𝔼_P log|t| = ℓ_d, and 𝔼_P Y = ℓ_{n+d} − ℓ_d − ℓ_n ≥ −(ℓ_n − ng) = −o(n) by (2.2).

*Proof of Theorem 1.* By (2.1), F(n,d) = 𝔼_U q = 𝔼_P[q·(3/2)ⁿ/L_n(u)] **[change of law]**. By Jensen's inequality

−log F(n,d) ≤ 𝔼_P[−log p] − 𝔼_P Y + ℓ_n − n·log(3/2).

The first term is the conditional entropy of the type of height n around place 0, given the tile of height n+d. By [SR, Theorem 1(a) and (5.5)] it is at most A_n, where A_n/n → 𝔟 and A_n does not depend on d. So −log F(n,d) ≤ A_n + 2(ℓ_n − ng) + nD = (𝔟 + D + o(1))n, uniformly in d.

(a) If ν is not ergodic, then 𝔟 + D ≤ 81/202 + 1.76·10⁻⁴ < 0.4012 by (1.1), which contradicts the hypothesis for large n. The frequency follows from Birkhoff's theorem, since ν is invariant under exchange of the letters. (b) is immediate, with [OD, Theorem 1] and (1.1). ∎

*Proof of Theorem 2.* Let v be u without its last entry, N_v = N_{(v,1)} + N_{(v,2)} and β = (N_{(v,1)} − N_{(v,2)})/N_v. By (2.1), Z(n,d) = 2ⁿ·𝔼_U[(N_v/|t|)·β²]. Since N_v ≥ N_u,

Z(n,d) ≥ 2ⁿ·𝔼_P[((3/2)ⁿ/L_n(u))·q·β²] **[change of law]**.

*The last letter is rarely decided.* We show

𝔼_P β² ≥ 1 − ε_{n−1}, where ε_n is the entropy in [SR, Proposition 6], and ε_n → 𝔟.  (3.2)

Let x be drawn from ν, Ξ its ergodic component, and k the position of the run of place 0 in its cell of height n, that is, the position in the cell of height n−1 of the row above. Given Ξ, v and k, the last entry of u and the letter x₀ determine each other. So ε_{n−1} is the conditional entropy of the last entry of u, given Ξ, v and k. Given the tile (t;y), place 0 is uniform in it, also conditionally on Ξ. Cells of the types (v,1) and (v,2) have the same length and the same run lengths. So given the tile, Ξ, v and k, the last entry is 1 with probability π = N_{(v,1)}/N_v, and more conditions do not raise the entropy: 𝔼_P H₂(π) ≤ ε_{n−1}. Finally β² = (1−2π)² = 1 − 4π(1−π) ≥ 1 − H₂(π).

*Three typical estimates.* Let η > 0. With P-probability tending to 1 as n → ∞, uniformly in d:

- −log p ≤ (𝔟 + 2η)n. Let f(u) be the frequency of the type u among the cells of height n in the component Ξ. Given Ξ and the tile, place 0 is uniform in the tile, so the mean of f(u)/p is the sum of f over the types that occur in it, which is at most 1. By Markov's inequality f(u)/p ≤ 2^{ηn} except with probability 2^{−ηn}. And −(1/n) log f(u) → 𝔟 almost surely [SR, Corollary R(a)].
- Y ≥ −ηn. Given (t,y), the mean of 2^Y is Σ_i (L_n(u_i)/L)·L/(|t|L_n(u_i)) = 1. So the positive part Y⁺ ≤ 2^Y has mean at most 1, and the negative part has mean 𝔼_P Y⁺ − 𝔼_P Y ≤ 1 + o(n) = o(n). Use Markov's inequality. (The bound for 𝔼_P Y alone would not be enough.)
- log L_n(u) ≤ (g + η)n, by [DL, Theorem 6.1(a)].

Let B be the event that all three hold. On B, 2ⁿ·((3/2)ⁿ/L_n(u))·q ≥ 2^{(1−D−𝔟−4η)n} by (3.1). Since β² ≤ 1, 𝔼_P[β²; B] ≥ 1 − ε_{n−1} − P(not B) = 1 − 𝔟 − o(1). So Z(n,d) ≥ 2^{(1−𝔟−D−4η)n}(1 − 𝔟 − o(1)), uniformly in d. Let η → 0. If ν is not ergodic, 1 − 𝔟 − D > 0.5988 by (1.1). ∎

## 4. Proofs of Theorem 3 and Proposition 4

*Proof of Theorem 3.* Fix n. Let x be drawn from ν. For every type u of height n, a cell of type u starts at place 0 with probability 1/(2·3ⁿ). As ν is ergodic, Birkhoff's theorem in both directions gives this frequency for the starts of cells of type u, to the right and to the left. Both ends of the tile of height n+d around place 0 recede as d → ∞, almost surely [SR, Section 1]. So N_u/L → 1/(2·3ⁿ) for all 2^{n+1} types u, hence N_u/|t| → 2^{−(n+1)}, in P-probability. **[Change of law]** Since L_n ≥ 1, U ≤ (3/2)ⁿP. As n is fixed, the convergence holds in U-probability too. All quantities in (2.1) are bounded, so F(n,d) → 2^{n+1}·4^{−(n+1)} and Z(n,d) → 0. ∎

*Proof of Proposition 4.* A tile t′ of height d+1 consists of one or two tiles of height d. Each share N_u(t′)/|t′| is the mean of the shares in these parts, with their lengths as weights. The same holds for the differences of twins in (2.1). A square is convex, so Σ_u (N_u(t′)/|t′|)² is at most the weighted mean of the same sums for the parts. It remains to see that a part chosen in this way, with the column at its start, has the cell law for height d. Its column is fair, because passing over a word is a bijection of columns. For the same reason each tile t of height d occurs exactly once as the part of (1; …), once as the first part of (2; …) and once as the second. So it is chosen with probability 3·|t|/(2·3^{d+1}) = |t|/(2·3^d). ∎

## 5. What the numbers say

**The diagonal.** The pairs with i = j contribute exactly (2/3)^d to F(n,d) and 2ⁿ(2/3)^d to Z(n,d). For d = n this is 2^{−0.585n} and (4/3)ⁿ = 2^{0.415n}. Both are inside the thresholds. The diagonal alone passes 2^{−0.402n} if d ≥ 0.688n. So for d = n the question is only whether pairs of *different* places add too much.

**Different places.** If each stretch had an even length with probability 1/2 at each of the n steps, independently, and half of the pairs had equal letters, they would contribute about 1 to 2^{n+1}F(n,n), against 2(4/3)ⁿ from the diagonal. The table is for d = n. It comes from exact integer counts (`code/count.c`, which divides and adds them in long double precision; for n ≤ 9 also in rational numbers by `code/count.py`), rounded. The entries for n ≥ 10 are numerical in this last step.

| n | Z(n,n) | (4/3)ⁿ | 2^{n+1}F(n,n) | part of i ≠ j in it |
|---:|---:|---:|---:|---:|
| 4 | 3.1605 | 3.1605 | 6.3210 | 0 |
| 5 | 4.0975 | 4.2140 | 8.4656 | 0.038 |
| 6 | 5.6173 | 5.6187 | 11.3600 | 0.123 |
| 7 | 7.4779 | 7.4915 | 15.2016 | 0.218 |
| 8 | 10.0074 | 9.9887 | 20.3696 | 0.392 |
| 9 | 13.3919 | 13.3183 | 27.2690 | 0.632 |
| 10 | 17.7776 | 17.7577 | 36.3048 | 0.789 |
| 11 | 23.6875 | 23.6770 | 48.2459 | 0.892 |
| 12 | 31.5505 | 31.5693 | 64.0635 | 0.925 |

So Z can lie on either side of (4/3)ⁿ. A finite table is no proof of a bound for large n.

**A control: the letters 1 and 3.** With 3 in place of 2 (total length 2·4^d) all letters are odd, so |E_a(w)| and |w| have the same parity. A stretch that is even stays even for ever. Hence Even_n(w) is 1 or 0 for n ≥ 1, and the letter with the parity of the place gives four classes, so F(n,d) ≥ 1/4 for all n and d. The count does not decay. This agrees with the fact that the analogous law is not ergodic: it is invariant under the exchange of letters, since its masses depend only on run lengths [DL, §4], while no ergodic law over {1,3} is invariant under it [FL, §8]. So a proof must use more than the alternation of runs.

**A second control: a model with one permutation.** Change the rule: each letter of w, whatever it is, becomes one run, runs alternate, a run of 1s has length 1 and a run of 2s length 2. The total length of the tiles is again 2·3^d. An even word of length 2m is followed by one of length 3m. So Even_n(w) is 1 if 2ⁿ divides |w| and 0 otherwise. A tile of height d has at most 2(3/2)^d − 1 letters. So for d = n no two different places contribute, and F(n,n) = (2/3)ⁿ exactly. Here all letters act on the columns of height n by one and the same permutation g, since the rule does not look at the letters, and crossing w acts by g^{|w|}. By the formula for Even_n, g^m fixes a column only if 2ⁿ divides m. So g is a cycle of length 2ⁿ. So a small count does not require that the letters act in a complicated way, and the criterion is not of the same kind as the spectral gap criterion in [AG, Theorem 19]. We know no implication between the two.

**Difficulties.** Single words can stay even for long. The word 22 and its next three expansions have the lengths 2, 4, 6, 9 for every choice of first letters. More seriously, if 𝔟 = 0 then for all γ > 0, κ > δ and all large n some smooth word of even length at most e^{γn} has Even_n ≥ e^{−κn} [SR, Theorem 2(a)]. So a good bound for all short words at once would already settle that 𝔟 > 0. The count asks only for a mean over pairs of places in tiles.

## 6. What is not proved

- No upper bound for F(n,n) or Z(n,n) that would suffice is proved, for any sequence of n. We do not know whether ν is ergodic, or whether 𝔟 > 0.
- If ν is ergodic, Theorem 3 gives small counts for d large enough, depending on n. It gives no rate, and it does not say that the hypothesis holds for d = n or for d = Cn with a constant C.
- The theorems speak of Dekking's law and of its almost every sequence. The Kolakoski sequence is one sequence, a null set for ν. Nothing follows for the frequency of its 2s or for the question which words occur in it.

**Laws used.**

| Statement | Law |
|---|---|
| F, Z, (2.1), Proposition 4 | cell law U: tile weighted by its number of letters, uniform places, fair columns |
| ℓ_h, D, (2.2), (3.2), the three estimates | site law P, that is, ν |
| the bound D < 1.76·10⁻⁴ | the law of the ergodic component ξ of a sequence drawn from ν; the bound for e(ξ) holds for every ergodic law on the smooth sequences |
| Theorems 1, 2, 3 | from P to U by the density in Section 2; for Theorem 3 only at fixed n |

## 7. Credits

To test ergodicity by the second moment of averages over long blocks is standard (von Neumann's mean ergodic theorem). So is the step to a count: on the functions of the type, f ↦ 𝔼_U(mean of f(u_i) over i)² is a positive quadratic form. With the inner product given by the uniform probability on the 2^{n+1} types, 2^{n+1}F(n,d) is its trace, and Z(n,d) is the trace of its restriction to the functions that change sign with the last entry. Counts of pairs with equal symbols are likewise a common tool. We claim no novelty for the method. A mean of the same kind is in [SR, Theorem 2(b)]: if 𝔟 = 0, the mean of a sum of the probabilities that a stretch stays even, over pairs of equal letters at distance at most e^{γn} in a tile of height n and under another law, is at least e^{−ηn} for all γ > 0 and η > δ and all large n. [SR, Corollary 9(c)] turns this into a sufficient condition for 𝔟 > 0. So Theorem 1(b) is a relative of these.

That one height for infinitely many n is enough is not new. It holds in [SR, Corollary 7] for the mean entropy of the types in a tile, and in [SR, Remark 4 after Corollary U] for the mean logarithm of the number of copies of a type. Theorem 1 rests on the same entropy bound. Its proof shows that F(n,d) ≤ 2^{−cn} makes the mean entropy at least (c − D − o(1))n. So its hypothesis is a special way to satisfy that of [SR, Corollary 7]; the steps added here are the change of law, (2.2) and Jensen's inequality.

One height also suffices in [EP, Corollary 2 and the text after Corollary 7], for another count over equal pieces. There one takes the piece around a random site and a random copy of it in the tile, and asks for the probability that the number of runs between them is not divisible by 4. If this is bounded below for infinitely many n, then 𝔟 > 0; if it is at least 0.4174 for infinitely many n, then ν is ergodic. That criterion asks for no rate, and with the height free it is also an equivalence. Proposition 4 is the counterpart of [EP, Lemma M(2)].

What we did not find in our earlier notes is the bound with the exponent 𝔟 + D for this count of even stretches over all pairs in a tile (Theorem 1), the signed form (Theorem 2), and the converse with d free for these two counts (Theorem 3). Theorems 1 and 2 come from the entropy results in [SR] and the bound for 𝔟 in [FL].

**Literature.** That a count of equal pairs converges to the mean of the sum of squares over the ergodic components is known in general. It is the ergodic theorem for U-statistics, due to Aaronson, Burton, Dehling, Gilat, Hill and Weiss for ergodic processes [ABDGHW], and to Giraudo for stationary processes that need not be ergodic [Gi, Theorem 1.1]. Theorem 3 is a statement of this kind for the cells of a tile. The step by Jensen's inequality is the familiar fact that entropy of order 2 is at most Shannon entropy (see van Erven and Harremoës [EH, Theorem 3]). We searched for a criterion with an exponent, like Theorems 1 and 2, and did not find one. We did not open [ABDGHW]; we quote it from Dehling, Giraudo and Volný [DGV].

Even_n(w) is the share of the vertices of level n of the binary tree that the automorphism belonging to w fixes. Fixed-point proportions of groups of tree automorphisms are well studied (Jones [Jo], Juul [Ju], Fariña-Asategui and Radi [FR1, FR2]). These theorems concern random elements for Haar measure on a closed group, or uniform elements of the finite group of a level. The stretches of a tile are words in two fixed generators, so the theorems do not apply to them. We found no theorem that gives an upper bound for F(n,n). The search covered arXiv and the web, but not MathSciNet or zbMATH.

The run-length rule for columns goes back to work on the decoding of the Kolakoski sequence; see [OD] and [SR] for the sources.

## References

- [ABDGHW] J. Aaronson, R. Burton, H. Dehling, D. Gilat, T. Hill, B. Weiss, *Strong laws for L- and U-statistics*, Trans. Amer. Math. Soc. 348 (1996), 2845–2866. Not opened; quoted from [DGV].
- [AG] J. Paglino, *Smooth words over {1,2}: a lower bound for an average spectral gap would give the conjectured order of their number*, this repository, [entropy/average-gap](../../entropy/average-gap/NOTE.md), version 3. Theorem 19.
- [De] F. M. Dekking, *What is the long range order in the Kolakoski sequence?*, in: The Mathematics of Long-Range Aperiodic Order, Kluwer, 1997, 115–125.
- [DGV] H. G. Dehling, D. Giraudo, D. Volný, *Some remarks on the ergodic theorem for U-statistics*, C. R. Math. 361 (2023), 1511–1519; arXiv:2302.04539.
- [DL] J. Paglino, *The size of windows under Dekking's law on smooth words*, this repository, [measures/dekking-law](../dekking-law/NOTE.md), version 1.2. §4, Theorem 6.1(a), proof of Theorem A(i), (7.4).
- [DZ] J. Paglino, *A zero-one law for opposite-parity repeats, and Dekking's conjecture*, this repository, [structure/dekking-zero-one](../../structure/dekking-zero-one/NOTE.md), version 6.4. Theorem 23.
- [EH] T. van Erven, P. Harremoës, *Rényi divergence and Kullback–Leibler divergence*, arXiv:1206.2459. Theorem 3.
- [EP] J. Paglino, *When do equal pieces occur at both phases? An exact criterion for balanced components of Dekking's law*, this repository, [structure/equal-types-phases](../../structure/equal-types-phases/NOTE.md), version 1.2. Lemma M, Corollaries 2 and 7 with the text after Corollary 7.
- [FL] J. Paglino, *If Dekking's law is not ergodic, its balanced components have mass at most 27/67*, this repository, [structure/free-levels](../../structure/free-levels/NOTE.md), version 1.2 (the bound is 81/202 since version 1.1). Lemma 4, Theorem A(b), §8.
- [FR1] J. Fariña-Asategui, S. Radi, *On the fixed-point proportion of self-similar groups*, arXiv:2503.00185.
- [FR2] J. Fariña-Asategui, S. Radi, *Fixed-point proportion of geometric iterated Galois groups*, arXiv:2601.16173.
- [Gi] D. Giraudo, *Some notes on ergodic theorem for U-statistics of order m for stationary and not necessarily ergodic sequences*, arXiv:2309.05988. Theorem 1.1.
- [Jo] R. Jones, *Fixed-point-free elements of iterated monodromy groups*, Trans. Amer. Math. Soc. 367 (2015), 2023–2049; arXiv:1204.2843.
- [Ju] J. Juul, *Fixed point proportions for Galois groups of non-geometric iterated extensions*, arXiv:1603.06103.
- [OD] J. Paglino, *Letter frequency exactly 1/2, or a 2-adic odometer under every ergodic law on smooth sequences*, this repository, [structure/odometer-dichotomy](../../structure/odometer-dichotomy/NOTE.md), version 1.1. Theorem 1.
- [SR] J. Paglino, *Without balanced ergodic laws, short words keep returning*, this repository, [structure/short-returns](../../structure/short-returns/NOTE.md), version 1.2. Section 1, Theorems 1(a), 2(a) and 2(b), Proposition 6, (5.5), Corollaries 7, 9(c) and R(a), Remark 4 after Corollary U.
