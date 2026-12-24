# Two copies of one word: a test for the random smooth sequence

**Author:** Johnny Paglino

*Version 1 (24 December 2026).*

**Abstract.** *In plain words.* A sequence of 1s and 2s is smooth if its run lengths form again such a sequence, and so on without end. Dekking found a natural way to draw a smooth sequence at random. Is this one random law, or a mixture of several? This is open. We give a simple test. Stand at a random place, read the next n letters, and go to a random later copy of this word. Is the distance odd? **If there is only one law, the probability is exactly 1/2, for every n. If it is a mixture, it tends to a number below 0.2006 as n grows.** So a bound above 0.2006 for infinitely many n would settle the question, and any fixed positive bound would give smooth sequences in which both letters have frequency exactly 1/2, which is open too.

**Without any hypothesis we prove a bound that falls with n: the probability is at least n^(−1.046) for all large n, and at least n^(−0.493) for infinitely many n.** So it cannot tend to 0 fast; whether it tends to 0 stays open. With two later copies and two parities the test becomes sharper: the values are 3/8 for every n, or 0 in the limit. For the Kolakoski sequence the tests give conditions only, and we do not know whether they hold. Samples show 1/2 and 3/8 for words of several hundred letters; they say nothing about long words.

**Status.** All statements are proved by hand, from results of our earlier notes that are named where they are used. Two things are computer-assisted: the remark with the exponents 1.0002 and 0.461 in Section 4, and the decimal value 4.11… in A5. *Reading.* An independent blind AI referee read version 1 in full, rebuilt the proofs, compared the statements cited from our earlier notes with their public versions and tested Lemma D, the masses for n ≤ 3 and the exponents with a separate program; no gap was found. Before that, Theorem 2 had been found by one AI tool and checked step by step by another AI reader, and Theorems 4 and 6 and most of A3 to A5 and A7 had been read in the same way; those readers were not blind. The referee corrected some wording (among it the sentence on the letters 1 and 3 at the end of A6); these corrections have had no second reader. The referee read the version before two later insertions: the remark with the exponents 1.023 and 0.482 in Section 4, and the paragraph on eigenvalues and windows in the credits. The proof behind that remark is not in this note; it was read by one AI reader, who was not blind. The numbers in Section 6 are samples; no proof depends on them. `check.sh` tests Lemma D exactly on all smooth words of length at most 12 whose letter sum is not divisible by 16.

**Disclosure.** This result was discovered with AI research tools, directed by the author.

---

## 1. The test in plain words

**A random smooth sequence.** The sequence …1 2 2 1 1 2 1 2 2 1… has runs of the lengths …, 2, 2, 1, 1, 2, …, again a sequence of 1s and 2s. If this never stops, the sequence is *smooth*. The Kolakoski sequence 1221121221… is the best known example. Dekking [De] found a natural probability law ν on all two-sided smooth sequences. He conjectured that it is the only law on them that does not change under a shift.

**One law or a mixture?** A shift-invariant law is *ergodic* if it is not a mixture of two different shift-invariant laws. For ν this is open. Dekking's conjecture would imply it. If ν is ergodic, then in almost every sequence drawn from ν both letters have frequency 1/2.

**The test.** Draw a sequence from ν and stand at a random site.

1. Read the next n letters. They form a word w.
2. The word w comes back infinitely often to the right. Choose one of these later copies at random.
3. Is the distance to it odd?

If ν is ergodic, the answer is yes with probability 1/2, for every n. If ν is a mixture, then by our earlier work at least 59 percent of it consists of parts with a hidden clock: from the sequence near a site one can compute whether the site is "even" or "odd". There two copies of a long word almost always have an even distance. In the other parts, of total weight 𝔟, the answer is yes with probability 1/2. Together this gives 𝔟/2 < 0.2006.

| probability of an odd distance, n → ∞ | meaning |
|---|---|
| 1/2 | ν is ergodic |
| more than 0, less than 0.2006 | ν is a mixture, and 𝔟 > 0 |
| 0 | ν is a mixture, and 𝔟 = 0 |

**What is proved.** In the last case the hidden clock is there almost everywhere, but a word of n letters cannot show it too well: for long words the probability of an odd distance is at least n^(−1.046), a little less than 1/n, and for infinitely many n it is more than 1/√n (Theorem 2). This limits the speed. It does not exclude the last case.

**A sharper test with two later copies.** Label each place where w begins by two parities: of the distance from the start, and of the sum of the letters in between. With two random later copies there are three labels. If ν is ergodic, they are pairwise different with probability 3/8, as for three fair choices among four values. If not, this probability tends to 0. So here *any* fixed positive bound for infinitely many n would prove that ν is ergodic.

## 2. Statements

X is the set of two-sided smooth sequences over {1, 2}, S the shift, C the exchange of 1 and 2, and Δx the sequence of run lengths of x, where the run that contains site 0 gets the index 0. Dekking's law ν on X is invariant under S and C. If x is drawn from ν conditioned on a run start at site 0, then Δx has the law ν again; we write D_*ν = ν [IG, Theorem 2.5(a)]. Let 𝔟 be the ν-mass of the ergodic components of ν that are invariant under C. If ν is ergodic, 𝔟 = 1. If not, 𝔟 ≤ 81/202 [FL, Theorem A(b)]. If 𝔟 > 0, there are smooth sequences in which both letters have frequency exactly 1/2 [OD, Theorem 1].

For n ≥ 1 let 0 = t₀ < t₁ < t₂ < … be the places j ≥ 0 at which the word x₀…x_{n−1} begins. Copies may overlap. By recurrence there are almost surely infinitely many. We call t_k the *k-th later copy*. The *label* of the place j is

z(j) = (j mod 2, x₀ + … + x_{j−1} mod 2) ∈ (ℤ/2)².

> **Theorem 1 (two copies).** For every n the mean of ν(t_k is odd) over 1 ≤ k ≤ K has a limit o(n) as K → ∞.
> (a) If ν is ergodic, then o(n) = 1/2 for every n.
> (b) If ν is not ergodic, then o(n) → 𝔟/2 ≤ 81/404 < 0.2006 as n → ∞.
> (c) If ν is not ergodic, then limsup_n sup_k ν(t_k is odd) ≤ 𝔟 ≤ 81/202 < 0.401.
>
> So ν is ergodic if and only if o(n) ≥ 0.2006 for infinitely many n; it is also enough that for infinitely many n there is a k with ν(t_k is odd) ≥ 0.401. And 𝔟 > 0 if one of these numbers is at least some fixed c > 0 for infinitely many n; conversely o(n) ≥ 𝔟/2 for every n.

> **Theorem 2 (a lower bound without hypothesis).** The numbers o(n) do not increase, and
> (a) o(n) ≥ n^(−1.046) for all sufficiently large n;
> (b) o(n) ≥ n^(−0.493) for infinitely many n. More exactly, for every large n there is an m with n/2 ≤ m ≤ n^2.13 and o(m) ≥ m^(−0.493).

> **Corollary 3.** Let V be the word from the start up to, but not including, the next copy of x₀…x_{n−1}. Suppose that there are a number k and c > 0 such that, for infinitely many n, with probability at least c the letter sum of V is not divisible by 2^{k+1}. Then 𝔟 > 0. We do not know whether the converse holds.

Let B(n; k, l) = ν(z(t₀), z(t_k), z(t_l) are pairwise different), 1 ≤ k < l.

> **Theorem 4 (three copies).** For every n the mean of B(n; k, l) over all pairs 1 ≤ k < l ≤ K has a limit β(n) as K → ∞.
> (a) If ν is ergodic, then β(n) = 3/8 for every n.
> (b) If ν is not ergodic, then sup_{k<l} B(n; k, l) → 0 as n → ∞, and so β(n) → 0.
>
> So ν is ergodic if and only if there are c > 0 and pairs k_n < l_n with B(n; k_n, l_n) ≥ c for infinitely many n.

In all statements first K → ∞ for a fixed word length, and then n → ∞. The appendix has the proof of Theorem 5 (A1) and further forms of the tests: fixed copy numbers (A2), stopping where the next letter is not forced (A3), the row above (A4, A5), what a proof must use (A6), copies with equal labels (A7), and a bound for another quantity (A8).

## 3. Proof of the tests

**Going to a later copy.** Let R x be the shift of x to the next copy of its word x₀…x_{n−1}. On each cylinder [w] R is the first return map of S. So R is invertible almost everywhere, and it preserves ν and every ergodic component of ν. The same holds for x ↦ R^k x if k depends only on the word of x.

**Hidden rules.** Let l be one of the three nonzero linear forms (i, s) ↦ i, s, i + s on (ℤ/2)². For an ergodic law ξ on X, a *rule for l* is a measurable f = ±1 with

f(S^j x) = (−1)^{l(z(j))} f(x) for all j ≥ 0 and ξ-almost all x.

It is enough to ask this for j = 1. The law ξ is *free* if it has no rule for the index i. The three forms belong to the functions −1, χ₁, χ₂ of [FL], where χ₁(x) = −1 exactly if x₀ = 1, and χ₂ = −χ₁.

- **(F1)** *If ν is not ergodic, then almost every ergodic component of ν has a rule for at least one nonzero form* [FL, Lemma 3 with k = 0]; see also [SH, Theorem 3.4].
- **(F2)** *If ν is ergodic, it has no rule at all.* An ergodic law μ is invariant under C if and only if D_*μ is free [IG, Lemma 2.2]. As Cν = ν = D_*ν, ν is free. If f were a rule for s, that is f∘S = χ₁f, then g = f∘C would satisfy g∘S = χ₂g. So (fg)∘S = −fg, a rule for i, which is impossible. The form i + s is excluded in the same way.
- **(F3)** *If ν is not ergodic, its free components have the mass 𝔟* [FL, Section 4, proof of (b)].

**Lemma A (prediction).** *Let ξ be an ergodic law on X with a rule f for the form l. Then there is α_n(ξ), tending to 0 as n → ∞, such that for all copy numbers k₁, …, k_r, which may depend on the word, l(z) takes the same value at 0 and at the r places t_{k₁}, …, t_{k_r} except on a set of ξ-probability at most (r + 1)·α_n(ξ).*

*Proof.* Put h = ⌊n/2⌋ and move the r + 1 places h sites forward. The first h letters after each of them are the same, so all labels change by the same amount, and equality of l(z) is not affected. Seen from the moved places the sequence shows the same letters at the sites −h, …, n − h − 1. Let α_n(ξ) be the smallest ξ-probability of error if f is predicted from these letters. The windows grow to ℤ, so α_n(ξ) → 0 by martingale convergence. Since R^k and S preserve ξ, each moved place has the law ξ. So with probability at least 1 − (r + 1)α_n(ξ) the prediction is right at all of them. It is the same prediction. So f, and hence l(z), has the same value at all of them. ∎

**Lemma B (averages).** *Let G = (ℤ/2)² or G = ℤ/2, and let z be the label or its first bit. Let ξ be ergodic without a rule for any nonzero form on G. For every word w with ξ[w] > 0 and U(x, u) = (R x, u + z(t₁)) on [w] × G, the map U is ergodic for the product of ξ given [w] and the uniform law.*

*Proof.* U is the first return map to [w] × G of T(x, u) = (Sx, u + z(1)), since the return time depends on x only. So it is enough that T is ergodic. Write a bounded T-invariant function as Σ_χ F_χ(x)χ(u) over the characters of G. Then F_χ(Sx) = χ(z(1))F_χ(x). For χ ≠ 1 the real and the imaginary part have constant absolute value, and a nonzero one, divided by it, would be a rule. So F_χ = 0. For χ = 1, F_χ is constant. ∎

**Proof of Theorem 1.** The limit exists by the mean ergodic theorem for U on [w] × ℤ/2, for each of the finitely many words, whether ν is ergodic or not. The same holds for each component ξ; let o_ξ(n) be the limit, so o(n) = ∫ o_ξ(n) dπ, with π the law of the component. If ξ is free, Lemma B gives o_ξ(n) = 1/2 for every n. An ergodic ν is free by (F2). This is (a). If ξ is not free, ξ(t_k is odd) ≤ 2α_n(ξ) for every k by Lemma A. So sup_k ξ(t_k is odd) → 0 and o_ξ(n) → 0. Integrate over the components, with dominated convergence, and use (F3): o(n) = 𝔟/2 + (a term ≥ 0 that tends to 0), and ν(t_k is odd) ≤ 𝔟 + (a term that tends to 0, uniformly in k). This gives (b), (c) and the last sentences. ∎

**Proof of Theorem 4(b).** Let ν be not ergodic and let ξ have a rule for l. By Lemma A l(z) has the same value at the three places except with probability 3α_n(ξ). For each value of l there are only two labels. So three different labels have ξ-probability at most 3α_n(ξ), for all k < l at once. By (F1) the supremum over the countably many pairs of this ξ-probability tends to 0 for almost every component. It is measurable in ξ and at most 1. Integrate. ∎

**Proof of Theorem 4(a).** Write 1_a for the indicator of {u = a} and A_K g = K^{−1}Σ_{k≤K} g∘U^k. The event is symmetric in k and l and empty for k = l. So the mean over k < l ≤ K is K/(K−1) times the mean over [1, K]². Given w, the latter is Σ ∫ 1_a · A_K 1_b · A_K 1_c over the 24 ordered triples of different a, b, c ∈ (ℤ/2)². It converges by the mean ergodic theorem, whether ν is ergodic or not. If ν is ergodic, so is U by (F2) and Lemma B, each A_K 1_b tends to 1/4 in L², and the sum tends to 24/64 = 3/8, for every w. ∎

## 4. Proof of the lower bound

**The idea.** Take the word V between two neighbouring copies. Expand the whole sequence: each letter becomes a run of that length, and the first letter is free. The two copies stay copies and become longer. The new gap has as its length the letter sum of V. If the free letter is chosen well, two expansions lower the exponent of 2 in this length by at least 1. So after about 2 log₂ n expansions the gap is odd. A good choice costs only a factor 2 for every two steps. Therefore odd gaps cannot be rarer than a power of n.

Put q = 3/2, ϑ = 1.4766 and log₂ for the logarithm to the base 2. Let v₂(m) be the exponent of 2 in m, and σ(V) the letter sum of a word V. All probabilities refer to ν and, where free letters occur, to ν and independent fair letters.

**Step 1: pairs at an odd distance.** Let T(x, u) = (Sx, u + 1) on X × ℤ/2 with the law ν × (fair bit). Let ρ(x, u) be the conditional probability of {u = 1}, given the T-invariant sets and the word x₀…x_{n−1}. Then

o(n) = E[2ρ(1 − ρ)].  (1)

Indeed, the map U of Lemma B, with G = ℤ/2, is the first return map of T to [w] × ℤ/2, so its invariant sets are the traces of the T-invariant sets. The bit of U^k(x, u) is u + t_k mod 2. By the ergodic theorem for U, the share of the k ≤ K with t_k odd tends to ρ if u = 0 and to 1 − ρ if u = 1. The mean of this is E[(1 − ρ)ρ + ρ(1 − ρ)]. Moreover E ρ = 1/2, so o(n) = 1 − 2E[ρ²]. A longer word makes ρ a conditional expectation for a finer σ-field, so E[ρ²] does not decrease, and o(n) does not increase.

**Lemma C.** *Let η be a finite measure on pairs (x, S^d x), where d > 0 is odd and may depend on the pair, and both points begin with the same word of length n. If both marginals of η are at most b·ν, then the mass of η is at most 2b·o(n).*

*Proof.* Give x a fair bit u and S^d x the bit u + 1. Then (S^d x, u + 1) = T^d(x, u). So the two points lie in the same T-invariant sets and have the same word, hence the same value of ρ, but different bits. Call the bit 1 *rare* at a point if ρ ≤ 1/2, and otherwise the bit 0. Exactly one of the two points carries its rare bit. The points of ν × (fair bit) that carry the rare bit have the mass E min(ρ, 1 − ρ) ≤ E[2ρ(1 − ρ)] = o(n). Each of the two marginals contributes at most b times this. ∎

**Step 2: a good choice of the free letters.** Let V be a word and c₁, c₂, … letters. Put V⁽⁰⁾ = V, and let V⁽ʲ⁾ be the word with the run lengths V⁽ʲ⁻¹⁾ whose first letter is c_j. Let ℓ_j be the length of V⁽ʲ⁾. So ℓ₀ = |V|, ℓ₁ = σ(V), and ℓ_j depends on c₁, …, c_{j−1} only. Let J be the first j ≥ 0 for which ℓ_j is odd, and J = ∞ if there is none.

**Lemma D.** *If v₂(σ(V)) ≤ k and the letters c_j are independent and fair, then Σ_{j=0}^{2k+1} 2^{⌊j/2⌋} Pr(J = j) ≥ 1.*

*Proof.* If ℓ₀ is odd, then J = 0. Let ℓ₀ be even.

*Halving* [FC, (4)]. Let i ≥ 1, let ℓ_i be even, and fix all letters except c_i. The two words V⁽ⁱ⁾ for c_i = 1, 2 differ at every place. So in the two words V⁽ⁱ⁺¹⁾, which begin with the same letter, the runs with equal number have equal letters, and their lengths add up to 3. The letters alternate, and there are ℓ_i runs. So the two values of ℓ_{i+2} have the sum 3·(1 + 2)·ℓ_i/2 = 9ℓ_i/2. This sum has the exponent v₂(ℓ_i) − 1. So for at least one choice of c_i we have v₂(ℓ_{i+2}) ≤ v₂(ℓ_i) − 1. Which choice is good may depend on c_{i+1}.

*A second law for the letters.* Draw the pairs (c₁, c₂), (c₃, c₄), … one after the other. In the pair (c_i, c_{i+1}) let c_{i+1} be fair, and let c_i be the good letter for this c_{i+1} and the past. If one of the lengths up to ℓ_i was odd, let the pair be fair. Under this law J ≤ 2k + 1, since v₂(ℓ₁) ≤ k and with each pair that gives no odd length the exponent of 2 in ℓ_i, i odd, falls by at least 1.

*The cost.* A pair has under the second law at most twice its fair probability 1/4. The event J = j is decided by c₁, …, c_{j−1}, and so by the first ⌊j/2⌋ pairs. So its probability under the second law is at most 2^{⌊j/2⌋} Pr(J = j). The sum over j ≤ 2k + 1 of the probabilities under the second law is 1. ∎

**Step 3: the way back to ν.** By [FL, Lemma 4], which is proved by hand, the mean letter of every invariant law on X is greater than ϑ. So there is m₀ such that every smooth word of length at least m₀ has a mean letter at least ϑ. Otherwise the empirical laws of longer and longer exceptions would have an invariant limit with mean at most ϑ. A smooth word of length m ≥ m₀ therefore has expansions of length at least ϑm, and these are smooth words again.

Draw x from ν and independent fair letters c₁, c₂, …. Let x⁽⁰⁾ = x, and let x⁽ʲ⁾ be the sequence with the run lengths x⁽ʲ⁻¹⁾ in which a run with the letter c_j begins at site 0 and belongs to the site 0 of x⁽ʲ⁻¹⁾. The sites of x⁽ʲ⁾ that come from one site of x form its *image*. We need two facts.

- **(I1)** *For a site of x⁽ʲ⁾ in the image of site 0, shift x⁽ʲ⁾ to this site, and give it the weight q^{−j}. The sum over all these sites has the law ν:* E q^{−j} Σ_i F(S^i x⁽ʲ⁾) = ∫F dν. For j = 1 this is [DL, Lemma 2.1(d)], summed over the first letter and the place in the run. Then use induction.
- **(I2)** *Let r ≥ 0 depend on x only, such that x ↦ S^r x preserves ν. Then S^r x, with the first letters c′₁, c′₂, … of the images of its site 0 in the rows below, has again the law ν × (fair letters).* For c′_i is c_i or the other letter, and which of the two is decided by x and c₁, …, c_{i−1}. So for each fixed x the map from (c_i) to (c′_i) is a bijection on the first j letters, for each j, and the c′_i are fair and independent of x.

**Lemma E.** *Let V be the word from site 0 up to the next copy of x₀…x_{n−1}, and P_j(n) the probability that J = j for this V. If n ≥ 2m₀ and N_j = ⌊(n − m₀)ϑ^j⌋, then P_j(n) ≤ 2(q/ϑ)^j · o(N_j).*

*Proof.* Let J = j. The length ℓ_i is the distance in x⁽ⁱ⁾ between the images of the two copies. For i < j it is even. So the images of the two copies begin with the same letter in each of the rows 1, …, j, and in x⁽ʲ⁾ they are equal words at the odd distance ℓ_j. Pair each site in the image of the first m₀ letters of the first copy with the corresponding site of the second one. To the right of it there is at least the image of the last n − m₀ ≥ m₀ letters of the copy, and this has at least (n − m₀)ϑ^j letters. So both sites of a pair begin the same word of length N_j. There are at least m₀ϑ^j pairs. Give each the weight q^{−j}. This defines a measure of mass at least m₀(ϑ/q)^j P_j(n).

Its marginals are at most m₀ν. For the first sites use (I2) with r = 0, 1, …, m₀ − 1 and then (I1); the restriction to J = j only makes the measure smaller. For the second sites go first to the next copy, x ↦ R x, which preserves ν, and then do the same. So Lemma C gives m₀(ϑ/q)^j P_j(n) ≤ 2m₀·o(N_j). ∎

Put δ = 1/2 + log₂(q/ϑ) = 0.52268…. Lemma D holds for each single word V. Take the mean and use Lemma E: for every n ≥ 2m₀ and every k ≥ 0

**2 Σ_{j=0}^{2k+1} 2^{δj} o(N_j) ≥ ν(v₂(σ(V)) ≤ k).**  (2)

**Proof of Corollary 3.** For this k the right side is at least c for infinitely many n. All N_j are at least n − m₀, and o does not increase. So o(n − m₀) ≥ c/C_k for infinitely many n, with a number C_k that depends on k only. As o does not increase, o(n) ≥ c/C_k for all n, and 𝔟 > 0 by Theorem 1(a), (b). ∎

**Proof of Theorem 2.** If 𝔟 > 0, then o(n) ≥ 𝔟/2 for all n, and there is nothing to prove. Let 𝔟 = 0 and ε > 0. Then the length |V| = t₁ is at most n^{1+ε} with a probability that tends to 1, by [DL, Theorem 8.1(b)]. (There the first return of the longer word x_{−n}…x_n is considered; it is not before t₁.) So σ(V) ≤ 2n^{1+ε}, and for k = ⌈1 + (1 + ε)log₂ n⌉ the right side of (2) tends to 1.

(a) As o(N_j) ≤ o(n − m₀), the left side is at most a constant times 2^{2δk}·o(n − m₀), hence at most a constant times n^{2δ(1+ε)}·o(n − m₀). Here 2δ < 1.0454. Choose ε small, and replace n by n + m₀.

(b) Put α = 0.493 and τ = log₂ ϑ = 0.56228…. Suppose that o(m) < m^{−α} for all m from n/2 to n^{2.13}. All N_j with j ≤ 2k + 1 lie in this range if ε is small and n is large, since 1 + 2τ < 2.125. So the left side of (2) is at most a constant times n^{−α} Σ_{j≤2k+1} 2^{(δ−ατ)j}. As δ > ατ, this is at most a constant times n^{−α+2(1+ε)(δ−ατ)}. For ε = 0 the exponent is 2δ − α(1 + 2τ) < 0, because 2δ/(1 + 2τ) = 0.49204… < α. So for small ε the left side tends to 0, which is impossible for large n. ∎

No constant in (2) depends on n. The threshold in "sufficiently large" is not explicit, because of m₀ and of the speed in [DL, Theorem 8.1].

*Remark (better exponents, computer-assisted).* Every smooth word w has a mean letter at least 1.49995 − 1385/|w|, by [DB, Theorem C], which rests on a long computer search. With ϑ just below 1.49995 the same proof gives the exponents **1.0002** in (a) and **0.461** in (b). For ϑ → 3/2 they would tend to 1 and 0.46084….

*Remark (better exponents by hand; the proof is not in this note).* A refined choice of the free letters gives, without computer-assisted input, the exponents **1.023** in (a) and **0.482** in (b). The idea: draw the free letters from a biased law whose density against fair letters is the growth of the first m₀ letters of the word divided by q^j. Then each letter keeps a conditional probability at least ϑ/3, and the transport of Lemma E loses no factor (q/ϑ)^j. In each pair only one letter is forced (one that is good for both values of the other, or else a good second letter after a drawn first one), and a pair is completed after an exit; so a pair costs at most 3/ϑ in place of 2(q/ϑ)². With the computer-assisted band of the previous remark, the proof given here already yields the better exponents 1.0002 and 0.461.

**What the bound excludes.** If 𝔟 = 0, almost every component of ν has a rule f for the index, a hidden clock (F3). Suppose that one guesses f(x) from x₀…x_{n−1}, even with the component known. Two copies of the word get the same guess, and f differs at copies at an odd distance. As R^k preserves ν, o(n) is at most twice the probability of error. Hence every such guess is wrong with probability at least ½·n^(−1.046) for large n, and at least ½·n^(−0.493) for infinitely many n. An error below n^(−1/2) for all large n is impossible. This is an average over ν, not a statement about each component or each word.

**What it does not give.** (1) It does not exclude 𝔟 = 0, and it gives no fixed c > 0. For that one would need the hypothesis of Corollary 3; in the proof of Theorem 2 we only know that v₂(σ(V)) is at most about log₂ n. (2) If 𝔟 > 0, Theorem 2 is trivial, and for 0 < 𝔟 < 1 it does not bound o(n) − 𝔟/2 from below. (3) It says nothing about the Kolakoski sequence, which has no fair letters. (4) It uses that one letter is even. For the letters 1 and 3, o(n) = 0 for n ≥ 4 (A6), and the proof fails in Lemma D: the sum 9ℓ_i/2 becomes 8ℓ_i, and no power of 2 is lost.

## 5. Along the Kolakoski sequence

Let K = 1221121221… be the Kolakoski sequence. For a site i of K, a length n and κ ≥ 2 take the word of length n at i, and this copy together with the next κ − 1 copies to the right. Draw two of these κ copies at random, with replacement. Let S_N(n, κ) be the probability that their distance is odd, for a uniform site i < N. Draw three, and let T_N(n, κ) be the probability that their labels are pairwise different. A site with fewer copies counts as a failure. A sequence is *morphic* if it is a letter-to-letter image of a fixed point of a substitution [PL].

> **Theorem 5.** (a) Suppose that there are c > 0, infinitely many n, numbers κ_n, and one sequence N_i → ∞ with liminf_i T_{N_i}(n, κ_n) ≥ c for all these n. Then K contains every smooth word.
> (b) Suppose the same with S in place of T. Then K is not morphic, and there is an ergodic law, invariant under C, on the sequences all of whose words occur in K.
> (c) If liminf_N S_N(n, κ_n) ≥ 0.254 for infinitely many n, with some κ_n, then K contains every smooth word.
> (d) These are equivalent: (i) ν is ergodic, and each word has in K the frequency that ν gives it; (ii) for every ε > 0 there are arbitrarily large n with liminf_N S_N(n, κ) ≥ 1/2 − ε for some κ; (iii) the same with T and 3/8. They imply that the letter 2 has the frequency 1/2 in K.

The proof is in A1. **We do not know whether any of these hypotheses holds.** That K contains every smooth word would follow from Dekking's conjecture in Section 1 and is open too, and so is the question whether K is morphic. The copies must be near: N → ∞ first, for a fixed number κ of copies (A1, Remark 1).

## 6. Numbers

**These are samples from a few finite rows. They say nothing about n → ∞, and so nothing about ergodicity.** If ν is not ergodic, each row belongs to one component, so the rows are the independent units, and they are few. Starts with too few later copies in the row are left out; this favours words that come back early.

*Dekking's law,* 4 rows with 10⁷ letters together. In the first two columns the copies are drawn at random in the same row; the last two are for the next copy, and for the next two copies. In brackets is the share of sites that could be used, if it is below 0.95.

| n | odd distance, random copy | three labels different, two random copies | odd distance, next copy | B(n; 1, 2) |
|---|---|---|---|---|
| ergodic ν | 1/2 | 3/8 | – | – |
| 1 | 0.500 | 0.375 | 0.668 | 0.664 |
| 2 | 0.500 | 0.375 | 0.667 | 0.543 |
| 4 | 0.500 | 0.375 | 0.653 | 0.577 |
| 8 | 0.500 | 0.375 | 0.576 | 0.523 |
| 16 | 0.500 | 0.375 | 0.539 | 0.399 |
| 32 | 0.500 | 0.375 | 0.499 | 0.367 |
| 64 | 0.500 | 0.375 | 0.498 | 0.366 |
| 128 | 0.500 | 0.375 | 0.502 | 0.378 |
| 256 | 0.499 | 0.374 | 0.501 (0.82) | 0.379 (0.82) |
| 512 | 0.504 (0.90) | 0.375 (0.74) | 0.504 (0.33) | 0.368 (0.33) |

For n = 1, 2, 3 the next copy is at an odd distance with probability exactly 2/3. The exact values of B(n; 1, 2) are 2/3 for n = 1 and 44/81 = 0.543… for n = 2.

*The Kolakoski sequence,* S_N(n, κ) and T_N(n, κ) of Section 5 for κ = 64 and N = 2·10⁶, with copies in the first 2·10⁷ letters, and the share of sites i < N whose next two copies have three different labels. For 64 independent fair labels S would be 0.492 and T 0.358. One prefix decides nothing about the hypotheses of Theorem 5.

| n | S_N(n, 64) | T_N(n, 64) | next two copies |
|---|---|---|---|
| 1 | 0.499 | 0.372 | 0.667 |
| 2 | 0.499 | 0.371 | 0.543 |
| 4 | 0.498 | 0.368 | 0.575 |
| 8 | 0.495 | 0.362 | 0.525 |
| 16 | 0.493 | 0.358 | 0.400 |
| 32 | 0.492 | 0.357 | 0.368 |
| 64 | 0.492 | 0.358 | 0.370 |
| 128 | 0.493 | 0.359 | 0.383 |
| 256 | 0.415 | 0.302 | 0.386 |

For n = 256 about 16 percent of the sites have fewer than 64 copies in the part used; they count as failures. Samples for longer words, for the controls and for A3 and A7 are in the appendix.

## 7. What is not claimed

- We do not prove that ν is ergodic, nor that it is not, nor that 𝔟 > 0. The tests restate these questions.
- The bound in Theorem 2 tends to 0. For none of these probabilities do we have a constant c > 0 that is a lower bound for infinitely many n.
- For the Kolakoski sequence the tests give conditions only (Section 5), and Theorem 2 says nothing. Nothing is claimed about any other single sequence.
- The samples are no evidence about the limits.

---

# Appendix

## A1. Proof of Theorem 5

A *prefix limit* is a weak limit of the laws of K seen from a uniform site i < N, along some sequence N → ∞.

*A finite count.* Let p(n) be the number of smooth words of length n. For every invariant law on X, the κ-th copy after a site begins within M sites except with probability at most κp(n)/M. For by Kac's lemma [Kac] ∫_{[w]} t₁ ≤ 1, so ∫_{[w]} t_κ ≤ κ; sum over w and use Markov's inequality.

*Step 1 (from K to laws).* For an invariant law μ on X define S_μ(n, κ) and T_μ(n, κ) in the same way, for a site drawn from μ. If N_i leads to the prefix limit μ, then S_{N_i}(n, κ) → S_μ(n, κ), and the same for T. For by the finite count the κ copies end within M + n letters except with μ-probability at most κp(n)/M. This event is decided by M + n letters. So along N_i its frequency in K has the same bound in the limit, and outside it the two quantities depend on M + n letters only. Let M → ∞.

*Step 2 (bounds uniform in κ).* Let F(μ) be the mass of the free components of μ, and Z(μ) the mass of the components without any rule. Then

S_μ(n, κ) ≤ F(μ)/2 + ε_μ(n), T_μ(n, κ) ≤ 3Z(μ)/8 + ε_μ(n),

where ε_μ(n) → 0 as n → ∞ and does not depend on κ. For if a share y of the κ copies is at an odd distance from the site, two copies drawn at random have an odd distance with probability 2y(1 − y) ≤ 1/2. If p₁, …, p₄ are the shares of the four labels, three have different labels with probability 6(p₁p₂p₃ + p₁p₂p₄ + p₁p₃p₄ + p₂p₃p₄) ≤ 3/8. On the other components Lemma A bounds the two probabilities by 4α_n(ξ), for all copy numbers. Integrate over the components, as in Section 3. Moreover, if ν is ergodic, S_ν(n, κ) → 1/2 and T_ν(n, κ) → 3/8 as κ → ∞ for each n, by Lemma B.

*Step 3 (facts on prefix limits).* For an invariant law μ on X let D_*μ be the law of the run lengths seen from a run start.
- (V1) If μ is a prefix limit, so is D_*μ, and μ = D_*λ for some prefix limit λ [BT, Lemma 1]. All components of μ are laws on X_K, the set of two-sided sequences all of whose words occur in K.
- (V2) The components of D_*μ are the laws D_*ξ, where ξ is a component of μ, with the weight changed by the factor e(D_*μ)/e(D_*ξ). Here e is the mean letter. By [FL, Lemma 4] 1.4766 < e < 1.5234 for all laws on X. So the factor is less than 1.032.
- (V3) If K omits a smooth word, then for every ergodic ξ on X_K at least one of ξ and D_*ξ is not free [OM, Theorem C(b) with Corollary 0.3].

*Proof of (a).* Pass to a subsequence of N_i with a prefix limit μ. By Steps 1 and 2 c ≤ 3Z(μ)/8 + ε_μ(n) for infinitely many n, so Z(μ) > 0. Let μ = D_*λ. By (V2) λ gives positive mass to the ξ for which D_*ξ has no rule. Then ξ has no rule either [SH, Proposition 0.1], so ξ and D_*ξ are both free. By (V3) K omits no smooth word.

*Proof of (b).* As before F(μ) > 0 and μ = D_*λ. So λ has a component ξ on X_K for which D_*ξ is free, and Cξ = ξ [IG, Lemma 2.2]. If K were morphic, then for some h each word of length h would occur in K at places of one parity only [PL, Theorem A]. For x in X_K take this parity for the word x₀…x_{h−1}. It changes from x to Sx. So it would give a rule for the index on every ergodic law on X_K, and F(μ) = 0.

*Proof of (c).* By Steps 1 and 2 F(μ) ≥ 0.508 for every prefix limit μ, hence also for D_*μ. By (V2) the components ξ of μ for which D_*ξ is free have mass at least 0.508/1.032 > 0.4922. The two masses add up to more than 1. So for some component ξ on X_K both ξ and D_*ξ are free. Use (V3).

*Proof of (d).* From (i) follow (ii) and (iii) by Steps 1 and 2, since ν is then the only prefix limit. Conversely, in Step 2 let first n → ∞ and then ε → 0. So F(μ) = 1 for every prefix limit μ. By (V1) and (V2), for almost every component ξ of μ all of ξ, D_*ξ, D_*²ξ, … are free. Then ξ = ν [IG, Theorem 2.5(b)]. So ν is the only prefix limit, and it is ergodic. The last sentence holds since Cν = ν. ∎

*Remarks.* (1) **The copies must be near.** N goes to infinity first, for a fixed number κ of copies. If two copies are drawn from the whole prefix, parts of K with different labels are mixed. Take 0101… with rare and rarer changes of phase: almost all near copies have an even distance, but half of all pairs in a prefix can have an odd one. (2) A free component may have a rule for the letter sum. Then its lift, one row below, is not free, and the proof of (a) stops. So for odd distances we need a number above 1/4 in (c), and for three labels we need none.

## A2. Fixed copy numbers, and words of variable length

> **Theorem 6 (fixed copy numbers).** If ν is ergodic, then for every n the lower limit, as K → ∞, of the mean of B(n; k, 2k) over the first K odd numbers k is at least 1/4.

So for ergodic ν, every n and ε > 0 there is an odd k with B(n; k, 2k) > 1/4 − ε. For *three consecutive copies*, k = 1, we know one direction only: if B(n; 1, 2) ≥ c > 0 for infinitely many n, then ν is ergodic. Whether an ergodic ν has B(n; 1, 2) bounded below is open.

**Proof of Theorem 6.** Let P_j be the orthogonal projection onto the U^j-invariant functions and a_j = Σ_a ‖P_j 1_a‖². This is the limit of the mean over r of the probability that the labels at t₀ and t_{jr} agree. As the map U of Lemma B is ergodic, a₁ = 4/16 = 1/4, and a₄ ≥ a₁. The mean over all r is half the mean over odd r plus half the mean over even r. So over odd k the labels at t₀ and t_k agree with mean probability 2a₁ − a₂, those at t_k and t_{2k} as well, and those at t₀ and t_{2k} with mean probability 2a₂ − a₄. Hence the lower limit is at least 1 − 2(2a₁ − a₂) − (2a₂ − a₄) = 1 − 4a₁ + a₄ ≥ 1/4. ∎

*Words of variable length.* Let 𝒫 be a set of words of which none is a beginning of another. If x₀x₁… begins with a word of 𝒫, this is the *word of x*, and its later copies are defined as before. The words of length n are one example. Put R x = x if x has no word in 𝒫. Then R preserves ν and its components as before, and Lemmas A and B hold with the same proofs; in Lemma A n is now the shortest length of a word in 𝒫, and α_n(ξ) does not depend on 𝒫 otherwise. So the proofs of Theorems 1 and 4 give more:

> **Proposition 7.** Let 𝒫₁, 𝒫₂, … be sets of words as above whose shortest words have lengths tending to infinity. If ν is not ergodic, the probability that x has a word in 𝒫_j and that the labels at t₀, t_k, t_l are pairwise different tends to 0 as j → ∞, uniformly over all k < l, also if k and l are functions of the word. If ν is ergodic, then for each single word w the mean over k < l ≤ K of the probability of three different labels, given that x begins with w, tends to 3/8.

*Remark.* One may also compare two random later copies with each other: t_l − t_k has the same law as t_{l−k}, and the limit is again o(n).

## A3. Stopping where the sequence has a choice

A smooth word v is a *fork* if v1 and v2 are both smooth. At other places the next letter is forced. After a fork the next letter has odds 1/2, 1/2 (*fair*) or 1/3, 2/3 (*unfair*) [DL, Theorem 3.2]. Let 𝒫_j be the set of beginnings that end at the j-th nonempty fork. It is finite, almost every x has a word in it, and its words have length at least j. We ask for *strong success*: the labels at t₀, t_r, t_{r+s} are pairwise different, **and** the letters after the copies at t₀ and t_r differ. So the sequences seen from these two places part exactly at the fork.

> **Theorem 8.** If ν is not ergodic, the probability of strong success at the j-th fork tends to 0 as j → ∞, uniformly in r, s ≥ 1. If ν is ergodic, then for each j its mean over r, s ≤ K tends, as K → ∞, to
>
> (3/8)·(1/2 − u_j/18), u_j = 3/5 + (2/5)(−2/3)^{j−1}.
>
> This is 1/6 for j = 1, it is never smaller, and it tends to 7/40 as j → ∞.

*Proof.* The first part is contained in Proposition 7. Let ν be ergodic and w ∈ 𝒫_j. On [w] × (ℤ/2)² the label and the next letter are independent, the label uniform and the letter with some law (p, 1 − p). Since U preserves the measure, ∫ f · g∘U^r · h∘U^{r+s} = ∫ f∘U^{−r} · g · h∘U^s. Its mean over r, s ≤ K tends to ∫f ∫g ∫h. So in the mean the pairs (label, next letter) at the three places become independent, and strong success has probability (24/64)·2p(1 − p). Here 2p(1 − p) is 1/2 for a fair fork and 1/2 − 1/18 for an unfair one. Let u_j be the probability that the j-th fork is unfair. By the proof of [DL, Theorem 4.1(a)] the first nonempty fork is unfair. After an unfair fork the next one is fair with probability 2/3, and after a fair fork it is unfair. So u₁ = 1 and u_{j+1} = 1 − (2/3)u_j. ∎

*Samples,* for the next two copies, r = s = 1, in 4 rows with 5,000 starts each:

| j | 1 | 2 | 4 | 8 | 12 | 16 |
|---|---|---|---|---|---|---|
| mean length of the word | 1.0 | 2.3 | 6.1 | 22.3 | 65.5 | 182.4 |
| strong success, sampled | 0.440 | 0.405 | 0.366 | 0.213 | 0.178 | 0.175 |
| limit in Theorem 8 | 0.167 | 0.181 | 0.177 | 0.175 | 0.175 | 0.175 |

The limit in the last line is for random copy numbers and an ergodic ν. For consecutive copies we have no theorem of this kind.

## A4. The row above

For a smooth word w of length at least 3 let v be the word of its run lengths, without the first and the last one if they are 1. Then v is not empty. The words w that belong to v are these: expand v into alternating runs, the first with the letter c ∈ {1, 2}, and put α ∈ {0, 1} letters before and β ∈ {0, 1} letters after it, each different from its neighbour. Here α = 0 is allowed only if v begins with 2, and β = 0 only if v ends with 2.

For a word V let A(V) and B(V) be the numbers modulo 2 of the 1s in V at the places 0, 2, 4, … and 1, 3, 5, ….

> **Proposition 9.** Let x begin with w, and let y be the sequence of run lengths read from the site α on. So y begins with v.
> (a) The later copies of w in x correspond, in order, to the later copies of v in y at **even** places.
> (b) Let V be the part of y between two such copies, the first included and the second not. The labels of the two copies of w differ by (A(V) + B(V), A(V)) if c = 1 and by (A(V) + B(V), B(V)) if c = 2.
> (c) Let V and W be the parts for t₀, t_k and for t_k, t_l. The three labels are pairwise different if and only if A(V)B(W) + A(W)B(V) = 1 mod 2.
> (d) Given that x begins with w, y has the law ν given that it begins with v, and ν[w] = ν[v]/3.

*Proof.* (a) At the site α a run with the letter c begins, also for α = 0, since a run 11 or 22 cannot be longer. The same holds at every copy of w. The letters of the runs alternate, so there is an even number of runs between two copies. Conversely, where v begins at an even place of y, the run has the letter c, and the added single letters are automatically right. (b) The number of sites is the sum of the letters of V, which is ≡ A(V) + B(V). The letter sum is ≡ the number of sites with the letter 1. They are covered by the runs at even places if c = 1 and at odd places if c = 2, and modulo 2 only runs of length 1 count. Moving both ends by α sites changes nothing. (c) Three labels are pairwise different if and only if the two differences are linearly independent over the field with two elements. V has even length, so c is the same for V and W, and the maps in (b) are invertible. (d) By [DL, Lemma 2.1(d)] the event that a run with letter c starts at site 0, with run lengths from there on in a set E, has probability ν(E)/3. Take E ⊆ [v]. ∎

So for n ≥ 3 B(n; k, l) = (2/3)Σ_v ν[v]·d_n(v)·D(v; k, l), where D(v; k, l) is the probability of (c) given v, and d_n(v) is the number of pairs (α, β) that lead to length n. One may also take all words v of one length r. The words w with α = β = 1 and |v| = r form a set as in Proposition 7. So Σ_{|v|=r} ν[v]·D(v; k, l) tends to 0 uniformly in k < l if ν is not ergodic, and otherwise its mean over k < l ≤ K tends to 3/8 for every r.

## A5. Only the choices count

*One length is a finite count.* If a success for (n; k, l) is counted only when t_l ≤ M, the probability changes by at most l·p(n)/M, by the finite count in A1.

*The weight of the choices.* The list of copies changes from n to n + 1 only if the next letter is not forced. Let F_n be the event that x₀…x_{n−1} is a fork, and G(n; k, l) the event of three different labels. Let γ be the growth rate of the pieces of x around a typical site [DL, Theorem 6.1(a)]; by [DL, Theorem A(i)] 5/(3γ) = 4.11… (the upper bound for γ used here is computer-assisted).

> **Proposition 10.** (a) Σ_{n≤N} ν(F_n) = (5/(3γ) + o(1)) ln N.
> (b) If ν is not ergodic, Σ_{n≤N} sup_{k<l} ν(F_n and G(n; k, l)) = o(ln N). If ν is ergodic, this sum is at least 3/8 of the sum in (a), for every N.

*Proof.* (a) Let j(N) be the number of nonempty forks among the beginnings of x of length at most N, and D(w) the number of times w can be differentiated, as in [DL]. The word w = x₀…x_{N−1} lies between two consecutive words of the codes 𝒮_h of [DL, Theorem 4.1], h = D(w) and D(w) + 1. The step from 𝒮_h to 𝒮_{h+1} has three equally likely outcomes, independent of the past, with 1, 2 and 2 forks, on average 5/3. So j(N)/D(w) → 5/3 almost surely. By [DL, Theorem 6.1(c)] D(w)/ln N → 1/γ almost surely. By [DL, (4.2)] D(w), and so j(N), is at most C ln(N + 2) with a constant C. So the convergence holds in the mean. (b) Choose k_n < l_n such that the n-th term is within 2^{−n} of its supremum. Sorting by the number j of the fork, the sum is at most 1 + Σ_{j ≤ C ln(N+2)} S_j, where S_j is the probability of three different labels for the word in 𝒫_j, with copy numbers that depend on the word. By Proposition 7 S_j → 0 if ν is not ergodic. If ν is ergodic, the mean of ν(F_n and G(n; k, l)) over k < l ≤ K tends to (3/8)ν(F_n). ∎

So it would be enough to find a positive share of successes among the places with a choice, averaged over all lengths up to N. **This is not an easier task:** by (b) such an average forces S_j ≥ c > 0 for infinitely many j, and with free copy numbers both are equivalent to ergodicity.

## A6. What a proof must use

*The exchange of letters.* C preserves ν and the list of copies, and it turns a stretch of i letters with sum s into one with sum 3i − s ≡ i + s. So for all n and k **the differences z(t_k) − z(t₀) = (1,0) and (1,1) have the same probability.** But a bound for them does not satisfy the test of Theorem 4, because they can occur in different components: if the only rule of a component is one for s, then for long words only (0,0) and (1,0) keep a positive share, and in its mirror image only (0,0) and (1,1).

*Letters 1 and 3.* Dekking's law has an analogue for the letters 1 and 3 [S]. For n ≥ 4 a word contains a run start, between two copies there is an even number of runs, and each has odd length. So all distances are even, o(n) = 0, and only one label occurs. The proof of Theorem 1(a) works for these letters too. So this law is **not** ergodic. (This is known: every ergodic law on these sequences has a rule for the index [OD, Proposition 8].)

*A periodic model.* Let the length of a run be its own letter: 1 and 22 alternate. This is the sequence (122) repeated, with one ergodic law. For n ≥ 2 the k-th later copy is 3k places away, with letter sum 5k. So distances are odd half of the time, but the label is k·(1,1), only two labels occur, and B(n; k, l) = 0. This does not contradict Theorem 4, since neither D_*ν = ν nor Cν = ν holds here.

Proposition 9(a) to (c) is also true in the periodic model. For the letters 1 and 3 it is true with the obvious changes at the ends of w, if A and B count the odd letters and the second parity in the label counts the sites with the letter 1 (the letter sum gives only the first parity again). So these rules alone cannot give a lower bound in Theorem 4. A proof must use that one letter is even, and something that fails in the periodic model, such as the fact that the letter of a run is independent of the row above.

*Samples: longer words.* For longer words we used one row with 2·10⁸ letters and 1,000 starts. The next two copies gave three different labels in a share 0.386, 0.385, 0.401 of the usable starts, for n = 512, 1024, 2048. Usable were 988, 934 and 574 starts, so the statistical error is about 0.02. A second row of this size, drawn with another program that is not part of `check.sh`, gave 0.372, 0.382, 0.354.

*Samples: controls.* For the letters 1 and 3 the samples give 0 for odd distances from n = 4 on, and 0 for three different labels at every n. In the periodic model they give 1/2 for odd distances and, from n = 2 on, 0 for three different labels. All this is as it must be. *An observation:* for the letters 1 and 8 (8 rows with 5·10⁷ letters together) none of about 79,000 usable starts had three different labels at the start and the next two copies, for n = 1024 and again for n = 2048. The same happened in a second set of 8 rows, which `check.sh` does not rerun. Our theorems are not proved for these letters, and we draw no conclusion about their law.

## A7. Two copies with equal labels

If two copies have equal labels, one can look at finer data. Consider now only the later copies of the word that have the *same label* as the start. Let U be the word between two of them, the first included. Its length and its letter sum are even, and so is its alternating sum alt(U) = U₀ − U₁ + U₂ − …. Put, modulo 2,

L = |U|/2, Q = (letter sum of U)/2, E = alt(U)/2.

> **Theorem 11.** Let U and U′ be the words between the start and the k-th, and between the k-th and the l-th, later copy with the label of the start. Let F be L or Q. If ν is not ergodic, the probability of E(U)F(U′) + E(U′)F(U) = 1 mod 2 tends to 0 as n → ∞, uniformly in k < l. If ν is ergodic, its mean over k < l ≤ K tends to 3/8 for every n.

*Proof.* Let v be the word of length n of x and A as in A4. Twice the letter sum of U at even places is the letter sum plus alt(U), so E = Q + A. Let I₁ and I₂ be the expansions of U into runs, beginning with 1 and with 2, and C_c the number modulo 2 of the 1s in I_c at even places. I₁ and I₂ differ at every place, so C₁ + C₂ is half their length, C₁ + C₂ = Q.

*Not ergodic.* For fixed c and d put one letter on each side of the expansion of v that begins with c, different from its neighbours, and do the same again with d. This gives a word v″ two rows down, with ν[v″] = ν[v]/9, and for fixed c, d these words form a set as in Proposition 7. By Proposition 9, used twice, the later copies of v″ correspond to the later copies of v with the label of the start, and the condition for three different labels two rows down becomes A(U)C_c(U′) + A(U′)C_c(U) = 1. (The word between two copies in the middle row is I_c(U) moved by one place, and its total number of 1s is ≡ A(U). This changes the pair (A, B) of A4 to (A + C_c, C_c).) So for c = 1 and c = 2 this event has a probability that tends to 0. Add the two conditions: the same holds for A, Q in place of A, C_c, and so for E, Q. Now exchange 1 and 2: L and E do not change modulo 2, and Q becomes Q + L. So it holds for E, Q + L, and by adding again for E, L.

*Ergodic.* The triples (length, letter sum, alternating sum) modulo 4 form a group of order 32 with the product (l, q, a)(l′, q′, a′) = (l + l′, q + q′, a + (−1)^l a′). The triples with three even entries form a central subgroup N of order 8. It is generated by the values of 11 and 22, which are squares, and by the quotient of the values of 12 and 21, which is a commutator. So every character of the group with values ±1 is trivial on N, and depends on the label only. If the extension of (ν, S) by this group were not ergodic, one of these characters ≠ 1 would give a rule, since a proper subgroup of a finite 2-group lies in a subgroup of index 2. By (F2) there is none. So (L, Q, E) is uniform on N in the mean, (E, F) is uniform on four values, and the count is as in Theorem 4(a). ∎

> **Theorem 12.** For a random later copy with the label of the start, let H(n) be the limiting probability that alt(U) ≡ 2 mod 4. If ν is ergodic, H(n) = 1/2 for every n. If not, H(n) → (𝔟 + s + g)/2 < 0.359. Here, in the notation of [EP, Theorem 10 and its proof], s is the mass of the laws of type T without the eigenvalue i, and g the mass defined there.

*Proof.* The ergodic case is contained in the last proof. Let ν be not ergodic. On a free component there is G with |G| = 1 and G(S²y) = ζ^{y₀−y₁}G(y), where ζ = e^{2πi/8} [R8, Theorem 1(b)]. So G is the same at two places at an even distance if and only if alt(U) ≡ 0 mod 8. As in Lemma A the word predicts G, and H → 0 there. Each other component has an alternating sign p₀, and p₀(y)y₀ has a class d modulo 4 as in [EP]. If d = 0, then H → 0 for the same reason. If d ≠ 0, extend the shift by adding p₀(y)y₀ in ℤ/4. An invariant function has no odd Fourier part in the new coordinate, since that would give d = 0. So the values 0 and 2 occur equally often among the copies in question, and H(n) = 1/2 there for every n. The laws with d ≠ 0 are those of type P, of mass 𝔟, and those of type T with d ≠ 0. By (i), (ii), (iii) in [EP] the latter have the mass s + g. (The masses in [EP] belong to another law of the component. The set is invariant under C, so both laws give it the same mass.)

*The bound.* Let a, h, z be as in [EP]. There s + h = 1 − 2𝔟, h ≥ s − z, z ≤ 1.032g, g ≤ a ≤ 0.508𝔟, and h ≥ a by [EP, Lemma 8]. So g ≤ h and 𝔟 + s + g ≤ 1 − 𝔟. Also 2s ≤ 1 − 2𝔟 + z, so 𝔟 + s + g ≤ 1/2 + 1.516g ≤ 1/2 + 0.771𝔟. The smaller of the two bounds is at most 0.718. ∎

So a bound above 0.359 for infinitely many n would again prove that ν is ergodic. The test of Theorem 1 is simpler and asks for less. **Theorems 11 and 12 hold for the letters 1 and 2 only.** For the letters 1 and 3, where the law is not ergodic, samples give H close to 1/2.

*Samples* for H(n), from the same 4 rows as in Section 6:

| n | 1 | 2 | 4 | 8 | 16 | 32 | 64 | 128 | 256 | 512 |
|---|---|---|---|---|---|---|---|---|---|---|
| H(n) | 0.500 | 0.500 | 0.500 | 0.500 | 0.500 | 0.500 | 0.500 | 0.499 | 0.501 | 0.503 (0.52) |

## A8. How often must a bit of n letters repeat?

Let a(n) be the smallest value of ν{f(Sx) = f(x)} over all functions f of the word x₀…x_{n−1} with two values. If a component has a hidden clock, such an f can alternate almost always.

> **Proposition 13.** If 𝔟 = 0, then a(n) ≥ n^(−3.261) for all large n, and a(n) ≥ n^(−1.535) for infinitely many n.

*Proof.* If two sites at an odd distance d begin with the same n-word, then f has the same value at both. So f(S^{i+1}x) = f(S^i x) for some i < d. Let ε > 0. In Lemma E keep only the pairs with |V| ≤ n^{1+ε}. The mean letter of long smooth words is at most ϑ′ = 1.5234, by [FL, Lemma 4] as in Step 3. So for these pairs ℓ_j ≤ Λ_j = C·n^{1+ε}ϑ′^j. The first marginal is at most m₀ν, and ν is invariant. So the mass of these pairs is at most m₀Λ_j·a(N_j). Hence the probability of J = j and |V| ≤ n^{1+ε} is at most (q/ϑ)^jΛ_j·a(N_j). Insert this in Lemma D, applied to the words V with |V| ≤ n^{1+ε}, whose probability tends to 1. With δ′ = δ + log₂ ϑ′ the sum of C·n^{1+ε}2^{δ′j}a(N_j) over j ≤ 2k + 1 is at least 1 − o(1), for the same k as in the proof of Theorem 2. The numbers a(n) do not increase. As there, one obtains the exponents 1 + 2δ′ = 3.2599… and (1 + 2δ′)/(1 + 2τ) = 1.5344…. ∎

**Laws used.** Everything is stated under ν, for a random site; in Section 4 there are also fair letters, independent of the sequence. A place reached by going to a later copy has the law ν again, because R preserves ν. Given x₀…x_{n−1} = w, the row above has the law ν given [v] exactly (Proposition 9(d)). In Theorem 12 the masses are taken from [EP], where the component has another law; the change is exact for sets invariant under C. In Section 6 the sites are uniform in finite rows, and each row is the last row of a tile of fixed height, drawn with probability proportional to its letter sum.

## Credits

The law ν is Dekking's [De]. The facts (F1) to (F3) are from our notes [FL], [SH] and [IG], the facts on the Kolakoski sequence in Section 5 from [BT], [OM] and [PL]. In the lower bound the halving step is [FC, (4)], after our note on short returns cited there; the return times are from [DL, Section 8]. If 𝔟 = 0, the odd share o(n) is half the squared L²-distance between the rule for the index (an eigenfunction for the eigenvalue −1) and the functions of n letters. For linearly recurrent systems, Cortez, Durand, Host and Maass [CDHM, Propositions 7 and 8] and Bressaud, Durand and Maass [BDM, Theorem 1] characterise eigenvalues by sums over the scales, with the same conditional expectations; it follows that there o(n) is 1/2 for all n, or 0 for all large n. Eigenvalues that are measurable but not continuous, so that no finite window shows the phase with certainty, occur for Toeplitz systems of finite rank (Durand, Frank and Maass [DFM, Theorem 3]). These papers give criteria and no rates, and they do not cover the law ν. Unconditional lower bounds for the window that is needed are known for a different question, the coding radius of finitary factors of independent variables (Holroyd, Schramm and Wilson [HSW, Theorems 1–3]). We did not find a lower bound of the present kind in the literature; we searched arXiv and the web, not MathSciNet or zbMATH. For equal pieces in place of words, that 𝔟 = 0 forces the phases modulo each power of 2 to agree in the limit is in [EP, Corollary 2], without a rate.

The method is that of essential values of cocycles, due to K. Schmidt [Sch]: one returns to a small set and looks at the value of the cocycle. Aaronson, Lemańczyk and Volný [ALV, Corollary 3.2 and Proposition 3.3] give a necessary and sufficient condition for the ergodicity of a skew product along a generating sequence of partitions. That a value which occurs with a probability bounded below at infinitely many times is an essential value is known for rigidity times (Lemańczyk, Parreau and Volný [LPV]; see Conze and Piękniewska [CP, Proposition 2.8 and Lemma 2.9]). For minimal shifts and finite groups, Berthé, Goulet-Ouellet, Nyberg-Brodda, Perrin and Petersen [BGNPP, Theorem 6.1] show that the skew product is minimal if and only if the return words of every word generate the group. For substitutions, the link between return words and eigenvalues goes back to Host [Ho].

What we did not find in the literature is the form used here: the law is not assumed to be ergodic, the test looks at copies of one random word, and it decides whether the law itself is ergodic. **We claim no novelty for the method.** The search was made for the test with three copies; it covered arXiv and the web, but not MathSciNet or zbMATH. We did not open [Sch], [LPV] and [Ho]; we quote them from later papers.

*Our earlier notes.* An exact criterion for the ergodicity of ν with equal pieces in place of words is in [EP, Corollary 7]. There one counts the runs between the pieces modulo 4, and a share of at least 0.4174 at infinitely many heights is enough. The criterion of [ES] asks for a rate. That three consecutive returns of a piece with three different labels, with a positive share at every scale, imply ergodicity was noted in earlier unpublished notes of this project, and so was the limit 𝔟/2 for odd distances between equal pieces.
## References

- [ALV] J. Aaronson, M. Lemańczyk, D. Volný, *A salad of cocycles*, arXiv:math/0408166. Corollary 3.2, Proposition 3.3.
- [BDM] X. Bressaud, F. Durand, A. Maass, *Necessary and sufficient conditions to be an eigenvalue for linearly recurrent dynamical Cantor systems*, J. London Math. Soc. (2) 72 (2005), 799–816; arXiv:0801.4619. Theorem 1.
- [BGNPP] V. Berthé, H. Goulet-Ouellet, C.-F. Nyberg-Brodda, D. Perrin, K. Petersen, *Density of group languages in shift spaces*, arXiv:2403.17892. Theorem 6.1.
- [BT] J. Paglino, *A barrier for the Kolakoski balance problem: uniform balance of smooth words is equivalent to balance of approximate self-readers*, this repository, [structure/barrier-theorem](../../structure/barrier-theorem/NOTE.md), version 2.2. Lemma 1.
- [CDHM] M. I. Cortez, F. Durand, B. Host, A. Maass, *Continuous and measurable eigenfunctions of linearly recurrent dynamical Cantor systems*, J. London Math. Soc. (2) 67 (2003), 790–804; arXiv:0801.4616. Propositions 7 and 8.
- [CP] J.-P. Conze, A. Piękniewska, arXiv:1209.3798. Proposition 2.8, Lemma 2.9.
- [DB] J. Paglino, *The frequency of 2s in the Kolakoski sequence lies in [0.499975, 0.500025]*, this repository, [density/density-bound](../../density/density-bound/NOTE.md), version 2. Theorem C (computer-assisted; used only in the remark in Section 4).
- [De] F. M. Dekking, *What is the long range order in the Kolakoski sequence?*, in: The Mathematics of Long-Range Aperiodic Order, Kluwer, 1997, 115–125.
- [DFM] F. Durand, A. Frank, A. Maass, *Eigenvalues of Toeplitz minimal systems of finite topological rank*, arXiv:1507.06879. Theorem 3.
- [DL] J. Paglino, *The size of windows under Dekking's law on smooth words*, this repository, [measures/dekking-law](../dekking-law/NOTE.md), version 1.2. Lemma 2.1(d), Theorems A(i), 3.2, 4.1 with its proof, 6.1, (4.2), 8.1(b).
- [EP] J. Paglino, *When do equal pieces occur at both phases? An exact criterion for balanced components of Dekking's law*, this repository, [structure/equal-types-phases](../../structure/equal-types-phases/NOTE.md), version 1.2. Corollaries 2 and 7, Lemma 8, Theorem 10 with its proof.
- [ES] J. Paglino, *How often does the stretch between two letters stay even? One count that would prove Dekking's law ergodic*, this repository, [measures/even-stretches](../even-stretches/NOTE.md), version 1.1.
- [FC] J. Paglino, *Which columns does a word fix? Almost every word fixes none, and what one word with a positive share would imply*, this repository, [structure/fixed-columns](../../structure/fixed-columns/NOTE.md), version 1. Lemma 3, (4).
- [FL] J. Paglino, *If Dekking's law is not ergodic, its balanced components have mass at most 27/67*, this repository, [structure/free-levels](../../structure/free-levels/NOTE.md), version 1.2 (the bound is 81/202 since version 1.1). Theorem A(b), Lemmas 3 and 4, Section 4.
- [HSW] A. E. Holroyd, O. Schramm, D. B. Wilson, *Finitary coloring*, arXiv:1412.2725. Theorems 1–3.
- [Ho] B. Host, *Valeurs propres des systèmes dynamiques définis par des substitutions de longueur variable*, Ergodic Theory Dynam. Systems 6 (1986). Not opened.
- [IG] J. Paglino, *An information gap for the symmetric Kolakoski-type measure, and the exact rate of reverse branch entropy*, this repository, [entropy/information-gap](../../entropy/information-gap/NOTE.md), version 1.4. Lemma 2.2, Theorem 2.5(a), (b).
- [Kac] M. Kac, *On the notion of recurrence in discrete stochastic processes*, Bull. Amer. Math. Soc. 53 (1947), 1002–1010.
- [LPV] M. Lemańczyk, F. Parreau, D. Volný, Trans. Amer. Math. Soc. 348 (1996), 4919–4938. Not opened; quoted from [CP].
- [OD] J. Paglino, *Letter frequency exactly 1/2, or a 2-adic odometer under every ergodic law on smooth sequences*, this repository, [structure/odometer-dichotomy](../../structure/odometer-dichotomy/NOTE.md), version 1.1. Theorem 1, Proposition 8.
- [OM] J. Paglino, *If the Kolakoski sequence misses a phase type, every ergodic law or its derivative has a parity marker*, this repository, [structure/omission-markers](../../structure/omission-markers/NOTE.md), version 6. Corollary 0.3, Theorem C(b).
- [PL] J. Paglino, *Parity lock is equivalent to morphicity for the Kolakoski word*, this repository, [structure/parity-lock-morphicity](../../structure/parity-lock-morphicity/NOTE.md), version 8. Theorem A.
- [R8] J. Paglino, *If Dekking's law is not ergodic, its alternating letter sums obey a rule modulo 8*, this repository, [structure/rule-modulo-eight](../../structure/rule-modulo-eight/NOTE.md), version 1. Theorem 1(b).
- [S] B. Sing, *More Kolakoski sequences*, Integers 11B (2011), A14; arXiv:1009.4061. Theorem 3.1.
- [Sch] K. Schmidt, *Cocycles on ergodic transformation groups*, 1977. Not opened; quoted from [CP].
- [SH] J. Paglino, *The smooth Kolakoski hull: a discrepancy–irreversibility involution, an exact discrepancy transfer, and the invariant measures*, this repository, [structure/smooth-hull](../../structure/smooth-hull/NOTE.md), version 1.4. Proposition 0.1, Theorem 3.4.
