# Two copies of one word: a test for the random smooth sequence

**Author:** Johnny Paglino

*Version 1.1 (24 December 2026).*

**Abstract.** *In plain words.* A sequence of 1s and 2s is smooth if its run lengths form again such a sequence, and so on without end. Dekking found a natural way to draw a smooth sequence at random. Is this one random law, or a mixture of several? This is open. We give a simple test. Stand at a random place, read the next n letters, and go to a random later copy of this word. Is the distance odd? **If there is only one law, the probability is exactly 1/2, for every n. If it is a mixture, it tends to a number below 0.2006 as n grows.** So a bound above 0.2006 for infinitely many n would settle the question, and any fixed positive bound would give smooth sequences in which both letters have frequency exactly 1/2, which is open too.

**Without any hypothesis we prove a bound that falls with n: the probability is at least n^(−1.021) for all large n, and at least n^(−0.475) for infinitely many n.** So it cannot tend to 0 fast; whether it tends to 0 stays open. For the next copy alone, in place of a random one, the probability of an odd distance is not O(n^(−0.493)). With two later copies and two parities the test becomes sharper: the values are 3/8 for every n, or 0 in the limit. For the Kolakoski sequence the tests give conditions only, and we do not know whether they hold. Samples show 1/2 and 3/8 for words of several hundred letters; they say nothing about long words.

**Status.** All statements are proved by hand, from results of our earlier notes that are named where they are used. Two things are computer-assisted: the remarks with the exponents 1.0001, 0.4609 and 0.4610 in Section 4, A9 and A10, and the decimal value 4.11… in A5. *Reading.* An independent blind AI referee read version 1 in full, rebuilt the proofs, compared the statements cited from our earlier notes with their public versions and tested Lemma D, the masses for n ≤ 3 and the exponents with a separate program; no gap was found. Before that, the first proof of Theorem 2 had been found by one AI tool and checked step by step by another AI reader, and Theorems 4 and 6 and most of A3 to A5 and A7 had been read in the same way; those readers were not blind. The referee corrected some wording (among it the sentence on the letters 1 and 3 at the end of A6); these corrections have had no second reader. The referee read version 1 before two later insertions: a remark with the exponents 1.023 and 0.482, now replaced by A9, and the paragraph on eigenvalues and windows in the credits. **New in version 1.1:** the proof of Theorem 2 with the exponents 1.021 and 0.475 (A9; version 1 had 1.046 and 0.493), the second half of Corollary 3, Theorem 14 on the next copy with its proof (A10), the limit of the method in Section 4, and the test of the count of A10. The argument of A9 was supplied in an outside exchange, and Theorem 14 was found with AI tools. One independent blind AI referee read these new parts, rebuilt every new proof, compared the statements cited in them with their public versions, and checked the constants and the inequality (A9.2) with a separate program. All new proofs stand. The referee found small errors in the text of Lemma K and A10.4, which do not affect the claims, and a missing calculation at the end of the proof of Proposition 13. The same referee then read the repairs of these places, the changes of wording and notation, the move of Lemma E from Section 4 to A9 and the sentence on [HD] in Section 4, checked [HD, Theorem 5] in its public version, and made two small corrections of wording; these last corrections have had no second reader. The numbers in Section 6 are samples; no proof depends on them. `check.sh` tests Lemma D exactly on all smooth words of length at most 12 whose letter sum is not divisible by 16, and the count of A10 on finite rows.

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

**What is proved.** In the last case the hidden clock is there almost everywhere, but a word of n letters cannot show it too well: for long words the probability of an odd distance is at least n^(−1.021), a little less than 1/n, and for infinitely many n it is more than 1/√n (Theorem 2). This limits the speed. It does not exclude the last case. For the next copy alone we prove less: on some long blocks of lengths n its distance is odd with a probability of about n^(−0.493) or more for many n (Theorem 14).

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
> (a) o(n) ≥ n^(−1.021) for all sufficiently large n;
> (b) o(n) ≥ n^(−0.475) for infinitely many n. More exactly, for every large n there is an m with n/1024 ≤ m ≤ n^2.2 and o(m) ≥ m^(−0.475).

> **Corollary 3.** Let V be the word from the start up to, but not including, the next copy of x₀…x_{n−1}. Suppose that there are a number k and c > 0 such that, for infinitely many n, with probability at least c the letter sum of V is not divisible by 2^{k+1}. Then 𝔟 > 0. The same holds with the length |V| in place of the letter sum (new in version 1.1). We do not know whether the converse holds.

For the *next* copy alone let p(n) = ν(t₁ is odd) = ν(|V| odd) and s(n) = ν(σ(V) odd), where σ(V) is the letter sum of V. No mean over copies is taken, and we do not know whether p or s is monotone.

> **Theorem 14 (the next copy; new in version 1.1).** There is a number D (D = 10⁵ suffices) such that for every K₀ > 0 and every sufficiently large N there is an M with N ≤ M ≤ N^D and
>
> Σ_{M≤n≤2M} p(n) > K₀·M^{0.507}.
>
> The same holds for s. Hence neither p(n) nor s(n) is O(n^(−0.493)), each is greater than n^(−0.493) for infinitely many n, and in a block with K₀ = 1 more than M^{0.507}/2 lengths n have p(n) ≥ M^(−0.493)/4; the same for s.

It is numbered 14 so that the numbers of version 1 stay valid. The proof is in A10. It steers the free letters with a bias (Lemma F; any other steering with the same output can replace it), charges each odd distance to a *next* copy, and uses the column below a site from [UR]. It holds whether 𝔟 is 0 or not, and says nothing about 𝔟: the bound tends to 0. It is not a statement for all large n, and it says nothing about the lengths between the blocks.

Let B(n; k, l) = ν(z(t₀), z(t_k), z(t_l) are pairwise different), 1 ≤ k < l.

> **Theorem 4 (three copies).** For every n the mean of B(n; k, l) over all pairs 1 ≤ k < l ≤ K has a limit β(n) as K → ∞.
> (a) If ν is ergodic, then β(n) = 3/8 for every n.
> (b) If ν is not ergodic, then sup_{k<l} B(n; k, l) → 0 as n → ∞, and so β(n) → 0.
>
> So ν is ergodic if and only if there are c > 0 and pairs k_n < l_n with B(n; k_n, l_n) ≥ c for infinitely many n.

In all statements first K → ∞ for a fixed word length, and then n → ∞. The appendix has the proof of Theorem 5 (A1) and further forms of the tests: fixed copy numbers (A2), stopping where the next letter is not forced (A3), the row above (A4, A5), what a proof must use (A6), copies with equal labels (A7), and a bound for another quantity (A8). A9 proves Lemma E and Theorem 2, and A10 proves Theorem 14.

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

**Step 3: the way back to ν.** By [FL, Lemma 4], which is proved by hand, the mean letter of every invariant law on X is greater than ϑ. So there is m₀ such that every smooth word of length at least m₀ has a mean letter at least ϑ. Otherwise the empirical laws of longer and longer exceptions would have an invariant limit with mean at most ϑ. Let V be the word from site 0 up to the next copy of x₀…x_{n−1}, and P_j(n) the probability that J = j for this V. For n ≥ 2m₀ and N_j = ⌊(n − m₀)ϑ^j⌋ we have P_j(n) ≤ 2(q/ϑ)^j · o(N_j). This is Lemma E. It follows from Lemma C and is proved at the beginning of A9.

Put δ = 1/2 + log₂(q/ϑ) = 0.52268…. Lemma D holds for each single word V. Take the mean and use Lemma E: for every n ≥ 2m₀ and every k ≥ 0

**2 Σ_{j=0}^{2k+1} 2^{δj} o(N_j) ≥ ν(v₂(σ(V)) ≤ k).**  (2)

**Proof of Corollary 3.** For this k the right side is at least c for infinitely many n. All N_j are at least n − m₀, and o does not increase. So o(n − m₀) ≥ c/C_k for infinitely many n, with a number C_k that depends on k only. As o does not increase, o(n) ≥ c/C_k for all n, and 𝔟 > 0 by Theorem 1(a), (b). ∎

**Proof of the second half of Corollary 3.** C preserves ν and maps the next copy of a word to the next copy of the exchanged word, so σ(CV) has the law of σ(V). As σ(V) + σ(CV) = 3|V|, a power of 2 that divides both letter sums divides |V|. So if 2^{k+1} does not divide |V| with probability at least c, it does not divide σ(V) with probability at least c/2, and the first half applies. ∎

**Proof of Theorem 2: outline, and what A9 adds.** The numbers o(n) do not increase by Step 1. If 𝔟 > 0, then o(n) ≥ 𝔟/2 for all n, and there is nothing to prove. Let 𝔟 = 0 and ε > 0. Then the length |V| = t₁ is at most n^{1+ε} with a probability that tends to 1, by [DL, Theorem 8.1(b)]. (There the first return of the longer word x_{−n}…x_n is considered; it is not before t₁.) So σ(V) ≤ 2n^{1+ε}, and for k = ⌈1 + (1 + ε)log₂ n⌉ the right side of (2) tends to 1. Inserted in (2), this already gives lower bounds by powers of n, with weaker exponents. The exponents of Theorem 2 need two changes, proved in A9. The letters are chosen in rounds of one or two letters, and a round of one letter costs nothing. And a potential, a combination of the lengths in four consecutive rows, shows that the mean letter of a long smooth word cannot stay near its lower bound in round after round. The constants are θ = log₂(2q²/ψ) = 1.02050… in (a) and θ/(1 + log₂ψ) = 0.47478… in (b), with ψ = (5 + √15)/4. No constant depends on n. The threshold in "sufficiently large" is not explicit, because of the speed in [DL, Theorem 8.1].

*Remark (better exponents, computer-assisted).* Every smooth word w has a mean letter at least 1.49995 − 1385/|w|, by [DB, Theorem C], which rests on a long computer search. With this bound in place of the potential, the proof in A9 gives the exponents **1.0001** in (a) and **0.4609** in (b).

*The limit of the method.* Each unit of the exponent of 2 in σ(V) costs one bit, a factor 2 in probability, and in the proof this exponent can be as large as about log₂ n. So even if every long smooth word had the mean letter 3/2, this proof would give the exponents 1 in (a) and 1/(1 + 2 log₂(3/2)) = 0.46085… in (b), and no better. This is a remark on the proof, not a theorem.

**What the bound excludes.** If 𝔟 = 0, almost every component of ν has a rule f for the index, a hidden clock (F3). Suppose that one guesses f(x) from x₀…x_{n−1}, even with the component known. Two copies of the word get the same guess, and f differs at copies at an odd distance. As R^k preserves ν, o(n) is at most twice the probability of error. Hence every such guess is wrong with probability at least ½·n^(−1.021) for large n, and at least ½·n^(−0.475) for infinitely many n. An error below n^(−1/2) for all large n is impossible. This is an average over ν, not a statement about each component or each word. Theorem 2 does not exclude that Σ_k o(2^k) is finite; in that case almost every letter, together with the first letters of all the pieces that grow out of it in the later rows, would come back in its row with a positive frequency, almost surely under the law Q of [UR], a typical place seen from far below [HD, Theorem 5].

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
- Theorem 14 bounds sums of p(n) and s(n) over some blocks of lengths. It gives no bound for all large n and none between the blocks, it does not show 𝔟 > 0, and it does not decide whether the column of a typical site of [UR] is unique or repeated in its row.
- For the Kolakoski sequence the tests give conditions only (Section 5), and Theorem 2 says nothing. Nothing is claimed about any other single sequence.
- The samples are no evidence about the limits.

---

# Appendix

## A1. Proof of Theorem 5

A *prefix limit* is a weak limit of the laws of K seen from a uniform site i < N, along some sequence N → ∞.

*A finite count.* Let 𝒩(n) be the number of smooth words of length n. For every invariant law on X, the κ-th copy after a site begins within M sites except with probability at most κ𝒩(n)/M. For by Kac's lemma [Kac] ∫_{[w]} t₁ ≤ 1, so ∫_{[w]} t_κ ≤ κ; sum over w and use Markov's inequality.

*Step 1 (from K to laws).* For an invariant law μ on X define S_μ(n, κ) and T_μ(n, κ) in the same way, for a site drawn from μ. If N_i leads to the prefix limit μ, then S_{N_i}(n, κ) → S_μ(n, κ), and the same for T. For by the finite count the κ copies end within M + n letters except with μ-probability at most κ𝒩(n)/M. This event is decided by M + n letters. So along N_i its frequency in K has the same bound in the limit, and outside it the two quantities depend on M + n letters only. Let M → ∞.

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

*One length is a finite count.* If a success for (n; k, l) is counted only when t_l ≤ M, the probability changes by at most l·𝒩(n)/M, by the finite count in A1.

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

*Proof.* If two sites at an odd distance d begin with the same n-word, then f has the same value at both. So f(S^{i+1}x) = f(S^i x) for some i < d. Let ε > 0. In Lemma E keep only the pairs with |V| ≤ n^{1+ε}. The mean letter of long smooth words is at most ϑ′ = 1.5234, by [FL, Lemma 4], by the argument of Step 3 in Section 4. So for these pairs ℓ_j ≤ Λ_j = C·n^{1+ε}ϑ′^j. The first marginal is at most m₀ν, and ν is invariant. So the mass of these pairs is at most m₀Λ_j·a(N_j). Hence the probability of J = j and |V| ≤ n^{1+ε} is at most (q/ϑ)^jΛ_j·a(N_j). Insert this in Lemma D, applied to the words V with |V| ≤ n^{1+ε}, whose probability tends to 1. With δ′ = δ + log₂ ϑ′ the sum of C·n^{1+ε}2^{δ′j}a(N_j) over j ≤ 2k + 1 is at least 1 − o(1), for the same k as in the proof of Theorem 2. The numbers a(n) do not increase, and N_j ≥ n − m₀. So this sum is at most C·n^{(1+ε)(1+2δ′)}·a(n − m₀), which gives the first bound, since 1 + 2δ′ = 3.2599…. For the second put τ = log₂ϑ = 0.56228… and β = 1.535. Then β > (1 + 2δ′)/(1 + 2τ) = 1.5344…, and δ′ > βτ. Suppose that a(m) < m^{−β} for all m from n/2 to n^{2.13}. For small ε and large n all N_j with j ≤ 2k + 1 lie in this range, since 1 + 2τ < 2.125, and N_j ≥ (n/2)ϑ^j. So the sum is at most C·n^{1+ε−β}Σ_{j≤2k+1}2^{(δ′−βτ)j} ≤ C′·n^{(1+ε)(1+2δ′) − β − 2βτ(1+ε)}. As 1 + 2δ′ − β(1 + 2τ) < 0, this tends to 0 for small ε, which contradicts the lower bound 1 − o(1). ∎

**Laws used.** Everything is stated under ν, for a random site; in Section 4 there are also fair letters, independent of the sequence. A place reached by going to a later copy has the law ν again, because R preserves ν. Given x₀…x_{n−1} = w, the row above has the law ν given [v] exactly (Proposition 9(d)). In Theorem 12 the masses are taken from [EP], where the component has another law; the change is exact for sets invariant under C. In Section 6 the sites are uniform in finite rows, and each row is the last row of a tile of fixed height, drawn with probability proportional to its letter sum.

## A9. Lemma E, and the proof of Theorem 2(a), (b)

### The way back to ν

*This part is from version 1, where it stood in Section 4.* Every smooth word of length at least m₀ has a mean letter at least ϑ (Section 4, Step 3). A smooth word of length m ≥ m₀ therefore has expansions of length at least ϑm, and these are smooth words again.

Draw x from ν and independent fair letters c₁, c₂, …. Let x⁽⁰⁾ = x, and let x⁽ʲ⁾ be the sequence with the run lengths x⁽ʲ⁻¹⁾ in which a run with the letter c_j begins at site 0 and belongs to the site 0 of x⁽ʲ⁻¹⁾. The sites of x⁽ʲ⁾ that come from one site of x form its *image*. We need two facts.

- **(I1)** *For a site of x⁽ʲ⁾ in the image of site 0, shift x⁽ʲ⁾ to this site, and give it the weight q^{−j}. The sum over all these sites has the law ν:* E q^{−j} Σ_i F(S^i x⁽ʲ⁾) = ∫F dν. For j = 1 this is [DL, Lemma 2.1(d)], summed over the first letter and the place in the run. Then use induction.
- **(I2)** *Let r ≥ 0 depend on x only, such that x ↦ S^r x preserves ν. Then S^r x, with the first letters c′₁, c′₂, … of the images of its site 0 in the rows below, has again the law ν × (fair letters).* For c′_i is c_i or the other letter, and which of the two is decided by x and c₁, …, c_{i−1}. So for each fixed x the map from (c_i) to (c′_i) is a bijection on the first j letters, for each j, and the c′_i are fair and independent of x.

**Lemma E.** *Let V be the word from site 0 up to the next copy of x₀…x_{n−1}, and P_j(n) the probability that J = j for this V. If n ≥ 2m₀ and N_j = ⌊(n − m₀)ϑ^j⌋, then P_j(n) ≤ 2(q/ϑ)^j · o(N_j).*

*Proof.* Let J = j. The length ℓ_i is the distance in x⁽ⁱ⁾ between the images of the two copies. For i < j it is even. So the images of the two copies begin with the same letter in each of the rows 1, …, j, and in x⁽ʲ⁾ they are equal words at the odd distance ℓ_j. Pair each site in the image of the first m₀ letters of the first copy with the corresponding site of the second one. To the right of it there is at least the image of the last n − m₀ ≥ m₀ letters of the copy, and this has at least (n − m₀)ϑ^j letters. So both sites of a pair begin the same word of length N_j. There are at least m₀ϑ^j pairs. Give each the weight q^{−j}. This defines a measure of mass at least m₀(ϑ/q)^j P_j(n).

Its marginals are at most m₀ν. For the first sites use (I2) with r = 0, 1, …, m₀ − 1 and then (I1); the restriction to J = j only makes the measure smaller. For the second sites go first to the next copy, x ↦ R x, which preserves ν, and then do the same. So Lemma C gives m₀(ϑ/q)^j P_j(n) ≤ 2m₀·o(N_j). ∎

### The better exponents

*New in version 1.1; the argument was supplied in an outside exchange.* We use the notation of Section 4 and of the first part of A9: q = 3/2, the rows x⁽ⁱ⁾ with the letters c_i, the facts (I1) and (I2), Lemma C, the word V, the lengths ℓ_i and the first odd level J. Let y_i be the length of the image in x⁽ⁱ⁾ of the n-word x₀…x_{n−1}. So y₀ = n, y_{i+1} is the letter sum of this image, and y_i depends on c₁, …, c_{i−1} only. Put h_i = |y_{i+1} − q·y_i|. All words below are factors of smooth sequences, so they contain neither 111 nor 222.

**Lemma J.** *For all j ≥ 0 and m ≥ 1, if the letters are fair, E[(y_j − m)₊ ; J = j] ≤ 2n·q^j·o(m).*

*Proof.* As in the proof of Lemma E, on J = j the images in x⁽ʲ⁾ of the n-word and of its next copy are equal words at the odd distance ℓ_j. At least (y_j − m)₊ sites of the first image have m letters of the image to their right. Pair each of them with the corresponding site of the second image, and give the pair the weight q^{−j}. Both sites of a pair begin the same m-word. The first image is the union of the images of the n letters x_r; for each r, (I2) with this r and then (I1) show that the first marginal is at most nν, also after the restriction to J = j. For the second sites go first to the next copy by R, which preserves ν. So Lemma C gives q^{−j}E[(y_j − m)₊ ; J = j] ≤ 2n·o(m). The copies may overlap; the two marginals are bounded separately. ∎

**Rounds.** For one word V we choose the letters as follows. If ℓ₀ is odd, stop: J = 0. Otherwise begin at stage i = 1. At stage i the letters c₁, …, c_{i−1} are chosen and ℓ_i is known. If ℓ_i is odd, stop: J = i. Otherwise let r = v₂(ℓ_i) ≥ 1, let u_a be the value of ℓ_{i+1} for c_i = a, and v_{ab} that of ℓ_{i+2} for c_i = a, c_{i+1} = b. Then

u₁ + u₂ = 3ℓ_i, v_{a1} + v_{a2} = 3u_a, v_{1b} + v_{2b} = 9ℓ_i/2.

The first two hold because the two values of one letter give complementary words; the third is the halving step in the proof of Lemma D. If v₂(u₁) < r, then also v₂(u₂) < r; draw c_i fair and go to stage i + 1 (a *one-letter round*). Otherwise 2^r divides u₁ and u₂, so in each row a of the table (v_{ab}) either both entries are divisible by 2^r or neither is. As v_{1b} + v_{2b} has the exponent r − 1, there is a row with neither. Put c_i equal to the first such a, draw c_{i+1} fair, and go to stage i + 2 (a *two-letter round*). Each round lowers the exponent of 2 in ℓ by at least 1, so if v₂(ℓ₁) ≤ K the rule stops after at most K rounds. Later letters are fair. We call this law of the letters, given x, the *selected* law. A stop after f one-letter and g two-letter rounds is at J = 1 + f + 2g. Row and letters determine the rounds, so

the selected probability of c₁, …, c_{J−1} is at most 2^g times its fair probability.  (A9.1)

**A potential.** *For i ≥ 3,*

4h_i ≤ q·y_{i−2} − 2y_{i−3} + h_{i−2} + 9.  (A9.2)

*Proof.* Let Z, Y, X be the images of the n-word in x⁽ⁱ⁻³⁾, x⁽ⁱ⁻²⁾, x⁽ⁱ⁻¹⁾. So Y has the run lengths Z, X has the run lengths Y, and |Z| = y_{i−3}, |Y| = y_{i−2}, |X| = y_{i−1}. For a word U put Alt(U) = U₁ − U₂ + U₃ − …. The image in x⁽ⁱ⁾ has runs of the lengths X with alternating letters, so its letter sum minus q times its length is ±Alt(X)/2. Hence 2h_i = |Alt(X)|, and in the same way 2h_{i−2} = |Alt(Z)|.

Replace each letter X_k by X_k − q = ±1/2; this changes Alt(X) by at most q. A run of length 2 of X then contributes 0, and a run of length 1 contributes ±1/2. The letter of the runs of X alternates, and the sign of a place in Alt changes with the parity of the number of places before it. So 2|Alt(X)| ≤ 3 + |S₀|, where S₀ is the sum, over the places j of Y with Y_j = 1, of (−1)^(number of 2s before j in Y). The runs of Y have the lengths Z_k, and their letters alternate. Let P be the indices k whose run consists of 1s, and P′ the others; P and P′ alternate. Put σ_k = (−1)^(sum of Z_l over l < k in P′). Then S₀ = Σ_{k∈P} σ_k Z_k. For T₀ = Σ_{k: Z_k=2} σ_k,

S₀ − T₀ = Σ_{k∈P} σ_k − Σ_{k∈P′} σ_k + Σ_{k∈P′, Z_k=1} σ_k.

Each index in P is followed by one in P′ with the same σ, so the first two sums differ by at most 2. In the last sum the signs alternate, so it is at most 1 in absolute value. So |S₀ − T₀| ≤ 3. Let N₁ and N₂ be the numbers of 1s and 2s in Z. The sign σ changes exactly at the indices in P′ with Z_k = 1. Z has no 111, so between two consecutive 2s of Z there are at most two 1s, and at most one of them is in P′; before the first and after the last 2 there are at most two such indices together. If the signs σ_k of the 2s of Z change t times, both signs occur at least t/2 times, so |T₀| ≤ N₂ − t. The indicator of Z_k = 1 is 2 − Z_k, and its alternating sum shows that P′ contains at least N₁/2 − 1 − |Alt(Z)|/2 indices with Z_k = 1. So t ≥ N₁/2 − 3 − |Alt(Z)|/2. Together, 2|Alt(X)| ≤ 9 + N₂ − N₁/2 + |Alt(Z)|/2, and N₂ − N₁/2 = q|Y| − 2|Z|. ∎

Let ψ = (5 + √15)/4 = 2.2182…, ψ₁ = qψ/(4ψ² − ψ − 2) = 0.21516… and ψ₂ = 2ψ₁/ψ = 0.19399…. Then q + ψ₂ + ψ₁ = 4ψψ₁ and q² + qψ₂ − qψ₁ = ψ. Put

Φ_i = y_i + ψ₂y_{i−1} − qψ₁y_{i−2} + 2ψ₁y_{i−3} − ψ₁h_{i−2} − 5 for i ≥ 3, and Φ_i = 3^{i−3}y_i for i ≤ 2.

**Lemma K.** *Let n be large. (a) Φ_i ≤ (6/5)y_i for all i, and y_i ≤ Φ_i for i ≥ 3. (b) Let i ≥ 1 and let c₁, …, c_{i−1} be fixed. If c_i is fair, E Φ_{i+1} ≥ (5/4)Φ_i. If c_i is fixed in any way and c_{i+1} is fair, E Φ_{i+2} ≥ ψΦ_i.*

*Proof.* (a) The ratio r_i = y_{i+1}/y_i is the mean letter of a word of length at least n without 111 and 222, so it lies in [1.3, 1.7]. With h_{i−2} = y_{i−2}|r_{i−2} − q|,

Φ_i/y_i = 1 + ψ₂/r_{i−1} + ψ₁(2/r_{i−3} − q − |r_{i−2} − q|)/(r_{i−1}r_{i−2}) − 5/y_i,

and for ratios in [1.3, 1.7] the sum of the first three terms lies between 1.04 and 1.16. For i ≤ 2 the claim is clear. (b) The two values of c_i give complementary images, so E y_{i+1} = q·y_i for a fair c_i, and h_i does not depend on c_i. For i ≥ 3 this gives E Φ_{i+1} ≥ E y_{i+1} = q·y_i ≥ (q/1.2)Φ_i. For i = 1 we have Φ₂ = y₂/3 ≥ y₁/3 = 3Φ₁, and for i = 2 we have Φ₃ ≥ y₃ ≥ y₂ = 3Φ₂ by (a); here y does not decrease. For two letters and i ≥ 3, E y_{i+2} = q·y_{i+1} and y_{i+1} ≥ q·y_i − h_i, so

E Φ_{i+2} ≥ (q² + qψ₂ − qψ₁)y_i + 2ψ₁y_{i−1} − (q + ψ₂ + ψ₁)h_i − 5 = ψy_i + 2ψ₁y_{i−1} − 4ψψ₁h_i − 5.

By (A9.2) this is at least ψΦ_i + 5(ψ − 1) − 9ψψ₁, and 5(ψ − 1) − 9ψψ₁ = 1.79… > 0. For i = 1, 2, Φ_{i+2} ≥ y_{i+2} ≥ y_i ≥ 3Φ_i. ∎

**Lemma L (a finite inequality).** *Let 0 < ρ₀ ≤ 1 and K ≥ 0, and let Γ be the event that ℓ₀ is odd or v₂(ℓ₁) ≤ K, an event of the row. If ν(Γ) ≥ ρ₀ and n is large, then*

Σ_{f+g≤K} (6/5)^f (2q²/ψ)^g · o(m_{f,g}) ≥ ρ₀/100, where m_{f,g} = ⌊ρ₀n(5/4)^fψ^g/256⌋.

*Proof.* Use the selected law. On Γ with ℓ₀ even, after f one-letter and g two-letter rounds we are at stage i = 1 + f + 2g, and by Lemma K(b) the numbers Φ_i/((5/4)^fψ^g) form a submartingale, stopped after at most K rounds. At the start Φ₁ = y₁/9 ≥ n/9; at the stop i = J and Φ_J ≤ (6/5)y_J. On Γ with ℓ₀ odd put f = g = J = 0 and use y₀ = n. So E[1_Γ·y_J/((5/4)^fψ^g)] ≥ 5ρ₀n/54 under the selected law, and after replacing y_J by (y_J − m_{f,g})₊ at least 5ρ₀n/54 − ρ₀n/256 > ρ₀n/20 remains. On the other hand, the stops with given f and g have J = j = 1 + f + 2g, and y_J depends on c₁, …, c_{J−1} only. By (A9.1) and Lemma J they contribute at most 2^g·2n·q^{1+f+2g}·o(m_{f,g})/((5/4)^fψ^g) = 2nq(6/5)^f(2q²/ψ)^g·o(m_{f,g}), and the stops with ℓ₀ odd at most 2n·o(m_{0,0}). So ρ₀n/20 ≤ 2n(q + 1) times the sum. ∎

**Proof of Theorem 2(a), (b).** If 𝔟 > 0 there is nothing to prove. Let 𝔟 = 0, ε > 0 and K = ⌈1 + (1 + ε)log₂ n⌉. As in Section 4, ν(Γ) → 1 by [DL, Theorem 8.1(b)]; take ρ₀ = 1/2. Put θ = log₂(2q²/ψ) = 1.02050…. As 6/5 < 2^θ, the sum of the weights in Lemma L is at most a constant times 2^{θK}, hence at most a constant times n^{θ(1+ε)}. All m_{f,g} are at least ⌊n/512⌋, and o does not increase. So o(⌊n/512⌋) ≥ c·n^{−θ(1+ε)} for large n, with c > 0. This gives (a), as θ < 1.021.

(b) Suppose that o(m) < m^{−0.475} for all m with n/1024 ≤ m ≤ n^{2.2}. All m_{f,g} lie in this range if ε is small and n is large, since 1 + log₂ψ < 2.15. Then the left side of Lemma L is at most a constant times n^{−0.475} Σ_{f+g≤K} ((6/5)(4/5)^{0.475})^f (2^θψ^{−0.475})^g. The second base is 2^{θ − 0.475 log₂ψ} = 1.389… and greater than the first, 1.079…. So the left side is at most a constant times n^{−0.475 + (1+ε)(θ − 0.475 log₂ψ)}. Since θ/(1 + log₂ψ) = 0.47478… < 0.475, the exponent is negative for small ε, and the left side tends to 0. This contradicts Lemma L for large n. ∎

*Remark (computer-assisted).* Replace Φ_i by y_i, the factor 5/4 by q, and ψ by qϑ with ϑ < 1.49995. Lemma K then holds for long words without the potential, since in a two-letter round E y_{i+2} = q·y_{i+1} ≥ qϑ·y_i: by [DB, Theorem C] every smooth word w has a mean letter at least 1.49995 − 1385/|w|. The same proof gives the exponents log₂(3/ϑ) and log₂(3/ϑ)/(1 + log₂(qϑ)), that is **1.0001** in (a) and **0.4609** in (b). With the bound ϑ = 1.4766 of Section 4 in place of the potential this gives 1.0227 and 0.4763; the potential raises the effective mean letter from ϑ to ψ/q = 1.4788….

## A10. Proof of Theorem 14

*New in version 1.1.* Let p(n) = ν(|V| odd) and s(n) = ν(σ(V) odd), where V is the word from site 0 up to the next copy of x₀…x_{n−1}.

**From p to s.** C preserves ν and maps the next copy of a word to the next copy of the exchanged word, and σ(CV) = 3|V| − σ(V) ≡ |V| + σ(V) mod 2. So ν(|V| + σ(V) odd) = s(n). If |V| is odd, one of σ(V) and |V| + σ(V) is odd. Hence p(n) ≤ 2s(n), and the statement for s follows from that for p with 2K₀ in place of K₀. The consequences in Theorem 14 follow from the block sums: if p(n) ≤ K₁n^{−0.493} for all n, the block sums are at most 2K₁M^{0.507}; and in a block with sum above M^{0.507} the lengths with p(n) < M^{−0.493}/4 contribute less than M^{0.507}/2, while each other length contributes at most 1.

We use the notation of Section 4 and A9 with B = m₀: ϑ = 1.4766, and every smooth word of length at least B has a mean letter between ϑ and ϑ′ = 3 − ϑ (the upper bound follows from the lower one for the exchanged word). Put τ = log₂ϑ, τ′ = log₂ϑ′, t = log₂(3/ϑ) = 1.02268…, d = 0.573 and m = τ + (ϑ/6)(τ′ − τ) = 0.57335…. Let n ≥ 3B. In the row x⁽ʲ⁾ let U_j and W_j be the lengths of the images of the first B letters x₀…x_{B−1} and of the last B letters x_{n−B}…x_{n−1}. They depend on c₁, …, c_{j−1} only, and U₀ = W₀ = B. Let Γ_k be the event that ℓ₀ is odd or v₂(ℓ₁) ≤ k.

### A10.1 Steering (exchangeable)

**Lemma F.** *There is c₁ > 0 such that for all n ≥ 3B and k ≥ 0, with fair letters,*

ν(Γ_k) ≤ (2q/B) Σ_{j=0}^{2k+1} 2^{tj/2} E[q^{−j}U_j ; J = j, W_j ≥ c₁B·2^{dj}].  (A10.1)

Only (A10.1) is used below. Any other choice of the letters that gives (A10.1) with other numbers t and d can replace this lemma; the exponent of Theorem 14 changes accordingly.

*Proof.* *A biased law.* Given x, let P be the law of the letters whose density against fair letters, through c_j, is U_{j+1}/(q^jU₁). This is consistent: given c₁, …, c_{j−1}, the two values of c_j give complementary images of the first B letters in x⁽ʲ⁾, so the two values of U_{j+1} add up to 3U_j. Under P the letter c_j has the conditional probability U_{j+1}/(3U_j), the mean letter of a smooth word of length U_j ≥ B divided by 3; so it lies in [ϑ/3, ϑ′/3]. For an event of c₁, …, c_{j−1}, j ≥ 1, the density of P is U_j/(q^{j−1}U₁) ≤ qU_j/(q^jB).

*Steering.* Let P* be the following law, given x. Take the letters in pairs (c_i, c_{i+1}), i = 1, 3, 5, …. Before a pair, if ℓ₀, …, ℓ_i are all even, then by the halving step of Lemma D, for each value of c_{i+1} there is a value of c_i that makes v₂(ℓ_{i+2}) < v₂(ℓ_i). If one value of c_i does this for both values of c_{i+1}, fix c_i to it and draw c_{i+1} from P given the past. Otherwise each value of c_i has a good value of c_{i+1}; draw c_i from P and fix c_{i+1} to a good value for it. After the pair in which J falls, and if ℓ₀ is odd, all letters are drawn from P. A pair has under P* at most 3/ϑ = 2^t times its probability under P. The event J = j and the length W_j depend on c₁, …, c_{j−1}, so on the first ⌊j/2⌋ pairs. Hence P*(J = j, W_j ≥ w) ≤ 2^{tj/2}P(J = j, W_j ≥ w) for every w. On Γ_k, J ≤ 2k + 1 under P*, since each pair without an odd length lowers v₂(ℓ_i) for odd i by at least 1.

*Growth of W under P*.* Given the past, the two values of c_j give complementary images of the last B letters, so the two possible values of W_{j+1}/W_j add up to 3 and lie in [ϑ, ϑ′]. A letter drawn from P takes the larger value with probability at least ϑ/3. If x ∈ [ϑ, 3/2] is the smaller value, the mean of log₂(W_{j+1}/W_j) is at least (1 − ϑ/3)log₂x + (ϑ/3)log₂(3 − x), which increases in x up to 3 − ϑ; so it is at least τ + (ϑ/3)(τ′ − τ). A fixed letter gives at least τ. So each pair adds at least 2m to log₂W in conditional mean, also after the exit, and each pair adds between 0 and 2. By Azuma's inequality, given x, the probability that log₂(W_{2l+1}/W₁) < 2dl is at most exp(−2(m − d)²l). Choose l₀ with Σ_{l≥l₀} exp(−2(m − d)²l) ≤ 1/2 and put c₁ = 2^{−d(2l₀+2)}. As W does not decrease and W₁ ≥ B, with P*-probability at least 1/2 we have W_j ≥ c₁B·2^{dj} for all j.

*Together.* So ν(Γ_k)/2 ≤ Σ_{j≤2k+1} E_ν P*(J = j, W_j ≥ c₁B2^{dj}) ≤ Σ_j 2^{tj/2} E_ν P(J = j, W_j ≥ c₁B2^{dj}), and the density of P gives (A10.1). For j = 0 no letters are involved, and U₀/B = 1. ∎

### A10.2 The count

**Lemma G.** *There is C_B, depending on B only, such that for all large N and all j ≥ 0, with fair letters,*

Σ_{n=N}^{2N} E[q^{−j}U_jW_j ; J = j] ≤ C_B Σ_{r∈I_j} p(r), I_j = [(N − 2B)ϑ^j, 2Nϑ′^j].

*Proof.* *Witnesses.* Fix n ∈ [N, 2N] and let J = j. In x⁽ʲ⁾ the images of the n-word and of its next copy are equal words at the odd distance ℓ_j (proof of Lemma E). Take a site a in the image of the first B letters and a site b in the image of the last B letters, and let w be the word of x⁽ʲ⁾ on [a, b], of length r = b − a + 1. Then w occurs also at a + ℓ_j, and (n − 2B)ϑ^j ≤ r ≤ nϑ′^j, so r ∈ I_j. We call (n, a, b) a *witness*; there are U_jW_j of them, each with the weight q^{−j}.

*Charge.* Let a = v₀ < v₁ < … < v_e = a + ℓ_j be the successive places of x⁽ʲ⁾ where w begins. The gaps add up to the odd number ℓ_j, so one of them is odd; charge the witness to the first odd gap (v_i, v_{i+1}). At v_i the word w begins, and its next copy is at an odd distance. Copies of w may lie strictly between a and a + ℓ_j, so the charge need not go to a.

*Laws.* The row x⁽ʲ⁾ seen from a determines everything: x⁽ʲ⁻¹⁾, …, x are its run-length sequences, and the letters c_i are the first letters of the images of site 0 of x. Let a lie in the image of x_l, l < B. By (I2) with r = l and then (I1), the law of x⁽ʲ⁾ seen from these sites, with the weights q^{−j}, is ν, for each l. So the weighted number of witnesses is the mean number, per site of a row with law ν, of witnesses that start there. As ν is shift-invariant, the mean mass sent from a site equals the mean mass received by a site. It remains to show that a site v and a length r receive at most C_B charges in all; then the mass received is at most C_B Σ_{r∈I_j} ν(the r-word at site 0 has its next copy at an odd distance) = C_B Σ_{r∈I_j} p(r).

*Presentations.* Fix the row x⁽ʲ⁾, a site v and r, so the word w is fixed. A witness charged to v has a *presentation*: the n-word u, the letters c₁, …, c_j at its first site, and the place of a in the image of u. Every presentation of w is an expansion of u in which w lies, and the j-cells of x⁽ʲ⁾ that touch w are the images of at least n − 2B ≥ 9 consecutive letters of u. Take one presentation as the reference. By [DL, Lemma 6.2], applied to two places where w occurs, every j-cell of the reference that touches w, except the first four and the last four, is a j-cell of every other presentation, with the same place in w and the same j-type. Call these cells the common cells. In another presentation, the cells that touch w to the left of the common cells are, except the first four of them, again cells of the reference by the same lemma, and the reference has at most four such cells. So there are at most eight on each side. Moreover a lies in the image of one of the first B letters of u, so at most B − 1 letters of u precede the first cell that touches w; the same holds at the end. So u consists of at most B + 7 letters, the letters of the common cells, and at most B + 7 letters. There are at most 4^{B+8} such words u. They fix n and the place of the common cells in u. The j-type of a common cell gives its column, and moving this column back to the first site of u across the letters before it (as in (I2)) gives c₁, …, c_j; then the image of u is known, and with it the place of a. So there are at most C_B = 4^{B+8} presentations.

*One charge per presentation.* Fix a presentation. Its witnesses in the row belong to different copies of u in x, in the same order, and for each of them the end a + ℓ_j is the place with the same offset in the image of the next copy of u. A later witness with the same presentation belongs to a later copy of u, so its start is not before a + ℓ_j. So the ranges [a, a + ℓ_j] of these witnesses have disjoint interiors, and the gap (v_i, v_{i+1}) lies in at most one of them. So v and r receive at most one charge for each presentation. ∎

**The two lemmas together.** For N large, k ≥ 0 and a number C independent of N and k,

Σ_{n=N}^{2N} ν(Γ_k) ≤ C Σ_{j=0}^{2k+1} 2^{(t/2−d)j} Σ_{r∈I_j} p(r).  (A10.2)

Indeed, in (A10.1) bound the indicator of W_j ≥ c₁B2^{dj} by W_j/(c₁B2^{dj}), sum over n and use Lemma G; C = 2qC_B/(c₁B²).

### A10.3 The column below a site

We use the law Q of [UR, §1]: rows x⁽ⁱ⁾, i ∈ ℤ, in which row i + 1 is the run-length sequence of row i, each with a marked site; under Q the pairs D_i = (letter of the marked site of row i + 1, offset of the marked site of row i in its run) are independent and uniform on {(1,0), (2,0), (2,1)}. Moving up one row preserves Q and is ergodic. Row 0 has a density at most 4/3 against ν [UR, (3)], and so has every row, with its marked site. For h ≥ 1 the *h-cell* of a site of row −h is the image of a site of row 0; its *h-type* is this letter of row 0 with the first letters of its images in the h rows below, and the *h-address* of a site is its h-type with its offset in the cell. Let g = γ/log 2 ≥ log₂(3/2), where γ is the growth rate of [DL, Theorem 6.1(a)]. In row −h let L be the length of the h-cell of the marked site and, for 0 < ζ < 1 and i = h − ⌊ζh⌋, let L′ be the length of its i-cell.

**Lemma H.** *Let 0 < ζ < 1 and η > 0 with 4η < ζg and η < g/4, and let ω > ζ log₂3. Q-almost surely, for all large h:*
*(E1) log₂L ≥ (g − η)h and log₂(L/L′) ≥ 3ηh;*
*(E2) for every integer ϱ with L2^{−ηh−1} < ϱ ≤ L2^{−ηh} the word of row −h on [−ϱ, ϱ] lies in the h-cell of the marked site, has length at least 2^{(g−2η)h}, and every site where this word begins, at the same centre, has the i-address of the marked site;*
*(E3) the first site to the right of the marked site with the same h-address has rank at most 2^{ωh} among the sites to the right with the same i-address.*

*Proof.* (E1) Let λ_k be the length of the image k rows below of the marked site of row 1 (the parent), and λ′_{k−1} that of the marked site of row 0 (the child), k ≥ 2. The child's (k−2)-type with its pair D₀ determines the parent's (k−1)-type with the child's offset, and conversely. Under Q the r-type of a marked site has the mass ℓ_{r+1}/3^{r+1} [UR, (3)], and D₀ is uniform and independent of the child's type. So λ′_{k−1}/λ_k is the conditional Q-probability of the observed D₀ given the parent's (k−1)-type, and Z_k = log₂λ_k − log₂λ′_{k−1} ≥ 0 converges almost surely to a finite Z by martingale convergence. E Z_k is a conditional entropy and converges to E Z. Under Q the length of the image k rows below of the marked site of row 0 has the ν-law of L_k, so by telescoping and [DL, Theorem 6.1(a)] the Cesàro means of E Z_k tend to g; so E Z = g. Now log₂(L/L′) is the sum of the Z_k for the ⌊ζh⌋ pairs of rows from row 0 down to row −⌊ζh⌋, with k ≥ h − ⌊ζh⌋. For K ≥ 2 and large h it is at least the sum of Y_K = inf_{k≥K} Z_k over these rows. By the ergodic theorem for moving up one row, and then K → ∞ (monotone convergence), liminf log₂(L/L′)/h ≥ ζg > 4η. The same sum over all h rows, with the terms k < K left out, gives liminf log₂L/h ≥ g.
(E2) Given its h-type, the marked site is uniform in its h-cell under ν, so the word leaves the cell with probability at most (4/3)·2(L2^{−ηh} + 1)/L; on (E1) this is summable in h. The length is 2ϱ + 1 > L2^{−ηh} ≥ 2^{(g−2η)h} on (E1). For each of the three i-cells on either side of the marked i-cell and each a ≤ h + 1, [DL, Lemma 6.3] gives that the cell has more than 2^{a−2ηh} sites while L′ ≤ 2^{a+1−3ηh} with Q-probability at most (4/3)·2^{1−ηh}. Summing over the h + 2 values of a with 2^a ≤ L < 2^{a+1}, over the six cells and over h, and using (E1), these six cells and the marked one have together at most 7L2^{−2ηh} < ϱ sites for large h. So at least three i-cells lie strictly between the cell at each end of the word and the marked one, and [DL, Lemma 6.2] gives the i-address.
(E3) Under ν, induce on the sites with a given i-address. It splits into at most 3^{h−i} h-addresses, and by Kac's lemma [Kac] the first return to its own part, counted in visits to the i-address, has mean at most 1 on each part. So the rank has ν-mean at most 3^{⌊ζh⌋} and Q-mean at most (4/3)3^{ζh}. By Markov's inequality and Borel–Cantelli the rank is at most 2^{ωh} for large h. ∎

Let θ_h be the distance in row 0 from the marked site to the next site with the same h-type (letter and first h letters of the column). The copies of the h-type in row 0 are the sites of row −h with the h-address of the marked site, in the same order. Two such copies have the same digit h + 1 of the column if and only if their places in row −h are at an even distance, since the runs of row −h−1 alternate. So θ_{h+1} > θ_h exactly when the first such place to the right in row −h is at an odd distance.

**Lemma I.** *Let α = 0.493, choose ζ, η, ω as in Lemma H with ω < α(g − 2η), and let K₀ > 0 and D ≥ 5Ω/g, Ω ≥ 1. Put h₀ = ⌈2log₂N/g⌉ and H = ⌈Ωh₀⌉. Suppose that Σ_{M≤r≤2M} p(r) ≤ K₀M^{1−α} for all M ∈ [N, N^D]. Then Q(θ_H ≠ θ_{h₀}) ≤ ε_N with ε_N → 0 as N → ∞, uniformly in such N.*

*Proof.* Let h₀ ≤ h < H, let (E1)–(E3) hold at h, and let θ_{h+1} > θ_h. For each ϱ as in (E2), the h-address visits carry the word on [−ϱ, ϱ], all visits of this word are i-address visits, and so the first h-address visit is among the first 2^{ωh} later visits of the word. Its distance is odd, so one of the first 2^{ωh} gaps between successive visits of the word is odd. Call this event E_ϱ. The radii ϱ of (E2) give Σ 1/(2ϱ + 1) ≥ 1/5 for large h. So, with r = 2ϱ + 1,

Q((E1)–(E3) at h, θ_{h+1} > θ_h) ≤ 5 Σ_{R₀ ≤ r ≤ 2^{h+3}} Q(E_ϱ)/r ≤ (20/3)·2^{ωh} Σ_{R₀ ≤ r ≤ 2^{h+3}} p(r)/r, R₀ = 2^{(g−2η)h}.

Here we used the density 4/3 and that R preserves ν, so that each of the first 2^{ωh} gaps of the r-word at a site is odd with ν-probability p(r). All these r lie in [N, N^D], since g − 2η > g/2 and H + 3 ≤ 2H. By the hypothesis on the blocks [2^eR₀, 2^{e+1}R₀], the last sum is at most a constant times K₀2^{−α(g−2η)h}, and the sum over h ≥ h₀ tends to 0 as N → ∞. The probability that (E1)–(E3) fail at some h ≥ h₀ tends to 0 by Lemma H. ∎

### A10.4 End of the proof

Let α = 0.493 and κ = t − 2d + 2(1 − α)τ′ = 0.49248… < α. Choose Ω = 6000 and ε > 0 so small that (g − ε)α > (g + ε + 3/Ω)κ; this is possible for every g ≥ log₂(3/2). Put D = 10⁵ ≥ 5Ω/g. Suppose that Theorem 14 fails for p and some K₀. Then there are arbitrarily large N with Σ_{M≤r≤2M} p(r) ≤ K₀M^{0.507} for all M ∈ [N, N^D]. Take such an N, large, and h₀, H as in Lemma I.

*Short returns.* Q has a constant density on each h-type against ν ⊗ fair letters [UR, (3)], a law that is invariant under moving along the row, and in which an h-type has the mass 2^{−h−1}. By Kac's lemma E_Qθ_{h₀} ≤ 2^{h₀+1}. So θ_{h₀} ≤ 2^{2h₀} up to probability 2^{1−h₀}, and by Lemma I also θ_H ≤ 2^{2h₀}, up to a probability that tends to 0. This event depends only on the row and on which sites have the H-type of site 0, so by [UR, (4)] it has the same probability under ν: the H-cell of site 0 is followed within 2^{2h₀} H-cells by one of the same H-type. By [UR, (5)] and Markov's inequality, the first 2^{2h₀} H-cells to the right have together at most 2^{3h₀}L_H sites, up to probability 2^{−h₀}. By [DL, Theorem 6.1(a)] and the uniform offset, with probability tending to 1 we have L_H ≤ 2^{(g+ε)H}, and at least 2N′ sites of the H-cell of site 0 lie at or to the right of it, where N′ = ⌊2^{(g−ε)H}⌋. Two H-cells of the same H-type are equal words, so for n ≤ 2N′ the n-word at site 0 then has a copy at a distance at most (2^{3h₀} + 1)L_H ≤ 2^{3h₀ + 1 + (g+ε)H}. So for N′ ≤ n ≤ 2N′ and k = ⌈(g + ε + 3/Ω)H⌉ + 2 we have σ(V) ≤ 2|V| < 2^{k+1}, and ν(Γ_k) ≥ 1/2 for large N.

*The contradiction.* Use (A10.2) with N′ in place of N. All r ∈ I_j, j ≤ 2k + 1, lie between N′/2 ≥ N and 2N′ϑ′^{2k+1} ≤ 2^{2H} ≤ N^D, since g ≤ τ′ (long smooth words grow by at most the factor ϑ′ in one expansion). So the block hypothesis gives Σ_{r∈I_j} p(r) ≤ C′(N′ϑ′^j)^{1−α}, and

(N′ + 1)/2 ≤ C″N′^{1−α} Σ_{j≤2k+1} 2^{(t/2 − d + (1−α)τ′)j} ≤ C‴N′^{1−α}2^{κk}.

As t/2 − d + (1 − α)τ′ = 0.246… > 0, the last sum is dominated by its last term. So N′^α ≤ 2C‴2^{κk}, that is (g − ε)αH ≤ (g + ε + 3/Ω)κH + O(1), which is false for large H. ∎

*Remarks.* (1) The threshold is (t + 2(τ′ − d))/(1 + 2τ′) = 0.49277…; with d = τ in place of d = 0.573 no concentration step is needed and the proof gives 0.503. (2) With the computer-assisted band of [DB, Theorem C] the same proof gives 0.4610. For ϑ → 3/2 the threshold tends to 1/(1 + 2log₂(3/2)) = 0.46085…, the limit of Section 4: again one bit per unit of the exponent of 2.

## Credits

The law ν is Dekking's [De]. The facts (F1) to (F3) are from our notes [FL], [SH] and [IG], the facts on the Kolakoski sequence in Section 5 from [BT], [OM] and [PL]. In the lower bound the halving step is [FC, (4)], after our note on short returns cited there; the return times are from [DL, Section 8]. Theorem 14 uses the law Q and the facts (3) to (5) of [UR], and the decoding and neighbour lemmas of [DL, Section 6]. The potential of A9 and the rounds of one or two letters come from an outside exchange. If 𝔟 = 0, the odd share o(n) is half the squared L²-distance between the rule for the index (an eigenfunction for the eigenvalue −1) and the functions of n letters. For linearly recurrent systems, Cortez, Durand, Host and Maass [CDHM, Propositions 7 and 8] and Bressaud, Durand and Maass [BDM, Theorem 1] characterise eigenvalues by sums over the scales, with the same conditional expectations; it follows that there o(n) is 1/2 for all n, or 0 for all large n. Eigenvalues that are measurable but not continuous, so that no finite window shows the phase with certainty, occur for Toeplitz systems of finite rank (Durand, Frank and Maass [DFM, Theorem 3]). These papers give criteria and no rates, and they do not cover the law ν. Unconditional lower bounds for the window that is needed are known for a different question, the coding radius of finitary factors of independent variables (Holroyd, Schramm and Wilson [HSW, Theorems 1–3]). We did not find a lower bound of the present kind in the literature; we searched arXiv and the web, not MathSciNet or zbMATH. For equal pieces in place of words, that 𝔟 = 0 forces the phases modulo each power of 2 to agree in the limit is in [EP, Corollary 2], without a rate.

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
- [DB] J. Paglino, *The frequency of 2s in the Kolakoski sequence lies in [0.499975, 0.500025]*, this repository, [density/density-bound](../../density/density-bound/NOTE.md), version 2. Theorem C (computer-assisted; used only in the remarks in Section 4, A9 and A10).
- [De] F. M. Dekking, *What is the long range order in the Kolakoski sequence?*, in: The Mathematics of Long-Range Aperiodic Order, Kluwer, 1997, 115–125.
- [DFM] F. Durand, A. Frank, A. Maass, *Eigenvalues of Toeplitz minimal systems of finite topological rank*, arXiv:1507.06879. Theorem 3.
- [DL] J. Paglino, *The size of windows under Dekking's law on smooth words*, this repository, [measures/dekking-law](../dekking-law/NOTE.md), version 1.2. Lemmas 2.1(d), 6.2, 6.3, Theorems A(i), 3.2, 4.1 with its proof, 6.1, (4.2), 8.1(b).
- [EP] J. Paglino, *When do equal pieces occur at both phases? An exact criterion for balanced components of Dekking's law*, this repository, [structure/equal-types-phases](../../structure/equal-types-phases/NOTE.md), version 1.2. Corollaries 2 and 7, Lemma 8, Theorem 10 with its proof.
- [ES] J. Paglino, *How often does the stretch between two letters stay even? One count that would prove Dekking's law ergodic*, this repository, [measures/even-stretches](../even-stretches/NOTE.md), version 1.2.
- [FC] J. Paglino, *Which columns does a word fix? Almost every word fixes none, and what one word with a positive share would imply*, this repository, [structure/fixed-columns](../../structure/fixed-columns/NOTE.md), version 1. Lemma 3, (4).
- [FL] J. Paglino, *If Dekking's law is not ergodic, its balanced components have mass at most 27/67*, this repository, [structure/free-levels](../../structure/free-levels/NOTE.md), version 1.2 (the bound is 81/202 since version 1.1). Theorem A(b), Lemmas 3 and 4, Section 4.
- [HD] J. Paglino, *Does a complete history come back with positive frequency? A dichotomy for the random smooth sequence*, this repository, [measures/history-density](../history-density/NOTE.md), version 1. Theorem 5.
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
- [UR] J. Paglino, *Unique or repeated? The full history of a typical place in iterated run-length expansions*, this repository, [structure/unique-or-repeated](../../structure/unique-or-repeated/NOTE.md), version 1. Section 1: the law Q, (3), (4), (5).
