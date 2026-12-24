# The passage test for smooth words is complete, and the Chvátal–Nilsson values have the same limit

**Author:** Johnny Paglino

*Version 1.1 (24 December 2026). New: Proposition 5 and the remarks after it in Section 5, on the letter shares over {1,b} with b even, and a paragraph on earlier bounds of this kind in Section 7. In Section 6 the bound for β\* over {1,2} is brought up to date. The rest is unchanged.*

**Abstract.** A word over two positive integers a < b is smooth if its run lengths, their run lengths, and so on, stay in {a,b}. Let β\* be the largest value that |#b − #a|/length keeps in long smooth words (the limsup). Two methods bound β\* from above. One is the maximal cycle ratio of a finite graph (Chvátal, Nilsson). The other is the *passage test*, the exhaustive search behind our density bound for the Kolakoski sequence K. We show that both have the exact limit β\*, over every alphabet. At every fixed number of levels the passage test closes for every β > β\* and for no β < β\*. The cycle ratios decrease to β\* as the number of levels grows. So the smooth words are uniformly balanced (β\* = 0) if and only if the test at one level closes for every β > 0, and if and only if the cycle ratios tend to 0. The same holds if several rows are counted together, with a constant that can depend on the sign. Over {1,3} we find β\* = (3−√5)/2. For even b ≤ 46 the cycle ratios give explicit bounds over {1,b} (computer-assisted): over {1,6}, for example, the share of each letter in a smooth word of length n is within 3.3·10⁻⁶ + 2.5·10¹¹/n of 1/2. So this says something only about extremely long words. **No bound for K is improved, and we do not know whether β\* = 0 over {1,2}.** The proofs are short compactness arguments. They give no rate.

**Status.** Theorem 1, Corollary 2 and Propositions 3 and 4 are proved by hand. Proposition 5 is computer-assisted; its status is at the end of this paragraph. A second AI reader rebuilt the proof of Theorem 1(b) from an earlier write-up, corrected its treatment of the sign, and supplied a proof of Theorem 1(c) for several rows. For one row over {1,2}, an earlier and different proof of (c) was refereed. The writer of this note rebuilt all proofs, simplified that of (c), and added Lemma 1 for all alphabets, Proposition 3 and Proposition 4. A blind AI referee then read the whole text of version 1 line by line, rebuilt the proofs, and recomputed small cases and a part of the table in §5 with a separate program. The referee found a gap in Proposition 3(a) for more levels than counted rows, and a missing credit for the frequency over {1,3}. Both are repaired here. The repairs were proposed by the referee, and the repaired passages have not been read again. The numbers in the first table of §5 and in §6 are finite computations; no theorem depends on them. The counts in §6 come from one program only. *Proposition 5* is new in version 1.1. Two AI readers computed the cycle ratios for its table with two programs that share no code. The second one first derived the graph from Theorem 1 and wrote its program without having seen the first one. The largest ratios found agree for all 23 alphabets, up to rounding, and both programs certify their bounds in whole numbers. The second program is included here. Its values for {1,4} and {1,6} at d = 5 and for {1,2} at d = 21 are exactly those printed in [S, §4]. The means in the last remark of §5 were also computed by two programs, one of them in floating point. A blind AI referee then read version 1.1. The referee rebuilt the proof of Theorem 1(c) for all a < b, the proof of Proposition 5 and the bound for the means, read the second program line by line, reran all its certificates and means, and certified the bounds for b = 12, 24 and 42 with a further program. The unchanged parts were read, but their proofs, except that of Theorem 1(c), were not rebuilt again. The values of [S] and [Ch] were compared only with our reading notes, not with the papers. The referee's corrections of wording, among them the lengths in the paragraph on “long” and the updated bound in §6, have had no second reader.

**Disclosure.** These results were discovered with AI research tools, directed by the author. For the checking see the status.

---

## 1. Definitions

Let 1 ≤ a < b be integers. Words are over {a,b}. |w| is the length of w and D(w) = #b − #a.

**Smooth words.** Let w be a word whose interior runs have lengths a or b and whose two end runs have lengths at most b. Its *derivative* w′ is the word of its run lengths, with two changes at the ends: an end run of length at most a is deleted, and an end run longer than a is written as b, since it can only be a part of a run of length b. The word w is *smooth* if it can be differentiated again and again until the empty word is reached. For {1,2} this is the definition in [DB, §1].

**Expansions and towers.** For a letter c let E_c(x) be the word whose runs have the lengths x₁, x₂, … and alternating letters, the first run having the letter c. A *tower* of d levels over x is a list of words X_{d+1} = x, X_d, …, X₁ with X_j = E_{c_j}(X_{j+1}). Level j writes *row* X_j. The letters c₁, …, c_d are its *initial letters*, and x is its *input*.

**The machine.** Reading the input letter by letter, we may see the tower as a machine. Its state is the list of the d letters that the levels write next, so there are 2^d states. An input letter x makes level d write x copies of its letter and then exchange its letter. The x written letters are the input of level d−1, and so on.

**Cost.** Fix the number r ≤ d of *counted rows*, a sign σ = ±1 and β ≥ 0. The cost of an input x from a state is

  c_β = Σ_{j=1}^{r} (σD(X_j) − β|X_j|).

Costs add up: if x = uv, the cost of x is the cost of u plus the cost of v from the state reached after u.

**The passage test** with the parameters (d, r, σ, β): for each of the 2^d states consider the smooth inputs all of whose nonempty prefixes have positive cost, the *live words*. The test *closes* if there are only finitely many of them.

**The cycle ratio.** Now allow every input over {a,b}, smooth or not. Let ρ_{d,r,σ} be the largest value of σΣ_{j≤r}D(X_j) / Σ_{j≤r}|X_j| over all nonempty inputs that lead from some state back to itself. This is a maximum over the cycles of a finite graph.

*Chvátal's graph.* For {1,2} and one row this is the number of Chvátal [Ch] and Nilsson [N]. A vertex of their graph G_d is a state of d−1 levels together with the next input letter, and their u_d, the largest share of 1s on a cycle, is u_d = (1 + ρ_{d−1,1,σ})/2. Sing [S, §4] describes the graphs for all alphabets.

**The true constant.** Let β_{r,σ} be the infimum of all β for which c_β is bounded above, over all smooth words X_{r+1} and all initial letters. Put β\* = β_{1,+}. Exchanging c₁ exchanges the letters of X₁ and nothing else, so β_{1,−} = β\* as well. By Lemma 1(c) below, β\* is the infimum of all β such that |D(w)| ≤ β|w| + C for all smooth words w, with C independent of w. In other words, β\* is the limsup, as |w| → ∞, of |D(w)|/|w|. *Uniform balance* means β\* = 0.

All statements are worst case over all smooth words. There is no probability in this note.

## 2. Results

Put S_r = 1 + b + b² + … + b^{r−1}.

> **Theorem 1.** Let 1 ≤ a < b, r ≥ 1 and σ = ±1.
>
> - (a) β\*/S_r ≤ β_{r,σ} ≤ β\*.
> - (b) For every number d ≥ r of levels, the passage test closes for every β > β_{r,σ}, and for no β < β_{r,σ} (β ≥ 0).
> - (c) ρ_{d,r,σ} ≥ ρ_{d+1,r,σ} ≥ β_{r,σ} for d ≥ r, and ρ_{d,r,σ} → β_{r,σ} as d → ∞.

> **Corollary 2.** The following are equivalent.
>
> - (i) The smooth words over {a,b} are uniformly balanced.
> - (ii) For one choice of (d, r, σ) the passage test closes for every β > 0. Then this is so for every choice.
> - (iii) For one choice of (r, σ), ρ_{d,r,σ} → 0 as d → ∞. Then this is so for every choice.
> - (iv) For every β > 0 there is an m such that every smooth word x₁…x_m has a prefix, 1 ≤ k ≤ m, with x₁ − x₂ + x₃ − … ± x_k ≤ β(x₁ + … + x_k).

(iv) is the test with one level. For {1,2} and r = 1, (iii) says that u_d → 1/2. So Chvátal's numbers tend to 1/2 if and only if the smooth words are uniformly balanced. His Conjecture 1 would imply u_d → 1/2 [Ch, p. 8], and so both. Uniform balance is conjectured for a + b odd [CH, Remark 1.37]. This fails over {1,b} when 8 divides b [MA]. Over {1,2} it is open.

> **Proposition 3 (the boundary value β = β_{r,σ}).**
>
> - (a) For every d ≥ r there are a state of the d levels and an infinite input, all of whose prefixes are smooth and have cost ≥ 0 at β = β_{r,σ}. So the test with “≥ 0” in place of “> 0” does not close there.
> - (b) If β_{r,σ} is irrational, the test does not close at β = β_{r,σ}.
> - (c) Over {1,2} the test closes at β = 0 for no (d, r, σ), whatever β\* is.
> - (d) Over {2,4} we have β\* = 0, and the test with d = 2, r = 1 closes at β = 0.

So the test can close at a rational boundary value, by (d). If uniform balance holds over {1,2}, then (c) shows that it can also stay open there. For a positive rational boundary value we have no example of either kind.

> **Proposition 4 (the alphabet {1,3}).** Let φ = (1+√5)/2. Over {1,3}, β\* = 1/φ² = (3−√5)/2 = 0.38196…. Moreover β_{r,−} = 1/φ² for every r, but β_{2,+} = 2/(9−√5) = 0.29568….

So over {1,3} the test with two counted rows and β = 0.33 closes for σ = +1 and not for σ = −1. So for several rows the sign belongs to the constant. Over {1,2} we do not know whether β_{r,+} = β_{r,−} for r ≥ 2.

## 3. Proof of Theorem 1

> **Lemma 1.**
>
> - (a) Factors of smooth words are smooth. If w is not empty and w′ exists, then |w′| < |w|.
> - (b) If x is smooth, then E_c(x) is smooth. So all rows of a tower over a smooth word are smooth.
> - (c) Let w be smooth and k ≥ 1. There is a tower of k levels over a smooth word such that w and the bottom row become equal when at most C letters are deleted at each end of both. Here C depends only on b and k.

*Proof.* (a) Let u be a factor of w. The interior runs of u are interior runs of w. An end run of u longer than a is part of a run of w that w′ also writes as b. So u′ exists and is a factor of w′. For the length: |w′| is at most the number of runs. If w has as many runs as letters, all runs have length 1 ≤ a, and the end runs are deleted. So |w′| < |w|. The first claim follows by induction on the length.

(b) The derivative of E_c(x) is x, with an end letter deleted if it is a. This is a factor of x. Use (a).

(c) For k = 1 take E_c(w′) with the right c. It differs from w only in the end runs, by at most b letters at each end. If the claim holds for w′ and k−1 levels, choose the letter of the last level so that the common factor of w′ and the row X₂ is expanded in the same way as in w. A letter that is missing at an end of X₂ costs at most b letters in X₁. ∎

**Deleting O(1) letters.** If at most C letters are deleted or added at the ends of a row X_{r+1} (and the state is adjusted), then the cost c_β changes by a bounded amount, since each letter of X_{r+1} has at most b^r letters below it in each row. So by Lemma 1(c) we may think of any smooth word as a row at any height of a tower.

**Proof of (a).** Every row of a tower over a smooth word is smooth. So for β > β\* the r bounds σD(X_j) ≤ β|X_j| + C add up to β_{r,σ} ≤ β. Conversely let β > β_{r,σ}, and let w be a smooth word. Take X_{r+1} = w′ and choose c_r such that X_r is w or w with its letters exchanged, up to O(1), and σD(X_r) ≥ 0. Now choose c_{r−1}, …, c₁ in this order, such that σD(X_j) ≥ 0 for each j. This is possible, because exchanging c_j exchanges the letters of X_j and leaves the rows above it unchanged. As |X_j| ≤ b^{r−j}|X_r|,

  |D(w)| ≤ Σ_j σD(X_j) + O(1) ≤ βΣ_j|X_j| + O(1) ≤ βS_r|w| + O(1).

So β\* ≤ βS_r. ∎

**Proof of (b).** *If the test closes at β, then β ≥ β_{r,σ}.* This is the passage lemma [DB, Lemma 2]. Let B be the largest cost of a live word, or 0. From a smooth input delete a nonempty prefix of cost ≤ 0, as long as there is one. The rest is smooth, and it is empty or live from the state then reached. So every smooth input has cost at most B. By Lemma 1(c) every smooth word is row r+1 of a tower of d levels, up to O(1) letters. So c_β is bounded above, and β ≥ β_{r,σ}.

*If β > β_{r,σ}, then the test closes.* Suppose that there are infinitely many live words. There are 2^d states, and prefixes of live words are live. So by König's lemma there are a state and an infinite input y, all of whose prefixes are live. Let X_j be the rows over the prefix of length n. They are smooth by Lemma 1(b), and |X_j| ≥ n. Choose β₁ with β_{r,σ} < β₁ < β. Then c_{β₁} ≤ C on all smooth inputs, and so

  0 < c_β = c_{β₁} − (β − β₁)Σ_{j≤r}|X_j| ≤ C − (β − β₁)rn.

This is false for large n. ∎

**Proof of (c).** *Monotone.* An input of d+1 levels that leads from a state back to itself makes level d+1 write a word that leads the lower d levels back to their state. The rows 1, …, r are the same.

*Upper bound.* At β = ρ_{d,r,σ} no cycle has positive cost. A walk in a finite graph becomes a path without repeated vertices when cycles are removed. So the costs of all inputs are bounded above, in particular those of the smooth ones. As in (b), β_{r,σ} ≤ ρ_{d,r,σ}.

*The limit.* Write ρ_d for ρ_{d,r,σ}, and ρ_∞ for the limit. For each d > r take a cycle with the ratio ρ_d and repeat its input for ever. The rows X_{d+1}, X_d, …, X₁ are now infinite. Row r+1 is periodic: it repeats the word v that is written in one turn. The lower r levels return to their state after each v, and v has cost 0 at β = ρ_d. Let the partial cost over the prefixes of v be least after k letters, 0 ≤ k < |v|. Start row r+1 after these k letters. This gives an infinite word y_d and a state s_d of the lower r levels such that *every prefix of y_d has cost ≥ 0 at β = ρ_d*.

*Every factor u of y_d of length n ≤ d − r is smooth.* Row X_{r+1} is an expansion of X_{r+2}, so as in Lemma 1(a) the derivative u′ exists and is a factor of X_{r+2}. In the same way u″ is a factor of X_{r+3}, and so on up to X_{d+1}. These are d − r derivatives. Each is shorter than the one before, unless that one is already empty. So the empty word is reached.

There are finitely many states of the lower r levels and two letters. So there are infinitely many d for which s_d is the same state s and y_d converges to an infinite word y, letter by letter. Let p be a prefix of y. For infinitely many of these d it is a prefix of y_d with |p| ≤ d − r. So p is smooth, and its cost from s at β = ρ_d is ≥ 0. As ρ_d → ρ_∞, its cost at β = ρ_∞ is ≥ 0:

  *from s, all prefixes of y are smooth and have cost ≥ 0 at β = ρ_∞.*  (1)

If β_{r,σ} < ρ_∞, choose β₁ between them. The estimate at the end of (b), with β = ρ_∞, gives 0 ≤ C − (ρ_∞ − β₁)rn for all n, which is false. ∎

**Proof of Corollary 2.** By Theorem 1(a), β\* = 0 if and only if β_{r,σ} = 0, for any (r, σ). So (b) gives (i) ⟺ (ii) and (c) gives (i) ⟺ (iii). For (iv) take d = r = 1. The input x₁x₂… gives a row with D = ±(x₁ − x₂ + x₃ − …) and length x₁ + x₂ + …. From one of the two states the first cost is not positive. From the other one, a word is live if x₁ − x₂ + … ± x_k > β(x₁ + … + x_k) for all its prefixes. The live words are closed under prefixes and there are at most 2^m of length m. So the test closes if and only if for some m no word of length m is live. ∎

## 4. Proof of Propositions 3 and 4

**Proposition 3.** (a) For d = r this is (1), since ρ_∞ = β_{r,σ}. For d > r repeat the proof of (1) with row d+1 in the place of row r+1: for each e > d take a cycle of e levels with the ratio ρ_{e,r,σ}, and start row d+1 where the partial cost of the rows 1, …, r is least. The lower d levels return to their state after each turn, and factors of row d+1 of length at most e − d are smooth. So the limit e → ∞ gives a state of d levels and an infinite input as claimed.

(b) In (a) a cost of a nonempty prefix is D − β_{r,σ}L with integers D and L > 0. If β_{r,σ} is irrational, this is not 0. So it is positive, and all prefixes are live.

(c) Suppose that the test closes at β = 0. Then Σ_jσD(X_j) is bounded above over all towers. As in the proof of Theorem 1(a), with β = 0, it follows that |D(w)| is bounded over all smooth words w. This is false, since already the prefixes of K have unbounded D [RT, Theorem 1].

(d) Let a and b be even and d = 2, r = 1. An input letter x makes level 2 write x copies of one letter c. Level 1 turns them into x runs of length c with alternating letters, and x is even. So D = 0 for each input letter, and at β = 0 no word is live. By Theorem 1(b), β\* = 0. ∎

**Proposition 4.** Words are over {1,3} and smooth, and o(1) tends to 0 as the lengths grow. Write sgn(3) = 1 and sgn(1) = −1, and identify an initial letter c with its sign.

*A formula for D.* Let w = E_{c₁}(x) and x = E_{c₂}(z), with letters numbered from 0. Then

  D(w) = c₁c₂|z| + O(1).  (2)

Proof: All letters are odd, so the i-th run of x begins at a position p ≡ i (mod 2), and Σ(−1)^p over this run is (−1)^i, for both lengths 1 and 3. The run has the sign c₂(−1)^i. So Σ_p(−1)^p sgn(x_p) = Σ_i c₂(−1)^i(−1)^i = c₂|z|. In the same way D(w) = Σ_p c₁(−1)^p x_p. As x_p = 2 + sgn(x_p), this is c₁c₂|z| + O(1).

*Upper bound.* Let L(w) = |E_c(w)|/|w| = Σw_i/|w| = 2 + D(w)/|w|, and let l be the liminf of L(w) as |w| → ∞. Among any four consecutive letters of w there is a 3, so l ≥ 3/2. By Lemma 1(c) we may take w as in (2), up to O(1) letters, with x and z smooth. Then |w|/|z| = L(x)L(z) ≥ l² − o(1), and so |D(w)|/|w| ≤ 1/l² + o(1). Hence l ≥ 2 − 1/l², that is (l − 1)(l² − l − 1) ≥ 0, and l ≥ φ. So |D(w)|/|w| ≤ 1/φ² + o(1), and β\* ≤ 1/φ².

*Alternating initial letters.* Consider towers whose initial letters satisfy c_jc_{j+1} = −1 for all j, or for all j ≥ j₀. Let the input be the single letter 3. Then all rows are smooth, and n_j → ∞ exactly when the number of levels above row j tends to infinity. Put n_j = |X_j| and r_j = n_j/n_{j+1} = L(X_{j+1}). By (2), D(X_{j+1}) = −n_{j+3} + O(1), so r_j = 2 − 1/(r_{j+1}r_{j+2}) + o(1), for j + 1 ≥ j₀. Let the number of levels tend to infinity, and let M be the largest limit of these r_j over levels with n_j → ∞. Then M ≤ 2 − 1/M², that is (M − 1)(M² − M − 1) ≤ 0, so M ≤ φ. All limits are ≥ l ≥ φ. So r_j → φ.  (3)

*Lower bound.* Let c_jc_{j+1} = −1 for all j. By (2) and (3), D(X_j)/|X_j| → −1/φ² for each fixed j. So β\* ≥ 1/φ². For σ = −1 the cost of r rows is (1/φ² − β + o(1))Σ_{j≤r}|X_j|, which is unbounded if β < 1/φ². Hence β_{r,−} ≥ 1/φ² = β\*, and Theorem 1(a) gives equality.

*Two rows, σ = +1.* By Lemma 1(c) we may continue the rows upwards. Put u = n₃/n₂ and t = n₄/n₂. Then u ≤ 1/φ + o(1) and t ≤ 1/φ² + o(1). By (2), D(X₂) = εn₄ + O(1) with ε = c₂c₃, and D(X₁) ≤ n₃ + O(1), and n₁ = 2n₂ + D(X₂). So (D(X₁) + D(X₂))/(n₁ + n₂) ≤ (u + εt)/(3 + εt) + o(1). As u < 1, this increases with u and with εt. So it is at most (1/φ + 1/φ²)/(3 + 1/φ²) = 1/(3 + 1/φ²) = 2/(9−√5), up to o(1). Conversely take c₁c₂ = c₂c₃ = 1 and c_jc_{j+1} = −1 for j ≥ 3. By (3), r_j → φ for j ≥ 2, so u → 1/φ and t → 1/φ², and all inequalities become equalities in the limit. ∎

The upper bound β\* ≤ 1/φ² is contained in the proof of [OF, Theorem 5]. In terms of the letter frequency f = (1 ± D/|w|)/2, Proposition 4 says that no smooth sequence over {1,3}, one-sided or two-sided, has a letter of upper frequency above 1/2 + 1/(3+√5) = √5/(√5+1) = 0.69098….

*What was known.* The sequence x = E_3(E_1(x)) attains this value. Brlek, Jamet and Paquin [BJP] found the value for the lexicographically smallest smooth sequence, and [CH2, Theorem 1.42(iii)] gives it for x. It also follows from (2): up to O(1) letters a prefix w of x is E_3(E_1(z)) with a shorter prefix z of x, so D(w) = −|z| + O(1), and the argument for (3) applies to the prefixes of x and of E_1(x).

*What is added.* Only the upper bound over all smooth sequences is added to this. Together the two bounds answer the last question in Problem 1 of [JMPR], the value of sup F, where F is the set of frequencies of the letter 1. (There 1/2 + 2/(3+√5) is printed. This is more than 3/4 and so too large. Formula (25) there gives our value for the type 1^∞ named there.) The other parts of the problem stay open here: the largest frequency below 1/2, and the fractal structure of F.

## 5. Examples

`check.sh` computes the exact cycle ratios for small d and runs the test, all for one row. The ratios are rounded up. “Closes at β” proves β\* ≤ β. “Open at β” only means that there are live words of the stated length, or more than 400,000 live words; this proves nothing.

| alphabet | ρ, d = 1 | d = 3 | d = 5 | d = 7 | d = 10 | closes at β, d = 1, 2, 3, 4 | longest live word, d = 1, 2, 3, 4 | open at β, d = 1, 2, 3, 4 (length) | β\* |
|---|---:|---:|---:|---:|---:|---|---|---|---|
| {1,2} | 0.33334 | 0.11112 | 0.04348 | 0.04066 | 0.01961 | 0.02 | 241, 158, 112, 74 | – | unknown |
| {2,3} | 0.20000 | 0.04616 | 0.00953 | 0.00330 | 0.00082 | 0.02 | 55, 20, 14, 6 | – | unknown |
| {1,3} | 0.50000 | 0.40000 | 0.38462 | 0.38236 | 0.38203 | 0.385 | 19, 12, 5, 3 | 0.38 (200) | (3−√5)/2 = 0.38196… |
| {1,8} | 0.77778 | 0.21778 | 0.07822 | 0.07460 | 0.07200 | 0.08 | 1385, 582, 127, 18 | 0.07 (200) | at least 0.0700 |
| {2,4} | 0.33334 | 0 | 0 | 0 | 0 | 0 | 5, 0, 0, 0 | – | 0 |

- The threshold is the same for d = 1, 2, 3, 4, as Theorem 1(b) says. In these examples more levels shorten the live words.
- The values of ρ for {1,2} at d = 3, 7, 11 are Chvátal's u₄ = 5/9, u₈ = 64/123 and u₁₂ = 624/1234. The values at d = 5 for {1,2}, {2,3}, {1,4} and {1,6} are those of Sing's table for G₆ [S, §4].
- Over {1,8} we have β\* ≥ 1 − 2·0.464969 > 0.0700, by the explicit sequence of [MA, Theorem 1]. So the test closes for no β ≤ 0.07, at any number of levels.
- Over an alphabet of two even letters β\* = 0, by the proof of Proposition 3(d).

### The alphabets {1,b}, b even

Theorem 1(c) holds for all alphabets. Over {1,b} with b even the cycle ratios can be computed for many levels, since the graph with d levels has only 2^d states.

> **Proposition 5 (computer-assisted).** For b and δ_b as in the table there is a constant C_b such that every smooth word w over {1,b} satisfies
>
>   | |w|_b/|w| − 1/2 | ≤ δ_b + C_b/(2|w|).
>
> So in every smooth sequence over {1,b} all long factors have a share of each letter within δ_b of 1/2, up to an error that tends to 0 with the length.

| b | levels d | δ_b | b | levels d | δ_b |
|---:|---:|---:|---:|---:|---:|
| 2 | 21 | 8.4·10⁻⁴ | 24 | 16 | 0.0180 |
| 4 | 20 | 4.1·10⁻⁴ | 26 | 16 | 4.0·10⁻⁸ |
| 6 | 20 | 3.3·10⁻⁶ | 28 | 16 | 4.9·10⁻⁵ |
| 8 | 20 | 0.0356 | 30 | 16 | 2.3·10⁻⁷ |
| 10 | 20 | 6.5·10⁻⁸ | 32 | 16 | 0.0141 |
| 12 | 16 | 1.4·10⁻⁴ | 34 | 16 | 3.3·10⁻⁸ |
| 14 | 16 | 1.2·10⁻⁶ | 36 | 16 | 5.8·10⁻⁵ |
| 16 | 16 | 0.0245 | 38 | 16 | 2.7·10⁻⁷ |
| 18 | 16 | 5.9·10⁻⁷ | 40 | 16 | 0.0115 |
| 20 | 16 | 2.6·10⁻⁴ | 42 | 16 | 5.5·10⁻⁹ |
| 22 | 20 | 1.8·10⁻⁸ | 44 | 16 | 5.1·10⁻⁵ |
|  |  |  | 46 | 16 | 1.7·10⁻⁷ |

*Proof.* Call the word that the d levels write in row 1 for one input letter, from some state, a *block*. Put 2δ_b = p/q. The program `code/potentials.cpp` finds whole numbers V(s) ≥ 0, one for each state, with

  q·D(t) − p·|t| + V(s) ≤ V(s′)  (4)

for every block t that leads from a state s to a state s′, and checks (4) for all 2^{d+1} blocks in exact arithmetic. (So ρ_{d,1,+} ≤ p/q.) Let M be the largest V(s), and ℓ the length of the longest block.

Every smooth word w is a factor of row 1 of a tower of d levels over some word x, smooth or not. For the end runs of w that w′ deletes have length 1, and those that w′ writes as b have length at most b. So w is a factor of E_c(y), where y is w′ with any one letter added at each end. By induction, w′ lies in row 2 of such a tower, and if x is long enough, not at an end of that row.

So w consists of complete blocks, one after the other, and at most one incomplete block at each end. Add up (4) over the complete ones. This gives D(w) ≤ (p/q)|w| + C_b with C_b = M/q + 2ℓ. Exchanging the letter c₁ in all states exchanges the letters of row 1, so the same holds for −D(w). ∎

**What “long” means.** Our constants C_b are large: about 2.0·10⁴ for b = 2, 5.8·10⁸ for b = 4, 5·10¹¹ for b = 6, 4.6·10¹⁵ for b = 10 and 1.2·10²² for b = 22. The error term C_b/(2|w|) is as small as δ_b only for lengths from C_b/(2δ_b) on. This is about 1.2·10⁷ for b = 2, 7·10¹¹ for b = 4, 7.5·10¹⁶ for b = 6, 3.5·10²² for b = 10 and 3.5·10²⁹ for b = 22. So for b ≥ 6 the values δ_b say nothing about words that can be written down. For example, among the first 3·10⁸ letters of the sequence over {1,22} that starts with 1 and equals its own sequence of run lengths, the share of the letter 1 is 0.50032. This is far outside 1/2 ± δ₂₂, and there is no contradiction.

**Remarks.**

- *The multiples of 8.* If 8 divides b, δ_b cannot tend to 0 as d grows: by [MA, Theorem 1] there is a smooth sequence in which the letter b has a uniform frequency below 1/2. It differs from 1/2 by more than 0.0350 for b = 8, 0.0244 for b = 16, 0.0178 for b = 24 and 0.0140 for b = 32. So for these four b the table is close to the truth. For the b that 8 does not divide we do not know whether β\* = 0.
- *b ≡ 2 mod 4.* For 6 ≤ b ≤ 46 all these values are at most 3.3·10⁻⁶. We have no explanation for the difference between the classes of b, and no rate.
- *The alphabet {1,2}.* The value for b = 2 is Chvátal's u₂₂ = 616904/1231743 [S, §4]. The bound 5·10⁻⁵ of [DB, Theorem C] is better.
- *Typical sequences for b = 8 and b = 24.* Let ν be Dekking's law over {1,b}, the shift-invariant law on the two-sided smooth sequences whose word masses are given in [S, Theorem 3.1]. For every d, the block of height d around place 0 and the position of place 0 in it are uniform on all pairs of a block and a place in it. Almost every sequence x drawn from ν has a frequency f(x) of the letter b, by Birkhoff's theorem. Under ν the mean of |f − 1/2| is at most m_d/2 for every d, where m_d = Σ_t|D(t)| / Σ_t|t|, summed over all 2^{d+1} blocks t of height d. For cut x into its blocks t of height d. Along x, |2f − 1| is at most the limit of Σ|D(t)|/Σ|t|, and this is the mean, along x, of the function |D(t)|/|t| of the block t around a place. Under ν this function has the mean m_d, since a block has probability |t|/Σ|t|. For d = 22 the computation gives a mean of |f − 1/2| of at most 0.0031 for b = 8, and at most 0.0012 for b = 24. So for most sequences the frequency is much closer to 1/2 than in the worst case. This is a mean over sequences. It gives no bound for a single one, and it does not say that ν is ergodic.

## 6. What this means for K

Let κ be the limsup of |#2 − #1|/N over the prefixes of K of length N. All prefixes of K are smooth.

**What the test proves.** If the test over {1,2} closes at β for both signs, then κ ≤ β. The proof of [DB, Theorem B] works for all d, r and β. So κ ≤ max(β_{r,+}, β_{r,−}) ≤ β\*, and by Theorem 1(b) every bound for κ above max(β_{r,+}, β_{r,−}) can be proved by a finite search. Below max(β_{r,+}, β_{r,−}) the test fails for one of the signs. We do not know where this number lies.

**What it does not mean.**

- Nothing new is proved about K. The best bound remains κ ≤ 50·10⁻⁶ [DB]. For all long smooth words a second search gives β\* ≤ 100·10⁻⁶ [DB, Theorem C]. The first search alone gives β\* ≤ 150·10⁻⁶: this is [BD, Lemma 3(b)], stated there for factors of K, but the proof uses only that the words are smooth.
- The test bounds a constant of all smooth words. This may be larger than κ. If K has density 1/2 but β_{r,σ} > 0, then the test with these parameters cannot show it. With several rows the constant β_{r,σ} may be smaller than β\*, by a factor of at most S_r.
- Theorem 1 gives no speed. It bounds neither the size of a search that closes, nor the distance of ρ_{d,r,σ} from β_{r,σ}. A test that has not closed after any given time shows nothing.
- The number of levels does not change the constant. It changes the amount of work.

**Observed cost.** These are observations, not theorems. The table lists the numbers of live words, over all states, found by the program `code/passage.cpp` of [DB], for σ = +1.

| levels, rows | β = 1400·10⁻⁶ | 1000·10⁻⁶ | 700·10⁻⁶ | 500·10⁻⁶ |
|---|---:|---:|---:|---:|
| 16, 8 | 799,669 | 3,830,330 | 26,214,248 | 185,481,563 |
| 18, 9 | – | 2,157,810 | – | 69,375,705 |

All six searches close. In the three pairs, halving β multiplies the number of live words by 33, 48 and 32. We have no theorem that explains this growth, and no reason to extrapolate it.

## 7. Earlier work

The graph method is due to Chvátal [Ch] and was carried further by Nilsson [N]. The passage test is from [DB]. The arguments used here are standard. (b) is König's lemma. (c) is the usual compactness argument for the largest average along a decreasing sequence of shift spaces of finite type, together with the choice of the best starting point on a cycle. We did not find Theorem 1, Corollary 2, or the equivalence of u_d → 1/2 with uniform balance in the literature on the Kolakoski sequence. For {1,2}, [OH] has another sequence of constants δ_m, from the expansions of a single letter, with limsup δ_m = β\* and β\* ≤ (7/3)δ_m for m ≥ 3.

*Bounds over {1,b}.* The method behind Proposition 5 is that of Chvátal and Sing. For alphabets other than {1,2} with a + b odd we found only the two tables of Sing [S, §§3, 4], for a + b ≤ 7. The better values there are 1/2 ± 0.0457 over {1,4} and 1/2 ± 0.0240 over {1,6}, both from the graph G₆, that is d = 5 here. For b ≥ 8 we found no published values. Cassaigne and Henry [CH, Remark 1.37] state as a conjecture that the letters are balanced over all alphabets with a + b odd; for 8 | b this fails over {1,b} [MA]. We searched arXiv, the OEIS and the web, but not MathSciNet or zbMATH. We could not open Rao's web page on bounds for {1,2}, which may contain more.

## References

- [BD] [block-discrepancy](../block-discrepancy/NOTE.md).
- [BJP] S. Brlek, D. Jamet, G. Paquin, *Smooth words on 2-letter alphabets having same parity*, Theoret. Comput. Sci. 393 (2008), 166–181 (cited from [CH2] and [JMPR]).
- [CH] J. Cassaigne, R. Henry, *The complexity of smooth words over binary alphabets*, arXiv:2603.10733 (preprint).
- [CH2] J. Cassaigne, R. Henry, *Smooth sequences over two letters of same parity*, arXiv:2611.38850v2 (preprint).
- [Ch] V. Chvátal, *Notes on the Kolakoski sequence*, DIMACS Technical Report 93-84 (1993).
- [DB] [density-bound](../density-bound/NOTE.md).
- [JMPR] D. Jamet, I. Marcovici, L. Poirier, T. de la Rue, *Frequency of patterns in smooth sequences over the alphabet {1,3}*, arXiv:2604.11387v3 (preprint); short version: arXiv:2606.13846.
- [MA] [mixed-alphabets](../../relatives/mixed-alphabets/NOTE.md).
- [N] J. Nilsson, *Letter frequencies in the Kolakoski sequence*, Acta Phys. Polon. A 126 (2014), 549–552.
- [OF] [odd-fine-structure](../../relatives/odd-fine-structure/NOTE.md).
- [OH] [one-height](../../structure/one-height/NOTE.md).
- [RT] [range-theorem](../../discrepancy/range-theorem/NOTE.md).
- [S] B. Sing, *More Kolakoski sequences*, arXiv:1009.4061.
