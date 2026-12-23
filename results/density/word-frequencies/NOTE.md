# Explicit bounds for the frequency of every word of length up to 38 in the Kolakoski sequence

**Author:** Johnny Paglino

**Abstract.** Let K = 1221121221… be the Kolakoski sequence, the sequence over {1,2} that starts with 1 and equals its own sequence of run lengths. It is not known whether any word has a frequency in K. Dekking gave the value μ(w) that the frequency of a word w should have. We bound the lower and the upper frequency of w in K for every word of length at most 38. Words that are not smooth do not occur. For each of the 13,610 smooth words both frequencies lie in an explicit interval around μ(w). The relative distance from μ(w) is at most 0.16 % up to length 6, 0.9 % up to length 10, 3.5 % up to length 16, 8 % up to length 25 and 16 % up to length 38. The same intervals, slightly wider, hold in every long smooth word. So every smooth word of length at most 38 occurs in every long enough smooth word, with at least 84 % of the expected frequency. And if a place is chosen uniformly among the first N letters of K, then a window of at most 25 letters gives the parity of its place with probability at most 0.535 in the limit, little better than a coin. Up to length 6 the bounds for the frequencies follow by hand from two earlier computer-assisted bounds for the letters. The longer words need 30 exhaustive computer searches, and 44 more for the better constants in K.

**Status.** Computer-assisted. Theorems 2 and 3 are proved by hand, Theorem 2 from two public computer-assisted bounds for the letters. Theorem 1 and Corollaries 1 and 2 use the searches of §6. A blind AI reader checked all proofs of a first version, which ended at length 25, line by line, and then, in a second reading, the lengths 26 to 38 and Corollary 2. The reader found no gap; the small repairs asked for are applied. The searches form two lists, of 74 searches each. The figures above come from the longer one. Its 30 searches with one row were all repeated in full by a separately implemented program, with equal totals, and these 30 alone give every figure of the abstract, for K as for all long smooth words. The other 44 improve the constants for K. They were run in full by one program only; five of them have been repeated so far, with equal totals. The shorter list has weaker constants (25 % up to length 25, 51 % up to length 38). All its 74 searches were rerun by the reader with a program of their own, and also by a further separately implemented program (§10), always with equal totals.

**Disclosure.** These results were discovered with AI research tools, directed by the author. For the checking see the status and §10.

---

## 1. Results

**Definitions.** For a word w over {1,2} without three equal consecutive letters, w′ is the word of its run lengths, with the first and the last letter deleted if they are 1. (A letter 1 in w′ is a run of length 1; an end run of length 1 may be cut off, so it is not counted.) A word is *smooth* if it can be differentiated in this way down to the empty word ε. For example, 1121221 has the run lengths 2, 1, 1, 2, 1, so its derivative is 2112. The run lengths of this word are 1, 2, 1, so the second derivative is 2, and the third is ε. The *complement* Cw exchanges 1 and 2. For a word w other than a letter, the *depth* k(w) is the least k for which the k-th derivative w^{(k)} is ε, 1 or 2; letters have depth 0. (So 1121221 has depth 2.) Put

  μ(w) = 3^{−k} if w^{(k)} = ε, and μ(w) = ½·3^{−k} if w^{(k)} is a letter (k = k(w)).

This is the mass of w under Dekking's law [De1, De2]. Here μ(w) is only a number; nothing below is sampled from that law.

#_T(w) is the number of occurrences of w in the word T, overlaps allowed, and |T| is the length. *Frequency in a word T* means #_T(w)/|T|: every position of T counts once. *Lower and upper frequency in K* are the liminf and limsup, as N → ∞, of #_{K(0,N]}(w)/N, where K(0,N] is the word of the first N letters: every position up to N counts once.

> **Theorem 1 (computer-assisted).** Let w be a word of length n ≤ 38 over {1,2}. If w is not smooth, it occurs neither in K nor in any smooth word. If w is smooth, then, with the distances e_K(n) and e(n) of the table below,
>
> - μ(w) − e_K(n) ≤ lower frequency of w in K ≤ upper frequency of w in K ≤ μ(w) + e_K(n);
> - |#_T(w)/|T| − μ(w)| ≤ e(n) + C/|T| for every smooth word T, with a constant C that does not depend on T.
>
> The same holds with the relative distances of the table, multiplied by μ(w). The intervals of each single word are in `expected/classes_d24.txt`.

The number e(n) is the largest distance over all smooth words of length n, so for most words the interval is shorter. The values μ(w) for these lengths are 1/2, 1/3, 1/6, 1/9, …, 1/729, 1/1458 (686 ppm); 1 ppm = 10⁻⁶. The last two columns give the relative distances from the shorter list of searches alone, which was run in full by separately implemented programs (§10). For a range of lengths the table gives the largest value. All figures are rounded up.

<!-- table:begin -->
| lengths | smooth words | depth | K: distance, ppm | K: relative | every long smooth word: distance, ppm | relative | with the short list: K, relative | every, relative |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 2 | ≤ 0 | 25.0 | 0.01 % | 75.0 | 0.02 % | 0.01 % | 0.02 % |
| 2 | 4 | ≤ 1 | 30.6 | 0.02 % | 75.0 | 0.05 % | 0.02 % | 0.05 % |
| 3 | 6 | ≤ 1 | 36.2 | 0.03 % | 75.0 | 0.05 % | 0.03 % | 0.05 % |
| 4 to 5 | 24 | ≤ 2 | 101.9 | 0.14 % | 155.6 | 0.16 % | 0.14 % | 0.16 % |
| 6 | 18 | ≤ 2 | 76.9 | 0.14 % | 86.2 | 0.16 % | 0.14 % | 0.16 % |
| 7 to 10 | 152 | ≤ 3 | 108.6 | 0.59 % | 174.3 | 0.87 % | 1.49 % | 2.43 % |
| 11 to 16 | 612 | ≤ 4 | 128.1 | 2.08 % | 212.5 | 3.45 % | 6.34 % | 10.70 % |
| 17 to 25 | 2,546 | ≤ 5 | 158.3 | 6.70 % | 212.5 | 7.93 % | 20.40 % | 24.45 % |
| 26 to 38 | 10,246 | ≤ 6 | 158.3 | 14.72 % | 185.9 | 15.96 % | 45.85 % | 50.45 % |
<!-- table:end -->

The distances are not monotone in the length because they depend on the depth, and long words lie at larger depth, where μ(w) is smaller. All words of lengths 26 to 38 have depth 5 or 6. For these depths only the searches valid for every smooth word were run, so the better constants for K enter there only through the higher derivatives, of depth at most 4.

> **Corollary 1 (computer-assisted).** Every smooth word w of length at most 38 occurs in every sufficiently long smooth word. Its frequency in a smooth word T is at least 0.84·μ(w) − C/|T|, and its lower frequency in K is at least 0.85·μ(w).

Up to length 25 both constants can be replaced by 0.92. The shorter list alone gives 0.49 and 0.54, and up to length 25 it gives 0.75 and 0.79. That every two-sided smooth sequence contains all smooth words of length at most 26 was found earlier by an avoidance scan, stated in [Z, Appendix B] as computational and not certified. New here are the certified form, the positive frequency and the lengths 27 to 38.

The next consequence concerns the *place* i of an occurrence, the number of its first letter, counted from 1 in K or from the start of a smooth word V.

> **Corollary 2 (computer-assisted).** (a) Let w be a smooth word of depth at most 5; this includes all smooth words of length at most 25. The numbers of occurrences of w at odd and at even places of K(0,N] differ by at most 0.00036·N + O(log N). In every smooth word V they differ by at most 0.00049·|V| + O(1).
>
> (b) Let 1 ≤ n ≤ 25. Choose i uniformly from 1, …, N, every place once, and look only at the n letters of K that begin at i. Whatever rule is used, it gives the parity of i with probability at most ½ + ε_K(n) + o(1), as N → ∞. In every long smooth word V the same holds for a uniform place of V, with ε(n) and an error C/|V|.

The bounds for ε_K(n) and ε(n), rounded up:

<!-- parity:begin -->
| window length n | K | every long smooth word | with the short list: K | every |
|---:|---:|---:|---:|---:|
| 4 | 0.0012 | 0.0018 | 0.0032 | 0.0051 |
| 6 | 0.0022 | 0.0035 | 0.0066 | 0.0113 |
| 8 | 0.0044 | 0.0073 | 0.0136 | 0.0228 |
| 10 | 0.0064 | 0.0106 | 0.0196 | 0.0330 |
| 12 | 0.0109 | 0.0136 | 0.0336 | 0.0422 |
| 16 | 0.0189 | 0.0189 | 0.0575 | 0.0575 |
| 20 | 0.0258 | 0.0258 | 0.0810 | 0.0810 |
| 25 | 0.0346 | 0.0346 | 0.1099 | 0.1099 |
<!-- parity:end -->

From n = 15 on the two columns agree, because only searches valid for every smooth word are used.

K is morphic if and only if, for some h, every word of length h occurs in K at places of one parity only [PL, Theorem A]. Corollary 2 says that windows of up to 25 letters determine very little about the parity of their place; it does not decide whether K is morphic.

> **Theorem 2 (by hand, from the inputs (I1), (I2) of §2).** Let w be a smooth word whose second derivative w″ is empty or a letter. This includes all smooth words of length at most 6. Let b = 1/20000. The frequency of w in every long smooth word, and the lower and upper frequency in K, differ from μ(w) by at most the following numbers (ppm, rounded up; + C/|T| in a word T).
>
> | derivatives | words, up to complement and reversal | μ(w) | K | every long smooth word |
> |---|---|---|---:|---:|
> | w is a letter | 1 | 1/2 | 25 | 75 |
> | w′ = ε | 12 | 1/3 | 5.6 | 16.7 |
> | w′ = 2 | 11, 112, 1221 | 1/6 | 30.6 | 75 |
> | w′ = 1 | 121 | 1/6 | 36.2 | 75 |
> | w″ = ε | 1121, 12112 | 1/9 | 101.9 | 155.6 |
> | w″ = 2 | 1122, 1212, 11212, 11221, 112122, 112212, 121221, 122112, 1121221, 1211221, 12112212, 12212112 | 1/18 | 76.9 | 80.6 |
> | w″ = 1 | 11211, 112112, 121121, 1221221 | 1/18 | 38.0 | 86.2 |

Theorem 3 in §5 describes how many independent quantities decide these frequencies at a given depth. It is by hand and needs no input.

**What is not claimed.** We do not show that any word has a frequency in K. The bounds do not become sharper with the length (§8). Nothing is said about words of length 39 or more.

**Averages.** There is no probability in the statements, except for the uniform place in Corollary 2(b), which is the same count. In a smooth word T every position counts once, and the bounds hold for every T (worst case). In K the positions 1, …, N count once each. One change of law occurs in the proofs of Theorems 1 and 2: frequencies in the derivative T′ count each *run* of T once, not each position. The factor |T′|/|T| = 2/(3+δ_{T′}) in (3) accounts for it. The companion words T̃ (§4) and T° (§5) are not samples either: their counts and lengths are compared with those of T, for each T. The proof of Corollary 2 goes the other way, from the places of K(0,N] to those of the next row K(0,P(N)], which is about 3/2 times as long.

## 2. Notation and inputs

T, U, X denote finite words over {1,2}. Δ(T) = #2 − #1 in T, δ_T = Δ(T)/|T|. O(1) is a quantity bounded by a constant that depends only on the depth or on the number of levels, not on the words. We use b = 1/20000.

**Rows.** For c ∈ {1,2} let E_c(X) be the word whose runs have the lengths X₁, X₂, … and alternating letters, the first run having letter c. Then |E_c(X)| = ½(3|X| + Δ(X)). A *tower* of d levels over X is the list of words R_{d+1} = X, R_d = E_{x_d}(X), …, R₁ = E_{x_1}(R₂). We say that level j reads R_{j+1} and writes *row j*, and call x_d, …, x_1 the *initial phases*. Row 1 is the bottom row.

**Lemma 1.** (a) Every factor of a smooth word is smooth, and every factor of K is smooth. (b) If X is smooth, all rows of every tower over X are smooth. (c) If T is smooth, then T is the bottom row of a tower of d levels over its d-th derivative, up to O(1) letters at the two ends.

*Proof.* (a) is [DB, Lemma 1]. (b) E_c(X) has no three equal consecutive letters, and its derivative is X with end letters 1 deleted, a factor of X. (c) T is E_c(T′), for a suitable c, with at most one letter added at each end. Iterate: letters missing at an end of one row are at most doubled in the next one, and at most one is added. ∎

By (a), a word that is not smooth occurs neither in K nor in a smooth word. This is the first claim of Theorem 1.

**The two inputs.** Both are computer-assisted results on the letters.

- **(I1)** [DB, Theorem B] |Δ(K(0,N])| ≤ bN + O(log N).
- **(I2)** [DB, Theorem A and Lemma 2] For every smooth word X, every tower of 28 levels over X and both signs σ = ±1: σ Σ_{j=1}^{15} Δ(R_j) ≤ b Σ_{j=1}^{15} |R_j| + 3600.

**Lemma 2 (after [BD, Lemmas 1 to 3]).** For every smooth word T

  |Δ(T)| + (1−b)|Δ(T′)| ≤ 3b|T| + O(1).  (1)

In particular |δ_T| ≤ 3b + O(1/|T|). Moreover Δ(E_c(CX)) = −Δ(E_c(X)) + O(1) for every word X, with an error at most 3.

*Proof.* [BD] states this for intervals of K. The proof uses only that they are smooth. We repeat it for smooth words. *Complement.* The i-th runs of E_c(CX) and E_c(X) have the same letter, and their lengths add up to 3. So the sum of the two Δ is 3 times an alternating sum of signs. Also E_{c̄}(X) = C E_c(X) changes the sign of Δ exactly.

Now let T be smooth and long, take the tower of 28 levels given by Lemma 1(c), and put D_j = Δ(R_j), L_j = |R_j|. Rows 1 and 2 are T and T′ up to O(1). Changing the initial phase of level 1 changes the sign of D₁ and nothing else. Changing that of level 2 replaces R₂ by its complement and R₁ by E(CR₂), so that |D₁| changes by at most 3 and L₁ becomes 3L₂ − L₁ = L₁ − D₂. The rows above stay. With the two phases chosen so that D₁ and D₂ get the sign σ of Σ_{j≥3}D_j, (I2) gives

  |D₁| + |D₂| ≤ b(Σ_{j=1}^{15} L_j + |D₂|) + O(1).

A word without 111 has a 2 among any three consecutive letters, so L_{j+1} ≤ ¾L_j + O(1), ΣL_j ≤ 4L₁ + O(1) and therefore |Δ(T)| ≤ 4b|T| + O(1), for every smooth T. Applied to the rows R₂, R₃, …, this gives L_{j+1} = 2L_j/(3+δ_{R_{j+1}}) + O(1) ≤ 2L_j/(3−4b) + O(1). Since Σ_{i=0}^{14} (2/(3−4b))^i = 2.9935… < 3, we get ΣL_j ≤ 3L₁ + O(1), which is (1). ∎

## 3. From a word to its derivative

For a word u and a word V, number the letters of V from 0 and let Z_V(u) = Σ(−1)^i, the sum over all i at which an occurrence of u in V begins. (For u = ε all i with 0 ≤ i < |V| are counted, and #_V(ε) = |V|.)

**Lemma 3.** Let T be smooth and w a smooth word that is not a letter, w ≠ ε. Then

  #_T(w) + #_T(Cw) = #_{T′}(w′) + O(1),  #_T(w) − #_T(Cw) = ±Z_{T′}(w′) + O(1).  (2)

The sign depends on w and on the first run of T (its letter and its length), and the errors are at most 2.

*Proof.* Let R be the sequence of all run lengths of T; T′ is R without end letters 1. Let w have the run lengths ρ₀, …, ρ_m. If m ≥ 1, an occurrence of w or Cw is determined by the run i of T that contains its first run, and the condition is R_i ≥ ρ₀, R_{i+l} = ρ_l for 0 < l < m, R_{i+m} ≥ ρ_m. If m = 0, then w is 11 or 22 and the condition is R_i = 2. The condition “≥ 1” is empty, and “≥ 2” means “= 2”. So the condition says that w′ occurs in R at i, if ρ₀ = 2, or at i+1, if ρ₀ = 1. Conversely an occurrence of w′ gives one of w or Cw, unless it lies at an end of R and a neighbouring run is missing. Passing from R to T′ also loses occurrences only at an end of R. In both cases it is the one occurrence that begins with the first letter of R, or the one that ends with the last. So at each end the two sides of (2) differ by at most 1. For w′ = ε the occurrences of w and Cw are the pairs of neighbouring runs of T, and (2) is clear. The letter of run i alternates with i, and it decides between w and Cw. ∎

**The recursion.** Let f_T(w) = #_T(w)/|T| and a_T(w) = (#_T(w) − #_T(Cw))/|T|. From |T| = ½(3|T′| + Δ(T′)) + O(1) and (2),

  f_T(w) = ½[ 2/(3+δ_{T′}) · f_{T′}(w′) + a_T(w) ] + O(1/|T|),  f_{T′}(ε) = 1.  (3)

With δ = 0 and a = 0 this is Dekking's rule μ(w) = ⅓μ(w′). So f_T(w) is close to μ(w) as soon as (i) the *mirror imbalance* a_T(w) is small, (ii) the letters are balanced in T′ and (iii) f_{T′}(w′) is close to μ(w′). Small a_T(w) alone is not enough. If |a_T(w)| ≤ p, |δ_{T′}| ≤ β and lo ≤ f_{T′}(w′) ≤ hi, up to o(1), then

  ½( 2·lo/(3+β) − p ) ≤ f_T(w) ≤ ½( 2·hi/(3−β) + p ), up to o(1).  (4)

If T is a prefix of K, then T′ is a prefix of K up to one letter at each end. So (4) can be iterated inside K with β = b, by (I1), and inside the smooth words with β = 3b, by (1).

## 4. Proof of Theorem 2

Let T be smooth, V = T′, U = V′, and let T̃ = E_x(E_y(CU)). By Lemma 1 the word T̃ is smooth, and by Lemma 2 |Δ(T̃)| does not depend on x, y up to O(1).

**Lemma 4.** Let w be smooth and w″ ∈ {ε,1,2}, w not a letter. Up to O(1), #_T(w) − #_T(Cw) is

- 0 if w′ = ε, and ±Δ(T) if w′ is a letter;
- ±Δ(T) if k(w) = 2 and w″ = 1; ±Δ(T̃) if k(w) = 2 and w″ = 2; ±Δ(T) ± Δ(T̃) if k(w) = 2 and w″ = ε.

*Proof.* By (2) we need Z_V(w′). First, Z_V(ε) = Σ(−1)^i ∈ {0,1}. Next, Z_V(1) + Z_V(2) = Z_V(ε), and Δ(T) = ±(Z_V(1) + 2Z_V(2)) + O(1), because the runs of T have alternating letters. So Z_V(2) = ±Δ(T) + O(1) and Z_V(1) = −Z_V(2) + O(1). This is the first line.

For the second, let N₁(r) and N₂(r) be the numbers of 1s and 2s among the letters of U before its letter r, and

  S_{a,ε} = Σ (−1)^{N₁(r)}, over all r with U_r = a and r ≡ ε (mod 2).

The run r of V begins, up to a constant shift, at the position r + N₂(r) = 2r − N₁(r) ≡ N₁(r) (mod 2), and its letter is given by the parity of r. An occurrence of w′ in V belongs to a letter r of U with U_r = a if w″ = a is a letter, or to a boundary between r and r+1 if w″ = ε. Its position relative to the run is constant, and w′ fixes the parity ε of r. Hence Z_V(w′) = ±S_{a,ε} + O(1) if w″ = a. If w″ = ε, then Z_V(w′) = ±Σ_{r≡ε}(−1)^{N₁(r+1)} + O(1) = ±(S_{2,ε} − S_{1,ε}) + O(1).

It remains to compute S_{a,ε}. In Z_V(2) a run 22 of V contributes two opposite signs, and a run consisting of a single 2 contributes ±(−1)^{N₁(r)}. The runs of 2s are those with r ≡ ε for one ε. So Δ(T) = ±Z_V(2) + O(1) = ±S_{1,ε} + O(1) for this ε. The same holds for the other one, since S_{1,0} + S_{1,1} ∈ {0,1}: the signs of consecutive 1s of U alternate. Now apply this to CU in place of U. Its 1s are the 2s of U, and the number of them before r is r − N₁(r). So Δ(T̃) = ±S_{2,ε} + O(1), for both ε. ∎

**The size of Δ(T̃).** Choose y so that Δ(E_y(CU)) = −|Δ(V)| + O(1), which is possible by Lemma 2. Then |T̃| = ½(3|E_y(CU)| − |Δ(V)|) + O(1), with |E_y(CU)| = 3|U| − |V| + O(1) = |V|(3−δ_U)/(3+δ_U) + O(1). With A = (3−δ_U)/(3+δ_U) ≤ (1+b)/(1−b) (the case A < 1 is easier) this gives

  |T̃|/|T| = (3A − |δ_V|)/(3+δ_V) ≤ (3A − |δ_V|)/(3 − |δ_V|) ≤ (A − b)/(1 − b) ≤ 1 + 3b, up to o(1).

So (1), applied to T and to T̃, gives, up to O(1/|T|),

  |δ_T| ≤ 3b − κ|δ_V|, |Δ(T̃)|/|T| ≤ 3b(1+3b) − κ|δ_V|, κ = (1−b)|V|/|T| = 2(1−b)/(3+δ_V) > 0.66.  (5)

**The closed forms.** Let m_a(δ) = 1, (1−δ)/2, (1+δ)/2 for a = ε, 1, 2. By (3) and Lemma 4, up to o(1),

  k = 1: f_T(w) = ½[ 2m_{w′}(δ_V)/(3+δ_V) + a_T(w) ],
  k = 2: f_T(w) = ½[ ( 2m_{w″}(δ_U)/(3+δ_U) + a_V(w′) )/(3+δ_V) + a_T(w) ], a_V(w′) = 0 if w″ = ε and ±δ_V otherwise.  (6)

*Every long smooth word.* Here |δ_V|, |δ_U| ≤ β = 3b, and (5) holds. The derivative of the first term in the square bracket with respect to δ_V is at most 0.45 in absolute value. For w′ ≠ ε the bound for |a_T(w)| falls at least at the rate κ > 0.66. So the largest distance is attained at δ_V = 0, and at an end of the range of δ_U.

*K.* Prefixes T of K have |δ_T|, |δ_V|, |δ_U| ≤ b + o(1) by (I1), since V and U are prefixes of K up to O(1) letters. T̃ is not a factor of K in general, and for it (5) is used. If Δ(T̃) occurs, the same argument gives δ_V = 0; otherwise the largest value is at the ends of the ranges.

With β = b for K and β = 3b for all smooth words, and τ = ½·3b(1+3b), the largest distances are

| | K (β = b) | every long smooth word (β = 3b) |
|---|---|---|
| letter | β/2 | β/2 |
| w′ = ε | β/(3(3−β)) | β/(3(3−β)) |
| w′ = 2 | β/(3(3−β)) + β/2 | β/2 |
| w′ = 1 | 2β/(3(3−β)) + β/2 | β/2 |
| w″ = ε | β/(9(3−β)) + β/2 + τ | β/(9(3−β)) + β/2 + τ |
| w″ = 2 | β/(9(3−β)) + τ | β/(9(3−β)) + τ |
| w″ = 1 | ½[((1+b)/(3−b) + b)/(3−b) − 1/9] + β/2 | 2β/(9(3−β)) + β/2 |

These are the numbers in Theorem 2. That the 54 smooth words of length at most 6 have depth at most 2 is a finite check. With 10 words of length 7 and 4 of length 8 they are all words of depth at most 2, and the table in §1 lists them up to complement and reversal. ∎

## 5. Structure at every depth

**Lemma 5 (a word is one class of letters).** Let X be a word and k ≥ 1, and let T be the bottom row of a tower of k levels over X. For a letter q of X let c_j(q) be the letter that level j writes next when the expansion of q begins. For every smooth word w of depth k there is a vector c(w) = (c_k, …, c_1) such that for all X and all initial phases

  #_T(w) = #{ q : X_q = w^{(k)}, (c_k(q), …, c_1(q)) = c(w) } + O(1),

where the condition on X_q is dropped if w^{(k)} = ε. Cw has the same vector with c_1 exchanged.

*Proof.* Let v = w^{(j)}, u = v′, and suppose that the occurrences of u in row j+1 correspond, up to O(1) exceptions, to the letters q of a class as described, and that they begin exactly o letters before the image of q in that row, with a constant 0 ≤ o ≤ |u|. For j+1 = k+1 this holds with o = 0. (For u = ε we say that ε occurs just before q.) By the proof of Lemma 3 an occurrence of v or Cv is an occurrence of u, and its first run is the run of row j whose number is that of the first letter of u, or one less if v begins with a run of length 1. The run that begins with the image of q has the letter c_j(q). So the letter of the first run of v is c_j(q) or the other one, by the parity of a constant, and the condition for v is one value of c_j. The occurrence of v begins before the image of q by the sum of the first o letters of u, plus 1 if v begins with a run of length 1. This is again a constant, and it is at most |v|. The exceptions at each level are at most two. ∎

So words with the same w^{(k)} and the same vector have equal counts up to O(1). There are 3·2^k such *classes* at depth k. For a letter a and phases c_k, …, c_2 let

  Z(a; c_k, …, c_2) = Σ (−1)^{c_1(q)}, over all q with X_q = a and these phases at the levels k, …, 2.

These are 2^k signed sums. By Lemma 5, #_T(w) − #_T(Cw) is, up to sign and O(1), one of them if w^{(k)} is a letter, and Z(1;c) + Z(2;c) if w^{(k)} = ε.

> **Theorem 3.** (a) *Relations.* The linear combinations of the 2^k sums Z(a; c_k, …, c_2) that are bounded, uniformly over all words X over {1,2} and all initial phases, form a space of dimension exactly 2^{k−1}. So 2^{k−1} independent sums decide the mirror imbalance of all words of depth k.
>
> (b) *Normalisation.* Change one of the initial phases x_1, x_2, x_3 of a tower (x_j with j ≤ k). The vector of the sums Z goes over into a signed rearrangement of itself, exactly:
> x_1: every Z changes its sign;
> x_2: Z(a; c_k, …, c_2) becomes Z(a; c_k, …, c̄_2);
> x_3: Z(a; c_k, …, c_2) becomes (−1)^{c_2+x_2} Z(a; c_k, …, c̄_3, c_2).

In (a) all words X are allowed. If only smooth words X are allowed, there could be more relations. For k = 1 the relation is Z(1) + Z(2) = O(1), for k = 2 the relations are those in the proof of Lemma 4.

*Proof of (a).* The letters x = 1, 2 act on the set {1,2}^k of states s = (c_k, …, c_1) by permutations g_x: s·x is the state after the expansion of x. Level k writes x copies of c_k and then changes its letter, so g_x(c, u) = (c̄, g_c^x(u)) with u = (c_{k−1}, …, c_1).

*The group generated by g_1, g_2 is transitive on {1,2}^k* [Sh, Theorem 2.3]. This is clear for k = 1. In general, “g_2, then g_1^{−1}” maps (1,u) to (1, g_1(u)), and “g_1, then g_1” maps it to (1, g_2g_1(u)). So the elements that fix the first digit 1 act on the rest as the whole group of k−1 levels, which is transitive by induction, and g_1 exchanges the two first digits. Since the group is finite, inverses are powers, and from every state every other one is reached by some word X.

A combination of the sums Z has the form Σ_q F(X_q, s_q), where s_q is the state before q, and F(a, Js) = −F(a, s) for the map J that exchanges c_1. These odd F form a space of dimension 2^k. Suppose that the sum is bounded over all words and all initial states. Then it is 0 along every closed walk, since the walk can be repeated. So h(s) = the sum along any walk from a fixed state to s is well defined, and F(a,s) = h(s·a) − h(s). J commutes with g_1 and g_2, because c_1 influences no other level. So we may replace h by its odd part ½(h − h∘J). Conversely, every odd h gives an odd F with bounded sums. The odd h form a space of dimension 2^{k−1}. If F = 0, then h is constant by transitivity, and a constant odd function is 0. So the bounded combinations have dimension 2^{k−1}, and 2^k − 2^{k−1} = 2^{k−1} sums remain. ∎

*Proof of (b).* Let I_j(q) be the number of letters of row j+1 before the image of q. Then c_j(q) ≡ x_j + I_j(q) modulo 2 (exchanging the letters 1, 2 is adding 1). For j < k, I_j(q) is the sum of the letters of row j+2 before the image of q. So c_j depends on x_j and on the x_i with i ≥ j+2 only. Changing x_1 changes c_1 only. Changing x_2 changes c_2 only. Changing x_3 changes c_3, leaves c_2, and replaces row 3 by its complement. The sum I_1 of the letters y of row 3 before q becomes the sum of 3 − y, which is 3I_2 − I_1 ≡ I_1 + I_2. So c_1 changes by I_2 ≡ c_2 + x_2. ∎

For x_4 and higher phases there is no such rearrangement in general (examples at k = 4, 5 in `check.sh`).

**The change of length.** Let T° be the bottom row after changes of x_1, x_2, x_3, with X smooth. Then |T°| ≤ 1.0003|T| + O(1). Indeed row 3 of the new tower is R₃ or CR₃. The rows R₂ of the two towers have lengths ½(3|R₃| ± Δ(R₃)), with quotient at most (1+b)/(1−b) by (1), and the same quotient appears once more for the bottom rows. ((1+b)/(1−b))² < 1.0003. If the word is also reversed, even several times in between, row 3 is still R₃ or CR₃, possibly reversed, up to O(1). So the factor appears only once.

## 6. Searches for class counts

**Lemma 6 (passage lemma for a class count).** Let w be a word of depth k, σ = ±1, p > 0, and let 1 ≤ r ≤ d − k + 1. For a tower of d levels over a word X let the *cost* be

  Σ_{j=1}^{r} ( σ·A_j − p|R_j| ),

where A_j is the number of letters of row j+k in the class of w minus the number of those in the class of Cw, for the levels j+k−1, …, j. (If w^{(k)} = ε, the letter after the boundary is counted.) For each of the 2^d states consider the smooth words X all of whose nonempty prefixes have positive cost, the *live words*. If there are only finitely many of them, and B is their largest cost (B = 0 if there are none), then the cost is at most B for every smooth word X and every state.

*Proof.* The cost is additive: a prefix of X leads to a new state, and the rest is counted from there. Delete from X nonempty prefixes of cost ≤ 0 as long as there are any. What remains is a factor of X, so it is smooth, and it is live from the state then reached, or empty. This is [DB, Lemma 2]; it uses nothing else about the cost. ∎

By Lemma 5, A_j = #_{R_j}(w) − #_{R_j}(Cw) + O(1).

**One row (r = 1): every smooth word.** If the search closes with σ = +1, then |#_T(w) − #_T(Cw)| ≤ p|T| + O(1) for every smooth word T. By Lemma 1(c) T is the bottom row of a tower over its d-th derivative; the other sign follows by changing x_1. The same bound holds for the reversed word, because the reverse of a smooth word is smooth. By Theorem 3(b) it holds with 1.0003·p for every word whose class arises by changing c_1, c_2, c_3. Hence one search serves a whole *orbit* of classes under these three changes and reversal.

**Several rows (r > 1): K.** If the searches close for both signs, then |#(w) − #(Cw)| ≤ pN + O(log N) in K(0,N].

*Proof* (as [DB, Theorem B]). Let P(n) = K₁ + … + K_n, F(n) = σ(#_{K(0,n]}(w) − #_{K(0,n]}(Cw)) − pn and a ≥ 2. The tower of d levels over X = K(a, P(a)], started in the state that K itself has there, has the rows R_j = K(P^{d−j+1}(a), P^{d−j+2}(a)] for j = d, …, 1, because K is its own sequence of run lengths. The rows r, …, 1 fill the interval from P^{d−r+1}(a) to P^{d+1}(a) without gaps. So Lemma 6 gives F(P^{d+1}(a)) ≤ F(P^{d−r+1}(a)) + O(1). For N ≥ 3 let a be the largest number with P^{d+1}(a) ≤ N; then N − P^{d+1}(a) < 2^{d+1}, since P(n+1) − P(n) ≤ 2. (For a = 1 there is nothing to show, as P(1) = 1.) So F(N) ≤ F(M) + O(1) with M = P^{d−r+1}(a), and M − 2 ≤ (¾)^r(N − 2), since P(n) ≥ n + ⌊n/3⌋. After O(log N) steps the argument is at most 2. ∎

Reversing a tower gives a tower over the reversed word, row by row. So here too the bound holds for the reversed word. The phases x_2, x_3 may not be changed, since they also change the lower rows in the sum. So one needs one pair of searches for each class up to complement and reversal.

**The test is complete.** *For one row and exact lengths, the search closes at every p above the best possible constant p\*, at every number d ≥ k of levels.* Here p\* is the infimum of all p with #_T(w) − #_T(Cw) ≤ p|T| + O(1) for all smooth T. Proof: otherwise, by König's lemma, some infinite word with smooth prefixes X_n has positive cost at each prefix; the bottom rows T_n have lengths tending to infinity, and with p\* < p₁ < p the cost is at most C − (p − p₁)|T_n| → −∞, a contradiction. The same proof works for r rows, with the best constant for the sum over r rows. So d only decides how large the search is. This does not carry over to a variant of the test in which the length is replaced by a smaller one, for instance by the least length over the changes of x_2 and x_3. Such a variant is valid too, but it may fail to close at some p > p\*.

**What was run.** Every search goes through all 2^d states, in exact integer arithmetic, and ends by exhaustion.

<!-- certificates:begin -->
| depth | rows counted | searches (levels) | constants p, ppm | live words per search | longest live word |
|---|---|---|---|---|---:|
| 3 | 1 | 3 (24) | 241 to 266 | 2,134,119,395 to 2,172,895,450 | 370 |
| 3 | 12 | 16 (24) | 143 to 163 | 1,529,093,864 to 1,885,514,781 | 375 |
| 4 | 1 | 5 (24) | 205 to 324 | 1,546,639,922 to 2,196,610,739 | 381 |
| 4 | 12 | 28 (24) | 110 to 198 | 1,334,371,224 to 2,345,130,226 | 417 |
| 5 | 1 | 8 (24) | 138 to 234 | 1,470,074,058 to 1,987,836,112 | 364 |
| 6 | 1 | 14 (24) | 90 to 148 | 1,266,101,851 to 2,415,323,918 | 397 |
| 3 | 1 | 3 (20) | 763 to 841 | 14,506,282 to 21,560,394 | 140 |
| 3 | 10 | 16 (20) | 437 to 498 | 13,533,679 to 24,857,686 | 171 |
| 4 | 1 | 5 (20) | 606 to 1,024 | 18,334,802 to 25,499,599 | 161 |
| 4 | 10 | 28 (20) | 359 to 627 | 12,343,474 to 24,557,865 | 156 |
| 5 | 1 | 8 (20) | 422 to 738 | 16,359,658 to 24,296,042 | 171 |
| 6 | 1 | 14 (20) | 266 to 481 | 10,921,869 to 19,938,884 | 171 |
<!-- certificates:end -->

A search with 24 levels takes 1 to 2.5 minutes on one core (2.1 GHz) and 0.3 GB, one with 20 levels about one second. A line of the files `expected/cert_d24.txt` and `expected/cert_d20.txt` contains the word w, r, σ, d, p in ppm, the number of live words over all states, the length of the longest one and 10⁶·B.

## 7. From the searches to the table

This part is a finite calculation. It is done by `code/table.py` and, by a separate route, by `code/audit.py`.

1. **Depths.** The smooth words of length at most 38 are listed: 13,610 words, of which 2, 12, 54, 242, 1092, 4914, 7294 have depth 0, 1, 2, 3, 4, 5, 6. Depth 3 begins at length 7, depth 4 at length 11, depth 5 at length 17, depth 6 at length 26, depth 7 at length 39. The words of depth 4 have length at most 24. (Up to length 25 there are 3364 words, 1962 of them of depth 5.)
2. **Coverage.** (*One row.*) The 13,542 words of depth 3 to 6 fall into 3 + 5 + 8 + 14 = 30 orbits: two words are linked if their classes agree up to c_1, c_2, c_3, or if one is the reverse of the other. The list contains one word from each orbit. (*Several rows.*) The 1334 words of depth 3 and 4 fall into 8 + 14 = 22 sets under equality of classes, complement and reversal. The list contains one word from each, with both signs, hence 44 lines.
3. **Mirror imbalance.** If the one-row constant of the orbit of w is p, then |a_T(w)| ≤ 1.0003·p + o(1) for smooth T. In K the smaller of this and the larger one of the two constants with several rows is taken. At depths 5 and 6 only one-row searches are used, also for K; this concerns all words of lengths 25 to 38 and 1552 of the 2136 words of lengths 17 to 24.
4. **Sum over the levels.** For depth at most 2 the interval is that of Theorem 2, in exact fractions. For depth 3, 4, 5, 6 the interval of w follows from that of w′ by (4), with β = b and the interval for K, or β = 3b and the interval for smooth words. This is correct because T′ is again a prefix of K, up to one letter at each end, or a smooth word.
5. **Rounding.** All steps use rational numbers. Only the printed figures are rounded: distances up, lower ends down, upper ends up.

This proves Theorem 1. For Corollary 1 one takes the least quotient of the lower end and μ(w): with the longer list it is 0.8405 for smooth words and 0.8528 for K, with the shorter list 0.4955 and 0.5416. For the words of length at most 25 the same calculation gives 0.9207 and 0.9331, and 0.7555 and 0.7960. ∎

**Proof of Corollary 2.** *One row down.* Let V be a smooth word, or K(0,N], and T = E_1(V). For V = K(0,N] this is K(0,P(N)] with P(N) = K₁ + … + K_N, because K is its own sequence of run lengths and begins with 1. The letter number i of V is the length of the run number i of T, and this run has the letter 1 if i is odd and 2 if i is even. For c ∈ {1,2} let u_c be the word E_c(w), with the letter c̄ put in front if w begins with 1, and with the other letter than its last one put at the end if w ends with 1. The added letters make sure that a run of length 1 is complete; a run of length 2 is always complete. So w occurs in V at the place i if and only if u_c occurs in T beginning at the run i (or one letter before it), where c is the letter of this run. Exceptions are possible only at the two ends. Hence, with u = u_1 and Cu = u_2,

  #{odd places of w in V} − #{even places of w in V} = #_T(u) − #_T(Cu) + O(1).  (7)

This is the second formula in (2) with the sign known, since u′ = w. By Lemma 5 the class of u is (w^{(k)}; c(w), c), with k = k(w) and c = 1 or 2: the run of the host letter has the letter 1 if w begins an even number of letters before the image of the host letter, and 2 otherwise. The other value belongs to Cu. So u has depth k + 1 ≤ 6.

*The bound.* Let p(u) be a bound for |#_T(u) − #_T(Cu)|/|T|, up to o(1). For k(w) ≥ 2 it is the one of §7 (3). It depends only on the class of u, and for one row only on the orbit. (Some u are longer than 38 letters, up to 41 for n ≤ 25 and up to 59 in (a), and are not in the list of words, but their orbits are among the 30: the 14 orbits of depth 6 contain all 24 choices of w^{(6)}, c_6, c_5, c_4.) For k(w) ≤ 1 Lemma 4 and (5) give it: with β = b in K and β = 3b in general, p(u) = β if w is a letter or w′ = 1, p(u) = 3b(1+3b) if k(w) = 1 and w′ = 2, and the sum of both if w′ = ε. Since |T| ≤ ½(3+β)|V| + o(|V|), the left side of (7) is at most ½(3+β)·p(u)·|V| + o(|V|). The largest value is below 0.00036 for K and below 0.00049 for smooth words, which is (a). All smooth words of length at most 25 have depth at most 5; so have 2952 of those of lengths 26 to 38.

*The guess.* The best rule names, for each window w, the parity that is more frequent among its places. It is right for Σ_w max(odd, even) = ½Σ_w(#_V(w) + |odd − even|) places, up to O(1), the sum over the smooth words of length n. So (b) holds with ε(n) = ½Σ_w ½(3+β)·p(u). ∎

*Several rows at once.* Let T_1 = E_1(V), T_2 = E_1(T_1), …, and ask for the parities of the place i and of the places where the images of the letter i begin in T_1, …, T_{j−1}. In K these are the parities of i, P(i−1)+1, P(P(i−1))+1, …. Fix w and the first j−1 parities. Applying (7) from row to row, the difference between the two values of the last parity is a count #u − #Cu in T_j, for a word u of depth k(w)+j. So the share of the best guess for j parities is at most half of the sum of the share for j−1 parities and of the bounds ((3+β)/2)^j·p(u), added over w, with the largest p(u) for each w. For windows of depth at most 6−j a rule finds all j parities with probability at most 2^{−j} plus a small number: in K at most ¼ + 0.028 for j = 2, n = 16, and at most ⅛ + 0.016 for j = 3, n = 10. (`expected/parity_d24.txt` has all cases.)

## 8. Limits

- **No frequency is shown to exist.** The intervals have positive length, and nothing here makes them shrink to a point.
- **No gain with the length.** The distance stays at a few hundred ppm, while μ(w) falls by the factor 3 with each depth. For a fixed size of the search the method therefore says nothing from some depth on. By the completeness statement, smaller constants need larger searches, and they exist only if the words are in fact balanced to that degree.
- **The part special to {1,2}.** Over {1,b} with b even, the identities in the proof of Lemma 4 (up to a constant factor) and Theorem 3 hold with nearly the same proofs; they use only parities. (In the proof of transitivity g_1(u) becomes g_1^{b−1}(u). The group has order a power of 2 and b−1 is odd, so g_1 is a power of g_1^{b−1}.) The searches are different. There are smooth sequences over {1,8} in which the letter 8 has frequency 0.4649… or 0.5350… [MA]. There a letter bound with a constant below this bias is false, and by Lemma 6 no search for it can close. So the identities alone exclude no bias, and the numerical inputs are essential.

## 9. Earlier work

*Letters.* Explicit bounds in print concern the letters. Kupin and Rowland [KR] showed |f − ½| ≤ 17/762 for the frequency f of 1 if it exists; Chvátal [Ch] 0.50084 for the upper frequency; Nilsson [N2] 0.50008, by the same computation with 34 rows in place of 22 ([N1] contains counts up to 10¹³ letters, no bound of this kind). The bound 0.500025 used here is [DB]. Counting along walks in a finite graph of run-length states is Chvátal's method, and Nilsson carried it further. Such graphs could also give bounds for longer words by the ratio of cycles; we did not find this done.

*Words.* The values μ(w) are Dekking's [De1, De2]. Shen [Sh] states the conjecture that all states of these graphs are equally frequent, which gives all word frequencies, proves that the graphs are strongly connected, and computes the word frequencies under the conjecture. Over {1,3} every word has a frequency in every smooth sequence [JMPR]; for other pairs of equal parity uniform frequencies are proved for almost all smooth sequences [CH]. Yu [Yu] proves word frequencies for randomly perturbed sequences, not for K. *Parity of the place.* Under Shen's conjecture both parities are equally frequent for every window. That a word of length 22,701,073 occurs in K at places of both parities is in [PL, Theorem C]; it concerns one long word and gives no frequency. A related question, to guess phase bits of an old ancestor tile from a lower tile inside it, is studied in [FG], for late rows and in the limit of large depth, without bounds for given lengths. Corollary 2 gives explicit bounds for all short windows.

*Search.* **We found no unconditional bound for the frequency in K of a word of length 2 or more.** For words whose first derivative is ε, 1 or 2 such a bound follows in a few lines from any bound for the letters, for instance from [Ch] (§4); we did not find this stated. Limits of this search: arXiv, one web search and our own index of the literature; for several papers only the abstract was read. No database of mathematical reviews was searched, and [De1], Weakley (1989) and Lepistö (1993) were not available to us.

## 10. Verification

`check.sh` needs one core and about two minutes. It reruns all 74 searches of the shorter list, the published letter searches of [DB] with 20 and 24 levels, comparisons of the counts with literally written rows, and `code/audit.py`. The audit starts from the statements of this note and imports no other file. It finds the class of every smooth word of length at most 38 from literal towers, tests Theorem 3(b), checks the coverage in §7 (2), maximises the closed forms (6) on a grid, and recomputes all intervals of both lists and the bounds of Corollary 2. It tests (7) literally in K(0,20000] for all 3364 smooth words of length at most 25, and compares ε_K with the best guess counted at the first 10⁶ places of K.

*Separately implemented cross-check.* A second program, `code/second.cpp`, with its own derivation of the classes, was run on all 74 searches of the shorter list (30 with one row at depths 3 to 6, and 44 with ten rows at depths 3 and 4). For each it found the same number of live words, the same longest live word and the same largest cost, 222 figures in all. It also compared its counts with literal expansions, on 12 towers for each search. The author of that program had seen a short excerpt of the first one before (the incremental test for smoothness and the lines next to it). So this is not a blind check, and the smoothness test is not independent evidence. That program did not check the coverage or the arithmetic of §7.

*The reader's programs.* The reader of this note wrote further programs, after having read the first one. They found the classes, the coverage, all tables and the bounds of Corollary 2 again from the definitions, up to length 38, and reran all 74 searches of the shorter list, with equal totals. For one of these searches (12122121, one row) the definition itself served as the test for smoothness.

*The longer list.* All its 30 searches with one row were repeated in full by the separately implemented program (an earlier form of `code/second.cpp` with the same search), and so were four of the 44 searches with twelve rows (1121121, 1121122, 1122121 and 1211212, each with sign −). The number of live words, the longest live word and the largest cost are equal in all 34. The 30 searches alone bound the relative distances for K by 0.86 %, 3.35 %, 7.92 % and 15.94 % up to length 10, 16, 25 and 38, and ε_K(25) by 0.0346. So every figure of the abstract, and the bound 0.84 of Corollary 1, rest on searches made by two programs; what was said above about the independence of the second one applies here too. The columns for K in the table of §1, the bound 0.85 of Corollary 1 and the other bounds for K in Corollary 2 also use the searches with twelve rows. Of these, 39 have been run by the first program only. The fifth repeated one (11211212211, sign +) was run with the reader's program, which also repeated 1122121121122122121122 (one row). Two more lines, 112112122122 and 12122121121122122112122121 (one row each), were rerun with the published version of the first program. All totals are equal.

## References

- [BD] *Block discrepancy of the Kolakoski sequence*, [../block-discrepancy](../block-discrepancy/NOTE.md).
- [CH] J. Cassaigne, R. Henry, *Smooth sequences over two letters of same parity*, arXiv:2611.38850 (preprint).
- [Ch] V. Chvátal, *Notes on the Kolakoski sequence*, DIMACS Technical Report 93-84 (1993).
- [DB] *The frequency of 2s in the Kolakoski sequence lies in [0.499975, 0.500025]*, [../density-bound](../density-bound/NOTE.md).
- [De1] F. M. Dekking, *On the structure of self-generating sequences*, Séminaire de théorie des nombres de Bordeaux (1980–1981), exposé 31.
- [De2] F. M. Dekking, *What is the long range order in the Kolakoski sequence?*, in: The Mathematics of Long-Range Aperiodic Order, Kluwer (1997), 115–125.
- [FG] *A zero-or-one-half dichotomy for four guesses*, [../four-guess-dichotomy](../four-guess-dichotomy/NOTE.md).
- [JMPR] D. Jamet, I. Marcovici, L. Poirier, T. de la Rue, *Frequency of patterns in smooth sequences over the alphabet {1,3}*, arXiv:2604.11387 (preprint).
- [KR] E. J. Kupin, E. S. Rowland, *Bounds on the frequency of 1 in the Kolakoski word*, arXiv:0809.2776 (preprint).
- [MA] *Unbalanced smooth words over {1,8}*, [../../relatives/mixed-alphabets](../../relatives/mixed-alphabets/NOTE.md).
- [N1] J. Nilsson, *A space efficient algorithm for the calculation of the digit distribution in the Kolakoski sequence*, J. Integer Seq. 15 (2012), Art. 12.6.7.
- [N2] J. Nilsson, *Letter frequencies in the Kolakoski sequence*, Acta Phys. Polon. A 126 (2014), 549–552.
- [PL] *Parity lock is equivalent to morphicity for the Kolakoski word*, [../../structure/parity-lock-morphicity](../../structure/parity-lock-morphicity/NOTE.md).
- [Sh] B. Shen, *A uniformness conjecture of the Kolakoski sequence, graph connectivity, and correlations*, arXiv:1703.00180 (preprint).
- [Yu] Y. Yu, *Kolakoski word frequencies (OEIS A000002): equidistribution under sparse independent flips*, Zenodo 24805727 (2026, preprint).
- [Z] *A zero-one law for opposite-parity repeats, and Dekking's conjecture*, [../../structure/dekking-zero-one](../../structure/dekking-zero-one/NOTE.md).
