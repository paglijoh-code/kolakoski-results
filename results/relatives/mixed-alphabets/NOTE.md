# Unbalanced smooth words over {1,8}

**Author:** Johnny Paglino

*Version 1.4 (24 December 2026). New: part (v) in §3 for every b = 8k, and §4.*

**Abstract.** A sequence over two positive integers {a,b} is smooth if one can pass to its sequence of run lengths again and again without leaving the alphabet. For a+b odd, Cassaigne and Henry conjecture that the set of smooth words is uniformly recurrent and uniquely ergodic, and that no smooth sequence is morphic. This fails over {1,b} for every b divisible by 8. Let x start with b, let its run-length sequence start with 1, and let x equal its second run-length sequence. Then x is morphic and linearly recurrent, and the letter b has in x a uniform frequency below 1/2 (0.46496… for b = 8). This frequency is irrational. Exchanging the letters gives the complementary frequency. The set of factors of x is not closed under reading backwards. The proof is a table of 24 symbols that can be checked by hand. **Nothing follows for {1,2}**, where the conjectures stand, nor for the sequences over {1,b} that equal their own run-length sequence.

Section 4 is about all two-sided smooth sequences over {1,b}. For every b ≥ 2 it gives a list of words such that all these sequences contain the same words if and only if each of them contains every word of the list. The other results there are for even b. For even b, a certain word B₄ of this list occurs in every one of them if 8 does not divide b (computer-assisted), and is missing in some of them if 8 divides b. Over {1,6} every one of them contains the first 11,839,284 letters of the sequence that starts with 1 and equals its own run-length sequence (computer-assisted). Whether all two-sided smooth sequences over {1,b} contain the same words stays open for every even b that 8 does not divide.

**Status.** Proved here. Theorems 1, 2 and 3, part (v) in §3 and Theorem 4(b) are proved by hand, except the decimals in Theorem 1(d) and the word of length 30 in part (v), which are exact finite computations. Theorems 4(a) and 5 are computer-assisted. Their computations are finite and exact, and they cover every two-sided smooth sequence; the one for Theorem 4(a) covers every even b.

*Theorems 1 and 2.* An earlier proof of Theorem 1, with 48 symbols and a characteristic polynomial, was checked by an independent AI reader, who also extended it from b = 8 to all multiples of 8. The text of version 1 was then read by a blind AI reader, who had only the text, its code and the two preprints. This reader checked the proof by hand, and the table and the numbers with a separate program, and found no error in the mathematics. The repairs of wording that the reader asked for are applied. The lower bound and the irrationality in Theorem 1(c) were added in version 1.3; their short proof was written by one AI reader and checked by another.

*New in version 1.4.* Theorems 3, 4 and 5 come from the notes of an AI research tool. One AI reader rebuilt their proofs by hand and repeated their computations with separate programs. This reader also found the proof of part (v) for every b = 8k. A second AI reader checked that proof line by line, read the proof of Theorem 4, and repeated its computation with a third program. All results agree. These two readings were not blind. A blind AI reader then read the abstract, part (v) in §3, and §4 to §7 once, without the working notes. This reader had earlier refereed [PC], which contains the case b = 2 of Theorem 3. The reader checked the proofs of part (v), Lemma 2 and Theorems 3, 4 and 5 line by line and found no gap. The reader compared `code/force.c` with the text and repeated the computations for Theorems 4(a) and 5 with a separate program that uses another method; all heights and all numbers agree. The reader did not check Theorems 1 and 2 again, and did not open [DHS], [H], [Q], [S] and [Sh]. The repairs of wording that the reader asked for or suggested are applied and were not read again.

**Disclosure.** These results were discovered with AI research tools, directed by the author. For the checking of the proofs see the status.

---

## 1. Definitions and results

The definitions are those of Cassaigne and Henry [CH1, CH2]. An alphabet {a,b}, 1 ≤ a < b, is *mixed* if a+b is odd. A sequence x = x₀x₁x₂… over {a,b} is *derivable* if all its runs (maximal blocks of equal letters, the first one included) have lengths in {a,b}. Its *derivative* 𝒟(x) is then the sequence of these lengths. It is *smooth* if 𝒟 can be applied for ever; 𝒞^∞ is the set of smooth sequences. *Smooth words* are defined by a finite derivative with a rule for the two end runs; 𝒞_f^∞ is their set. We only use that every factor of a smooth sequence is a smooth word [CH2, §1.2.2]. (The converse also holds [CH1, Theorem 1.30].) ℒ(x) is the set of factors of x. The *complement* x̄ is x with the two letters exchanged. The letter b has *uniform frequency* f in x if |w|_b/|w| → f as |w| → ∞, uniformly over the factors w of x.

Let b = 8k, k ≥ 1.

> **Theorem 1.** There is exactly one sequence x over {1,b} such that x starts with b, 𝒟(x) starts with 1, and 𝒟²(x) = x. It is smooth. Moreover:
>
> - (a) x is morphic;
> - (b) x is linearly recurrent, so its number of factors of length n is O(n);
> - (c) the letter b has a uniform frequency f_b in x; it is irrational, and (4k−1)/(8k−1) < f_b < 1/2;
> - (d) for b = 8, 16, 24, 32 the first decimals of f_b are 0.464968565494…, 0.475589812657…, 0.482105219752…, 0.485989080229….

For b = 8, x = 8 1 8 1 8 1 8 1 8⁸ 1 8 1 8 1 8 1 8 1⁸ 8 1 … and 𝒟(x) = 1⁸ 8 1⁸ 8 1⁸ 8 1⁸ 8 1⁸ 8⁸ …. In the notation of [CH2, §2.1], x = ℰ((b1)^ω) and 𝒟(x) = ℰ((1b)^ω).

> **Theorem 2.**
>
> - (a) x̄ is smooth, and b has in it the uniform frequency 1−f_b > 1/2. So long smooth words over {1,b} are not balanced: |w|_b/|w| has no limit as |w| → ∞, w ∈ 𝒞_f^∞.
> - (b) Neither ℒ(x) nor ℒ(x̄) contains the other. So x does not contain all smooth words.
> - (c) Let X be the shift space of all two-sided sequences whose finite factors are smooth words over {1,b}. Then X is neither minimal nor uniquely ergodic.

## 2. Proof of Theorem 1

**The table.** The table below has two columns of entries. There are 24 symbols: ten capitals, which stand for the letter b, and fourteen small letters, which stand for the letter 1. Let π be this map to {1,b}. In an entry `t : w : h : N`, w is a word, h is the letter that all symbols of w stand for, and N = N(t) is a list of symbols. Put σ(t) = w^k for a capital t, and σ(t) = w for a small t. Let τ(t) be σ(t) read backwards. Both are extended to words and sequences, symbol by symbol. In w and N the signs a, …, n, A, …, J are symbols; in h the signs 1 and b are the letters of {1,b}. So the symbol b (which stands for the letter 1) is not the letter b = 8k, and the symbols h and k are not the function h and the number k.

```
A : abcdabcd : 1 : C e    a : A : b : A d
B : fghijkle : 1 : G a    b : e : 1 : G a
C : CACACACA : b : A d    c : B : b : I b
D : BGBGBGBG : b : J m    d : a : 1 : D c
E : HIHIHIHI : b : n      e : C : b : B l
F : JDJDJDJD : b : f      f : d : 1 : C e
G : ACACACAC : b : B l    g : D : b : f
H : GBGBGBGB : b : I b    h : m : 1 : g
I : efghijkl : 1 : H      i : E : b : h
J : bcdabcda : 1 : D c    j : n : 1 : i
                          k : F : b : j
                          l : f : 1 : k
                          m : b : 1 : E
                          n : c : 1 : F
```

So |σ(t)| = |τ(t)| = π(t): the length is 8k = b for a capital and 1 for a small letter. The word τ(σ(A)) begins with τ(a) = A and is longer than one symbol. Let u be the limit of (τσ)ⁿ(A), and put v = σ(u). Then

  v = σ(u), u = τ(v).

**Lemma 1.** If ss′ is a factor of u, or s′s is a factor of v, then s′ ∈ N(s), and h(s) ≠ h(s′).

*Proof.* The table has these properties, each read off entry by entry:

- (i) if yz is a factor of some σ(t), then y ∈ N(z) (for a capital t this includes yz = last and first symbol of w);
- (ii) if s′ ∈ N(s), y is the last symbol of σ(s) and z is the first symbol of σ(s′), then y ∈ N(z);
- (iii) if s′ ∈ N(s), then h(s) ≠ h(s′).

Call a word *u-good* if s′ ∈ N(s) for each of its 2-factors ss′, and *v-good* if its reversal is u-good. If p is u-good, then σ(p) is v-good, by (i) inside the blocks and (ii) at their borders. If q is v-good, its reversal q′ is u-good, so σ(q′) is v-good. But τ(q) is the reversal of σ(q′), so τ(q) is u-good. The word A is u-good. So all (τσ)ⁿ(A) are u-good and all σ(τσ)ⁿ(A) are v-good. Now use (iii). ∎

**x is a solution.** Put x = π(u) and y = π(v). In u = τ(v₀)τ(v₁)… the block τ(v_i) consists of π(v_i) symbols that all stand for the letter h(v_i). By Lemma 1 neighbouring blocks stand for different letters. So these blocks are the runs of x, and 𝒟(x) = π(v) = y. In the same way v = σ(u) gives 𝒟(y) = π(u) = x. Hence 𝒟²(x) = x, and x is smooth. It starts with b, and y starts with 1, because v starts with a.

**It is the only one.** Let x, y be any sequences with 𝒟(x) = y, 𝒟(y) = x, x₀ = b, y₀ = 1. As the first letters are given, the first n letters of one of them determine the first n runs of the other. As x₀ = b, from n letters of x we get at least n+b−1 letters of y, and from these at least as many letters of x. So the known prefixes grow without end.

**(a), (b).** Let M be the 24×24 matrix whose entry M(t,s) is the number of symbols s in σ(t). M is primitive (some power has only positive entries). First, C occurs in σ(C). Second, for all s, t some power of M has a positive (t,s) entry:

- *A reaches every symbol:* it leads to a, b, c, d; c to B; B to e, f, g, h, i, j, k, l; then e → C, g → D, i → E, k → F, h → m, j → n, D → G, E → H, I, and F → J.
- *Every symbol reaches A:* directly a, C, G; then d, J → a; f → d; l → f; F → J; k → F; e → C; b, B, I → e; m → b; h → m; c → B; n → c; j → n; D → G; g → D; H → G; E → H; i → E.

τ has the same matrix, so τσ is a substitution with the matrix M², which is primitive too. Its fixed point u is therefore linearly recurrent [DHS], and x = π(u) is morphic and linearly recurrent. If every factor of length at least Ln contains all factors of length n, then there are at most Ln + 1 of these, so their number is O(n).

**(c)** In the fixed point u of a primitive substitution every symbol has a positive uniform frequency [Q]. Let φ be the row vector of these frequencies. It is an eigenvector of M² for its largest eigenvalue. This eigenvalue is λ², where λ is the largest eigenvalue of M. M has a positive row eigenvector for λ. It is also an eigenvector of M², and the positive eigenvector of the primitive matrix M² is unique up to a factor. So it is a multiple of φ, and φM = λφ. The sum of the entries of φ is 1, and row t of M has the sum π(t). Hence, with f_b the frequency of b in x,

  λ = Σ_t φ(t)π(t) = 1 + (b−1)f_b.  (1)

So f_b < 1/2 is the same as λ < ℓ, where ℓ = (1+b)/2 = 4k + ½. Define a positive vector r by

  r(A) = r(J) = 1, r(B) = r(I) = 3, r(C) = r(G) = 8k, r(D) = r(H) = 8k+3, r(E) = 8k+6, r(F) = 8k+4,

and r(t) = r(σ(t))/ℓ for the small letters t. We claim that (Mr)(t) ≤ ℓ·r(t) for every t, with < for t = A. Then λ·φr = φMr < ℓ·φr, because φ > 0, and so λ < ℓ.

*Proof of the claim.* For small letters there is equality. For the capitals:

- *C, G:* 4k(8k+1) = 8kℓ. Equality.
- *D, H, E, F:* the entries of σ(t) are half of one kind and half of another. The sums are 4k(8k+3), 4k(8k+3), 4k(8k+6), 4k(8k+4), that is 4k·r(t) < ℓ·r(t).
- *A, J:* r(a) = 1/ℓ, r(b) = r(e)/ℓ = 8k/ℓ², r(c) = 3/ℓ, r(d) = r(a)/ℓ = 1/ℓ². As 8k+1 = 2ℓ, the sum of the four is 4/ℓ + 2/ℓ = 6/ℓ. So (Mr)(t) = 12k/ℓ < 3 < ℓ.
- *B, I:* r(e), r(g), r(i), r(k) are 1/ℓ times 8k, 8k+3, 8k+6, 8k+4. Further r(f) = r(d)/ℓ = 1/ℓ³, r(l) = r(f)/ℓ = 1/ℓ⁴, r(j) = r(c)/ℓ² = 3/ℓ³ and r(h) = r(b)/ℓ² = 8k/ℓ⁴. The sum of the eight is (32k+13)/ℓ + 4/ℓ³ + (8k+1)/ℓ⁴ = 8 + 9/ℓ + 6/ℓ³. As k/ℓ < 1/4 and ℓ > 4, (Mr)(t) < 8k + 9/4 + 1/8 < 12k + 3/2 = 3ℓ. ∎

*Lower bound and irrationality.* M is primitive, so Mg = λg for some column vector g with positive entries. As σ(C) = (CACACACA)^k, row C of this equation reads λg(C) = 4k·g(C) + 4k·g(A). Hence λ > 4k, and by (1) f_b > (4k−1)/(8k−1). Together with the upper bound, 4k < λ < 4k + ½, so λ is not an integer. But λ is a root of the characteristic polynomial of M, which has integer coefficients and leading coefficient 1, and a rational root of such a polynomial is an integer. So λ is irrational, and by (1) f_b is irrational too.

**(d)** For a positive vector q the largest eigenvalue λ lies between the least and the greatest of the quotients (Mq)(t)/q(t). The program takes the integer vector q = M⁴⁰⁰(1,…,1)ᵀ and computes the quotients as exact fractions. For b = 8 this gives 4.254779958463… for λ; then use (1). ∎

## 3. Proof of Theorem 2, and the conjectures

**Proof of Theorem 2.** (a) x and x̄ have the same runs, so 𝒟(x̄) = 𝒟(x), and x̄ is smooth. The rest is Theorem 1(c). (b) If one of ℒ(x), ℒ(x̄) contained the other, long words of the smaller one would have a share of letters b close to both f_b and 1−f_b. (c) Let Y be the set of two-sided sequences whose factors all lie in ℒ(x). It is nonempty, closed and shift-invariant, and Y ⊂ X. In every sequence in Y the letter b has frequency f_b. Let Ȳ be the set of the complements ȳ, y ∈ Y (letters exchanged). Then Ȳ ⊂ X has the same properties with 1−f_b. So Y and Ȳ are disjoint, X is not minimal, and X has at least two invariant probability measures. ∎

**What fails.** The conjectures are stated for every mixed alphabet {a,b}. Here are their statements, with the reason why each one is false over {1,8k}.

[CH2, Conjecture 1.20]: "Let A = {a, b} be a mixed alphabet. (i) The language 𝒞_f^∞ is uniformly recurrent. (ii) The language 𝒞_f^∞ is uniquely ergodic, and in particular it has uniform letter frequencies."

[CH2] does not define these two notions for a language. We read (i) as their definition for sequences with ℒ(x) replaced by 𝒞_f^∞, and (ii) as unique ergodicity of the shift space X of Theorem 2(c).

- *(i) fails.* It says that each smooth word occurs in every long enough smooth word. Then x would contain all smooth words, against Theorem 2(b).
- *(ii) fails* by Theorem 2(a), as there are no uniform letter frequencies, and by Theorem 2(c).

[CH2, Conjecture 1.21]: "Let x be a smooth sequence over a mixed alphabet A = {a, b}", followed by eight statements. Our x is a counterexample to these:

- *(i) "ℒ(x) = 𝒞_f^∞":* Theorem 2(b).
- *(iv) "ℒ(x) is complement-invariant":* Theorem 2(b).
- *(v) "ℒ(x) is mirror-invariant":* this fails for every k. As x = 𝒟⁴(x), we can go down four rows from a place between two symbols of u, each time to the place between two runs that it becomes, and note the letter just right of it in each of the four rows below, 𝒟³(x), 𝒟²(x), 𝒟(x), x. Before H, which occurs in u after I, these letters are h(H), h(G), h(C), h(C) = b, b, b, b, since G, C, C are the first symbols of σ(H), τ(G), σ(C). The letters 1, 1, 1, 1 never occur: only f, b, d, m, n can give a second 1 after a first one, only d, b a third one, and these two lead to a, e, whose blocks consist of the letter b. Now let L₁ = 1 and R₁ = b. Let L_{j+1} be the word with the run lengths L_j that starts with 1, and R_{j+1} the word with the run lengths R_j that starts with b, each with one more letter at the end, the first letter of a next run. The word B₄ = rev(L₄)R₄, where rev means reading backwards, occurs in x at each place that comes from a place before H. Suppose that its mirror image rev(R₄)L₄ occurs in x. Taking run lengths three times gives rev(R₃)L₃, rev(R₂)L₂ and rev(R₁)L₁ = b1 in 𝒟(x), 𝒟²(x) and 𝒟³(x). So its middle comes from a place between two symbols of u with the letters 1, 1, 1, 1, a contradiction. (The proof of Lemma 2 in §4 has the same steps for any number of rows.) B₄ has (b³+3b²)/2 + b + 5 letters, 365 for b = 8. For b = 8 there is a shorter example: the word 11 8 1⁸ (81)⁴ 8⁸ 1 8 1 of length 30 occurs in x, and its mirror image does not. This is an exact computation: x has 316 factors of length 30.
- *(vi) "p_x(n) = Θ(n^ρ) where ρ := log(a+b)/log((a+b)/2)",* p_x(n) being the number of factors of length n: here ρ > 1, but p_x(n) = O(n).
- *(vii) "x is not linearly recurrent"* and *(viii) "x is not morphic":* Theorem 1(a), (b).

[CH1, Conjecture 1.16]: "Over mixed alphabets, every smooth sequence x satisfies ℒ(x) = 𝒞_f^∞, and in particular p_x(n) = p_{𝒞^∞}(n) = p_{𝒞_f^∞}(n)." It fails like (i) of Conjecture 1.21. (It is also Conjecture 7.0.1 of Henry's thesis [H].) The limit |u|_b/|u| → 1/2 over smooth words u, which [CH1, Remark 1.37] calls "conjectured over mixed alphabets", fails by Theorem 2(a).

**What stays open over {1,8k}.** Parts (ii) and (iii) of Conjecture 1.21, that every smooth sequence is uniformly recurrent and has uniform frequencies: x has both properties (Theorem 1(b) and [Q]), x̄ too. For odd k there are also explicit smooth sequences in which both letters have the uniform frequency exactly 1/2 ([structure/odometer-dichotomy](../../structure/odometer-dichotomy/NOTE.md), Proposition 11). We know nothing about the other smooth sequences. Also open is the upper bound in the conjecture that the number of smooth words of length n has the order n^ρ ([CH1, Conjecture 1.19], after Sing); the lower bound is [CH1, Theorem 1.31].

## 4. Words that occur in every two-sided smooth sequence

In this section b ≥ 2 is any integer. Let X be the set of the two-sided sequences z over {1,b} to which 𝒟 can be applied for ever, where 𝒟(z) is defined up to a shift. These are the two-sided sequences all of whose factors are smooth words. So for b = 8k this is the space X of Theorem 2(c). A *subsystem* of X is a nonempty closed shift-invariant subset. X is *minimal* if it has no subsystem but itself, that is, if every word that occurs in one element of X occurs in every element. X is closed under the exchange of the letters, z ↦ z̄, and under reading backwards.

**Cuts and phases.** Let z ∈ X and l ≥ 1. A place between two letters of 𝒟^l(z) becomes a place between two runs of 𝒟^{l−1}(z), this one a place between two runs of 𝒟^{l−2}(z), and so on down to z. The place reached in z is a *cut of height l*. Its *phase* is the word p₁p₂…p_l, where p_i is the letter just right of the place in 𝒟^{l−i}(z). The letter just left of it is always the other one. So if z is read backwards, all letters of the phase are exchanged.

Let L_j and R_j be the words of §3 (v), now for any b, and let B_D = rev(L_D)R_D. So B₁ = 1b and B₂ = b1 b^b 1. Let κ = κ₀κ₁κ₂… = 1 b^b 1^b … be the sequence over {1,b} with 𝒟(κ) = κ and κ₀ = 1.

**Lemma 2.** Let z ∈ X and D ≥ 1.

- (a) A place in z is a cut of height D with the phase b^D if and only if B_D stands around it: L_D to its left, read from right to left, and R_D to its right. It is a cut of height D with the phase 1^D if and only if the mirror image of B_D stands around it in the same way.
- (b) L_D is a beginning of κ, and R_D is a beginning of κ₁κ₂…. Both get longer with D.

*Proof.* (a) The first statement is clear for D = 1. Let D > 1. The place is a cut of height D with the phase b^D if and only if it has b on its right and 1 on its left in z and comes from a cut of height D−1 of 𝒟(z) with the phase b^{D−1}. By induction the second condition says that B_{D−1} stands around the place in 𝒟(z). Both conditions together say that B_D stands around the place in z. The reason is that all runs of L_D and R_D, except their last letters, are complete runs of z, and that next to a complete run stands a letter of the next one. For the second statement read z backwards. (b) The first run of κ is the single letter κ₀. So κ₁κ₂… starts with b and has the run lengths κ₁κ₂…, as κ starts with 1 and has the run lengths κ. Now use induction. ∎

> **Theorem 3.** Let b ≥ 2. X is minimal if and only if, for every D, every element of X has a cut of height D with the phase b^D, that is, contains the word B_D.

For b = 2 this is in substance [PC, Theorem A(c)], where beginnings of κ stand in the place of the words B_D.

*Proof.* By Lemma 2(b) the words B_D grow around their middle to the two-sided sequence ζ = …κ₂κ₁κ₀κ₁κ₂…. Its two halves, read from the middle outwards, have again the run lengths κ₀κ₁… and κ₁κ₂…. So 𝒟(ζ) = ζ, and ζ ∈ X. If X is minimal, every element of X contains all factors of ζ, and so all words B_D.

For the converse we first show (for b = 2 see [DZ, Corollary 8.1]):

  If X is not minimal, then some minimal subsystem Y of X has Ȳ ≠ Y.  (2)

Let w be a shortest word that occurs in some element of X but not in every one, and let z be an element without w. Let w′ be the word of the run lengths of w, changed at the two ends: an end run of length 1 is left out, and a longer one is counted as b, and if w is a single run it is counted once. (In an element of X a run with more than one letter has b letters.) If w′ is not empty, then an element y contains w if and only if w′ stands in 𝒟(y) at a place where the runs of y have the right letters. The word w′ is shorter than w. It is empty only for w = 1, b, 1b, b1, and these four words occur in every element. So w′ is not empty, and it occurs in every element of X. In 𝒟(z) it occurs only where the runs of z have the wrong letters. As the letters of the runs alternate, any two occurrences of w′ in 𝒟(z) have an even distance. This passes to the closure of the set of shifts of 𝒟(z), which is a subsystem. Let Z be a minimal subsystem in it. For s ∈ Z let E(s) be the sequence with the run lengths s whose runs have the wrong letters at all occurrences of w′. Then E(s) ∈ X does not contain w, and its complement does. The occurrences of w′ in s have bounded gaps, so E(s) depends continuously on s. So the shifts of the sequences E(s), s ∈ Z, form a subsystem Y₁ of X. No element of Y₁ contains w, and every element of Ȳ₁ does. So a minimal subsystem Y ⊂ Y₁ has Ȳ ≠ Y. This proves (2).

Now let every element of X contain all words B_D, and let Y be a minimal subsystem of X. As Y is closed, ζ ∈ Y. Different minimal subsystems are disjoint, so Y is the only one. As Ȳ is one too, Ȳ = Y. By (2), X is minimal. ∎

> **Theorem 4.** Let b be even.
>
> - (a) *(computer-assisted)* Every element of X contains B₃. If 8 does not divide b, every element of X contains B₄.
> - (b) If 8 divides b, some elements of X do not contain B₄, namely all two-sided sequences whose factors are mirror images of factors of x.

*Proof of (b).* Let z be such a sequence; there is one by compactness. Read backwards, z has all its factors in ℒ(x), and its derivatives, read backwards, have all their factors in ℒ(𝒟(x)) or in ℒ(x) by turns. So 𝒟 can be applied to z for ever, and z ∈ X. If z contained B₄, x would contain the mirror image of B₄. This is not so by §3 (v). ∎

*Proof of (a).* Consider a cut of height l. Let c be the letter of 𝒟^l(z) just right of it, and let iq be its phase, with first letter i. We call (c; iq) the *state* of the cut. One row down, c becomes a run of c letters i. The places before these c letters and the place after them are cuts of height l−1. Their states are

  (i; g_i^j(q)) for 0 ≤ j < c, and (ī; g_i^c(q)),  (3)

where ī is the other letter, and g_i(q) is the phase behind a letter i that has the phase q in front of it. The maps g₁, g_b leave the empty word as it is, and for the same reason

  g_c(iq) = ī·g_i^c(q)  (4)

(see [TA, §1]). Fix D. A state of height D is *good* if its phase is b^D. A state of height l > D is good if one of the states (3) is good; the last one, behind the run, is included. So the way down may go on into the next run; its first letter is known, and the state behind the run says all that is needed. If all 2^{l+1} states of height l are good for some l, then going down from any cut of height l we can reach a cut of height D with the phase b^D. So every z ∈ X has such a cut, and contains B_D by Lemma 2.

The program `code/force.c` finds the good states by (3) and (4). For D = 3 all states of height 9 are good for every even b < 512. For D = 4 all states of height 12 are good for every even b < 4096 that 8 does not divide. (The least such heights are 7 and 9 if b ≡ 2 mod 4 and b ≥ 6, and 9 and 12 for the other b.)

This settles all even b. Let f be a bijection of the words of length n over {1,b} such that, for every m, the first m letters of f(q) depend only on the first m letters of q. Then the 2ⁿ-th power of f is the identity: f² fixes the first letter and, for each first letter, acts on the rest by a bijection of the same kind, so induction applies. By (4), g₁ and g_b are of this kind. So on words of length n the maps g₁^b, g_b^b depend only on b mod 2ⁿ, and by (4) g_b depends only on b mod 2^{n−1}. For heights up to l only words of length n ≤ l−1 stand in (3). If b ≥ 2^{l−1}, the first b states in (3) for c = b run through the whole cycle of q under g_i. So for b ≥ 2^{l−1} the good states of height up to l depend only on b mod 2^{l−1}, and all even b < 2^l decide for all even b. For l = 9 and l = 12 this is the range above. ∎

> **Theorem 5 (computer-assisted).** Every element of X over {1,6} contains B₁₃, a word of 15,222,121 letters. In particular it contains the first 11,839,284 letters of κ = 1 6⁶ 1⁶ 6⁶ …. So does every sufficiently long smooth word over {1,6}.

*Proof.* `code/force.c` finds that for b = 6 and D = 13 all states of height 24 are good. L₁₃ and R₁₃ have 3,382,838 and 11,839,283 letters. By Lemma 2, the letter κ₀ = 1 at the end of rev(L₁₃) and R₁₃ together are a beginning of κ. The last sentence follows by compactness. ∎

**What stays open.** Theorems 4(a) and 5 are about single depths D. Theorem 3 needs infinitely many, and we have no step from one depth to the next. So **for every even b that 8 does not divide it stays open whether X is minimal.**

## 5. What is not claimed

- **Nothing new about {1,2}.** All conjectures above are untouched for the alphabet {1,2}, and so is Keane's question whether 2 has density 1/2 in the Kolakoski sequence. The example matters there as a test. Over {1,8} the same local rules hold as over {1,2}: runs alternate, one letter is odd and one is even, and exchange of letters and reversal respect the derivative. So a proof that long smooth words over {1,2} are balanced must use a property of {1,2} that {1,8} lacks.
- **Nothing about the Kolakoski sequences over {1,8k},** the two sequences with 𝒟(κ) = κ; x is not one of them. We do not know their frequencies, nor whether they contain all smooth words, as Sing conjectured for mixed alphabets [S]. If one does, it is not uniformly recurrent and has no uniform letter frequencies, by Theorem 2.
- **Other mixed alphabets are open,** among them {1,b} for even b not divisible by 8. Theorems 4(a) and 5 name words that must occur there; they say nothing about balance, morphic sequences or minimality. We know no such table for {1,4}, and none for {1,2}. A table in which every run of length b returns to its column exists only if 8 divides b ([relatives/two-adic](../two-adic/NOTE.md)); other tables are not excluded.

## 6. Prior work

The conjectures are due to Cassaigne and Henry, who extend conjectures of Dekking for {1,2} and of Sing [S] for mixed alphabets. Their theorems on smooth sequences are not affected. Over two odd or two even letters it is known that the corresponding statements fail: there every smooth sequence is uniformly recurrent, none contains all smooth words, and the sequences with 𝒟(κ) = κ are morphic [CH2, Theorem 1.36, Corollary 1.34, Proposition 1.25]. Over two even letters all letter frequencies are 1/2, over two odd letters they need not be [CH2, Theorem 1.42]. Over {1,b} with b odd, the sequences ℰ((b1)^ω) and ℰ((1b)^ω) are the pair in [CH1, Example 1.18], which avoid the word bb. New here, as far as we know, is an example over a mixed alphabet. We found no earlier counterexample. The search was short: the two preprints, [H], [S], [Sh], the arXiv listing for "Kolakoski" up to November 2026, and a few web searches. Review databases, other theses and citations of the two preprints were not searched systematically.

For part (v) with b = 16, 24, … and for Theorem 4 a second short search was made (arXiv only, three queries, and the two preprints); we did not find them. For Theorems 3 and 5 only our own notes were searched. Theorem 3 carries [PC, Theorem A(c)] and [DZ, Corollary 8.1] from {1,2} to {1,b}. For b = 2 more than Theorem 4(a) is known: every two-sided smooth sequence over {1,2} contains B₁₂ [PC, Theorem A(a)]. The maps in (4) are due to Shen; for their history see [TA, §9]. The dividing line in Theorem 4, whether 8 divides b, is the same as in [TA, Theorem 2(i)], which is another statement.

## 7. Checks

`check.sh` (about 10 seconds and 200 MB of memory; Python 3, standard library, and a C compiler) runs two programs, in exact arithmetic.

- `code/check.py` reads the table from this file and checks (i) to (iii) of Lemma 1; that M is primitive; the inequality Mr ≤ ℓr for all k, by the signs of the coefficients of polynomials in k−1; the decimals in Theorem 1(d); and the mirror images of the words of length 30 for b = 8. As an independent control it builds x and 𝒟(x) from their first letters and run lengths alone, and compares them with π(u) and π(v): 1,000,000 letters for b = 8, and 300,000 for b = 16 and 24.
- For part (v) it lists the 13 words of four letters that are met on the way down, and compares B₄ with x for b = 8, 16, 24. For b = 8, with x and 𝒟(x) built from run lengths alone, B₄ first occurs in x at the letter with the index 2,214,965, and its mirror image first occurs in 𝒟(x) at the index 35,870. It also builds L₁₃, R₁₃ and the beginning of κ for b = 6.
- `code/force.c` makes the computations for Theorems 4(a) and 5. As a control, `check.py` counts for D = 3, b = 2, 4, 6, 8 and small heights the states that are not good in another way: it writes down all rows letter by letter, without the maps (4). The counts agree.

## References

- [CH1] J. Cassaigne, R. Henry, *The complexity of smooth words over binary alphabets*, arXiv:2603.10733v6 (preprint, 5 November 2026).
- [CH2] J. Cassaigne, R. Henry, *Smooth sequences over two letters of same parity*, arXiv:2611.38850v2 (preprint, 1 December 2026).
- [DHS] F. Durand, B. Host, C. Skau, *Substitutional dynamical systems, Bratteli diagrams and dimension groups*, Ergodic Theory Dynam. Systems 19 (1999), 953–993.
- [DZ] J. Paglino, *A zero-one law for opposite-parity repeats, and Dekking's conjecture*, in this repository, [structure/dekking-zero-one](../../structure/dekking-zero-one/NOTE.md).
- [H] R. Henry, *Complexité et minimalité pour les substitutions et les mots lisses*, PhD thesis, Aix-Marseille Université, 2026; HAL tel-05785290.
- [PC] J. Paglino, *The first 340 letters of the Kolakoski sequence occur in every long smooth word, and the number of its parity columns*, in this repository, [structure/parity-columns](../../structure/parity-columns/NOTE.md).
- [Q] M. Queffélec, *Substitution Dynamical Systems – Spectral Analysis*, Lecture Notes in Mathematics 1294, Springer, 1987.
- [S] B. Sing, *More Kolakoski sequences*, Integers 11B (2011), A14; arXiv:1009.4061.
- [Sh] B. Shen, *A uniformness conjecture of the Kolakoski sequence, graph connectivity, and correlations*, arXiv:1703.00180v3 (preprint).
- [TA] J. Paglino, *When does crossing a run return? Smooth sequences over {1,b} and the divisibility of b by 2, 4 and 8*, in this repository, [relatives/two-adic](../two-adic/NOTE.md).
