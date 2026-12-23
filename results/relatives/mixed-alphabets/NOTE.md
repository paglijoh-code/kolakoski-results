# Unbalanced smooth words over {1,8}

**Author:** Johnny Paglino

**Abstract.** A sequence over two positive integers {a,b} is smooth if one can pass to its sequence of run lengths again and again without leaving the alphabet. For a+b odd, Cassaigne and Henry conjecture that the set of smooth words is uniformly recurrent and uniquely ergodic, and that no smooth sequence is morphic. This fails over {1,b} for every b divisible by 8. Let x start with b, let its run-length sequence start with 1, and let x equal its second run-length sequence. Then x is morphic and linearly recurrent, and the letter b has in x a uniform frequency below 1/2 (0.46496… for b = 8). This frequency is irrational. Exchanging the letters gives the complementary frequency. The proof is a table of 24 symbols that can be checked by hand. **Nothing follows for {1,2}**, where the conjectures stand, nor for the sequences over {1,b} that equal their own run-length sequence.

**Status.** Proved here. The proof of Theorems 1 and 2 is by hand, except the decimals in Theorem 1(d) and part (v) in §3, which are exact finite computations. An earlier proof of Theorem 1, with 48 symbols and a characteristic polynomial, was checked by an independent AI reader, who also extended it from b = 8 to all multiples of 8. The present text was then read by a blind AI reader, who had only the text, its code and the two preprints. This reader checked the proof by hand, and the table and the numbers with a separate program, and found no error in the mathematics. The repairs of wording that the reader asked for are applied. The lower bound and the irrationality in Theorem 1(c) were added in version 1.3; their short proof was written by one AI reader and checked by another.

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
- *(v) "ℒ(x) is mirror-invariant",* **for b = 8 only:** the word 11 8 1⁸ (81)⁴ 8⁸ 1 8 1 of length 30 occurs in x, and its mirror image does not. This is an exact computation: x has 316 factors of length 30. We did not decide (v) for b = 16, 24, ….
- *(vi) "p_x(n) = Θ(n^ρ) where ρ := log(a+b)/log((a+b)/2)",* p_x(n) being the number of factors of length n: here ρ > 1, but p_x(n) = O(n).
- *(vii) "x is not linearly recurrent"* and *(viii) "x is not morphic":* Theorem 1(a), (b).

[CH1, Conjecture 1.16]: "Over mixed alphabets, every smooth sequence x satisfies ℒ(x) = 𝒞_f^∞, and in particular p_x(n) = p_{𝒞^∞}(n) = p_{𝒞_f^∞}(n)." It fails like (i) of Conjecture 1.21. (It is also Conjecture 7.0.1 of Henry's thesis [H].) The limit |u|_b/|u| → 1/2 over smooth words u, which [CH1, Remark 1.37] calls "conjectured over mixed alphabets", fails by Theorem 2(a).

**What stays open over {1,8k}.** Parts (ii) and (iii) of Conjecture 1.21, that every smooth sequence is uniformly recurrent and has uniform frequencies: x has both properties (Theorem 1(b) and [Q]), x̄ too. For odd k there are also explicit smooth sequences in which both letters have the uniform frequency exactly 1/2 ([structure/odometer-dichotomy](../../structure/odometer-dichotomy/NOTE.md), Proposition 11). We know nothing about the other smooth sequences. Also open is the upper bound in the conjecture that the number of smooth words of length n has the order n^ρ ([CH1, Conjecture 1.19], after Sing); the lower bound is [CH1, Theorem 1.31].

## 4. What is not claimed

- **Nothing about {1,2}.** All conjectures above are untouched for the alphabet {1,2}, and so is Keane's question whether 2 has density 1/2 in the Kolakoski sequence. The example matters there as a test. Over {1,8} the same local rules hold as over {1,2}: runs alternate, one letter is odd and one is even, and exchange of letters and reversal respect the derivative. So a proof that long smooth words over {1,2} are balanced must use a property of {1,2} that {1,8} lacks.
- **Nothing about the Kolakoski sequences over {1,8k},** the two sequences with 𝒟(κ) = κ; x is not one of them. We do not know their frequencies, nor whether they contain all smooth words, as Sing conjectured for mixed alphabets [S]. If one does, it is not uniformly recurrent and has no uniform letter frequencies, by Theorem 2.
- **Other mixed alphabets are open,** among them {1,b} for even b not divisible by 8. We know no such table for {1,4}, and none for {1,2}. A table in which every run of length b returns to its column exists only if 8 divides b ([relatives/two-adic](../two-adic/NOTE.md)); other tables are not excluded.

## 5. Prior work

The conjectures are due to Cassaigne and Henry, who extend conjectures of Dekking for {1,2} and of Sing [S] for mixed alphabets. Their theorems on smooth sequences are not affected. Over two odd or two even letters it is known that the corresponding statements fail: there every smooth sequence is uniformly recurrent, none contains all smooth words, and the sequences with 𝒟(κ) = κ are morphic [CH2, Theorem 1.36, Corollary 1.34, Proposition 1.25]. Over two even letters all letter frequencies are 1/2, over two odd letters they need not be [CH2, Theorem 1.42]. Over {1,b} with b odd, the sequences ℰ((b1)^ω) and ℰ((1b)^ω) are the pair in [CH1, Example 1.18], which avoid the word bb. New here, as far as we know, is an example over a mixed alphabet. We found no earlier counterexample. The search was short: the two preprints, [H], [S], [Sh], the arXiv listing for "Kolakoski" up to November 2026, and a few web searches. Review databases, other theses and citations of the two preprints were not searched systematically.

## 6. Checks

`check.sh` (a few seconds, Python 3, standard library) reads the table from this file and checks, in exact arithmetic: (i) to (iii) of Lemma 1; that M is primitive; the inequality Mr ≤ ℓr for all k, by the signs of the coefficients of polynomials in k−1; the decimals in Theorem 1(d); and the mirror images for b = 8. As an independent control it builds x and 𝒟(x) from their first letters and run lengths alone, and compares them with π(u) and π(v): 1,000,000 letters for b = 8, and 300,000 for b = 16 and 24.

## References

- [CH1] J. Cassaigne, R. Henry, *The complexity of smooth words over binary alphabets*, arXiv:2603.10733v6 (preprint, 5 November 2026).
- [CH2] J. Cassaigne, R. Henry, *Smooth sequences over two letters of same parity*, arXiv:2611.38850v2 (preprint, 1 December 2026).
- [DHS] F. Durand, B. Host, C. Skau, *Substitutional dynamical systems, Bratteli diagrams and dimension groups*, Ergodic Theory Dynam. Systems 19 (1999), 953–993.
- [H] R. Henry, *Complexité et minimalité pour les substitutions et les mots lisses*, PhD thesis, Aix-Marseille Université, 2026; HAL tel-05785290.
- [Q] M. Queffélec, *Substitution Dynamical Systems – Spectral Analysis*, Lecture Notes in Mathematics 1294, Springer, 1987.
- [S] B. Sing, *More Kolakoski sequences*, Integers 11B (2011), A14; arXiv:1009.4061.
- [Sh] B. Shen, *A uniformness conjecture of the Kolakoski sequence, graph connectivity, and correlations*, arXiv:1703.00180v3 (preprint).
