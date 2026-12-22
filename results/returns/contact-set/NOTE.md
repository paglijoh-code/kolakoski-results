# The contact set of the minimal tile-length problem for Kolakoski expansions

**Author:** Johnny Paglino

**Abstract.** Expand a letter 2 by run-length decoding n times, choosing freely at each level which letter the new
runs start with. Let c_n be the least possible length of the result divided by (3/2)^n, and c_* = inf_n c_n. Whether
c_* > 0 is open. The *contact set* ℳ is the set of choice sequences (rays) along which no packing of letters 2 in the
expansion tree does better than the root alone. ℳ is closed and nonempty, every limit of length-minimising rays lies
in it, and a contact whose rows are equidistributed must realise c_*. We prove the following about ℳ.

1. **The self-similar candidate is not a contact.** The unique fixed ray v_f = 112u_f of the return map Ψ is not in
   ℳ: l(u_f) ≥ 1.8813 > 15/8, by a lower-bound function on 27-letter prefixes evaluated in exact integers. No ray
   sharing the first 30 letters of v_f is a contact (Theorem 4.1, computer-assisted).
2. **Where contacts lie.** ℳ ⊆ [1121] ∪ [1211], and up to reflection every contact begins with 11211111, 11211112
   or 11212111 (Theorems 2.1 and 4.1, computer-assisted).
3. **Returns of a contact.** If v = 112u is a contact, then l(u) ≥ 1.275, so the offshoot u is not a contact, and
   l(Φv) ≤ 1.400. The return Φv can be a contact only if v begins 112111122. Along a chain v, Φv, Φ²v, … starting at a
   contact, at most 6 consecutive members lie in [1121], and at most 4 consecutive members are contacts
   (Corollary 4.2).
4. **Contacts with equidistributed rows** have Z_n → c_* (Theorem 5.1).
5. **Discounted contacts.** For β > 3/2 the β-contact set F_β (packings weighted by β^(−depth)) is closed, decreases
   to ℳ as β ↓ 3/2, and has fair measure at least 2(1 − 3/(2β))·E l^β ≥ 1 − 3/(2β). Consequences: if ℳ had m
   points, then for every k some ray differing from every contact within its first k letters has defect at most
   m·2^(−k), so a certificate with a fixed margin must have depth exponential in k; and P(F_β) = O(β − 3/2) along a
   sequence would give c_* > 0 (Theorem 6.1, Corollaries 6.2–6.4).
6. **Numbers.** c_* ≤ c_45 ≤ 41884043·(2/3)^45 < 0.4988177962, hence the fair mean of the packing value is at
   least 2.0047400 (Proposition 6.5, computer-assisted).

Whether ℳ is finite is **open** (Section 7). Nothing here bounds c_* from below.

**Status.** Proved, with Theorems 2.1 and 4.1 and Proposition 6.5 computer-assisted (exact integer arithmetic).
Every statement was refereed blind by one independent referee. The width-27 computation behind Theorem 4.1 was run
by three separately written programs. Theorem 2.1 was refereed in an earlier form (hand proofs and one exhaustive
computation); the single certificate given here was checked by two separately written programs, and Theorem 4.1
reproves the inclusion. All referee repairs are applied, in particular: the
chain bound reads "at most 6 consecutive members lie in [1121]" (Corollary 4.2); the remarks on self-similarity are
limited to chains of consecutive contacts and to the fixed ray of the single map Ψ (Remark 4.3); a claimed converse
of Corollary 6.4 and a heuristic comparison with branching random walks, neither established, are omitted.
Short arguments written for this note that no referee saw are marked *[Not in the refereed version]*.
`check.sh` reruns the computations.

**Disclosure.** Developed with the assistance of AI research tools; all proofs were checked by independent blind
review and all computations rerun.

---

## 1. Setting

**Rows and types.** Letters are 1 and 2; ī = 3 − i, and C exchanges 1 and 2 letter by letter. A *ray* is an
infinite word v = v_0v_1v_2… over {1, 2}; [p] is the cylinder of rays beginning with the finite word p, and
[v|k] = [v_0…v_{k−1}]. For a letter s and a ray v put W_0 = s and let W_{j+1} be the word whose run lengths are the
letters of W_j and whose first run consists of the letter v_j (so the runs alternate v_j, v̄_j, v_j, …). Write
L_j(s, v) = |W_j|; omitting s means s = 2. Each letter x of W_j has as *children* the x letters of the run it
produces in W_{j+1}; this makes the rows the levels of a planar tree. A letter 2 is a *double*, a letter 1 is
*unary*.

The subtree below a letter x of a row is again an expansion of x along a ray, its *type* (x, ray). For finite words
define the crossing maps by g_t(ix) = ī·g_i^t(x) (g_i applied t times), g_t(empty) = empty; each g_t permutes the
words of each length and is compatible with prefixes, so it acts on rays. Write g = g_2 and σ for the shift.

*Lemma 1.1* (conventions). (a) g_t flips letter j of x exactly when L_j(t, x) is odd. (b) The children of the type
(s, v), with v = iu, are (i, u) and, if s = 2, also (i, g_i u); if a letter of a row has type (s, x), the next letter
of the same row has ray g_s(x). (c) The reflection ρ = C∘g is an involution, W_j(2, ρv) is the reversal of W_j(2, v) for
every j, and ρ exchanges [1121] and [1211].

This is the standard bookkeeping of the expansion tree, see `results/returns/packing-ratio/NOTE.md` §1 (there letters
are written as bits b = letter − 1, and the same maps g_i appear). (a): crossing one letter t crosses L_j(t, x) runs at
level j, and each run swaps the colour. (c): the last run of a row has the starting colour exactly when the number of
runs is odd, so complementing after g reverses the row; the first four letters of g(v) are v̄_0, v_1, v_2 and v_3
flipped exactly when v_0 = 1, since L_0, …, L_3 = 1, 2, 2v_0, 3v_0. `code/defs.py` checks (a) and (b) against
literal row expansion for all words of length at most 12, and (c) for all 4096 words of length 12.

**Lengths, packings and contacts.** Put a = 2/3, q = 3/2, Z_n = a^n L_n, and let T be a times the sum over the
children: Tf(s, v) = a·Σ_children f. Then Z_n = T^n 1. Put

  m_n = min_v L_n(2, v),  c_n = a^n m_n,  c_* = inf_n c_n.

A vertex at depth d has weight a^d. A *double antichain* is a set of doubles in the tree, no one below another. With
I = 1 on doubles and 0 on unary types, set l_0 = I, l_{h+1} = max(I, T l_h) and l = sup_h l_h. By induction l_h(t) is
the largest weight of a double antichain of depth at most h in the tree of t (stop at the root, or continue). The
*contact set* is

  ℳ = {v : l(2, v) = 1},

and its members are *contacts*. Writing l(v) for l(2, v), every ray has l(v) ≥ 1.

The quantity c in `results/returns/packing-ratio/NOTE.md` §1 is c_*, and l there is the same packing value.

*Lemma 1.2* (basic facts).
- (a) c_0 = 1, c_1 = 4/3, c_2 = 8/9 and c_{n+1} ≤ c_n for n ≥ 1, so c_* = lim c_n.
- (b) Z_n(t) ≥ c_n·l_h(t) for every type t and n ≥ max(2, h).
- (c) l = max(I, Tl), hence l ≥ Tl ≥ T^n l. l_h(2, ·) depends only on the first h letters of the ray, and l is lower
  semicontinuous.
- (d) Every limit of rays v^(n) with L_n(2, v^(n)) = m_n is a contact. In particular ℳ is closed and nonempty.
- (e) If V is a closed set of rays and l ≥ b on V, then liminf_n min_{v∈V} Z_n(v)/c_n ≥ b.
- (f) ρ preserves every L_n(2, ·) and l(2, ·); it maps ℳ to itself.

*Proof.* (a) The two choices of v_{n−1} give the two complementary words W_n; since L_{n+1} = L_n + #2(W_n), their
next lengths add up to 3L_n. So some choice has L_{n+1} ≤ qL_n, and m_{n+1} ≤ q·m_n. (b) Take a double antichain A
of depth at most h. For n ≥ max(2, h) the rows at depth n below distinct members of A are disjoint, so
Z_n(t) ≥ Σ_{x∈A} a^{|x|} c_{n−|x|} ≥ c_n Σ_{x∈A} a^{|x|}, using (a) and c_0 = 1 ≥ c_n. (c) Pass to the limit in
l_{h+1} = max(I, Tl_h) (finite sums, monotone limits). The rows W_0, …, W_h use v_0, …, v_{h−1} only, and a supremum
of locally constant functions is lower semicontinuous. (d) By (b), l_h(v^(n)) ≤ 1 for n ≥ max(2, h); since l_h is
locally constant this passes to the limit ray, for every h. (e) For b' < b the open sets {l_h > b'} increase with h
and cover the compact set V, so l_h > b' on V for some h, and (b) applies. (f) Lemma 1.1(c): reversing every row is an
isomorphism of planar trees that keeps letters and depths. ∎

**The fair law.** Let U be the law of a type (s, v) with s uniform on {1, 2} and the letters of v independent and
uniform, and P the law of v alone; so U(s = 2, v ∈ E) = P(E)/2. By `results/returns/packing-ratio/NOTE.md` (F3),
E_U[T^j f | F_j] = Z_j·E_U f for f ≥ 0, where F_j is generated by s and v_0, …, v_{j−2}; in particular E_U Z_j = 1 and
E_U Tf = E_U f. Put b = E_U l ∈ [1/2, ∞].

*Lemma 1.3.* b ≥ 1/c_* (read as b = ∞ if c_* = 0).

*[Not in the refereed version: this short proof. The refereed source quotes the stronger identity b = 1/c_* from
earlier work; only the inequality is used below.]* If b = ∞ there is nothing to prove. Otherwise l ≥ Tl and
E_U Tl = E_U l force l = Tl U-almost everywhere, hence l = T^j l a.e. and E_U[l | F_j] = Z_j·b. On an atom of F_j with
s = 2 we have l ≥ 1, so Z_j(2, v)·b ≥ 1 for every v and j ≥ 1. Hence c_j·b ≥ 1 for all j. ∎

## 2. Localisation and the two returns

**Theorem 2.1 (computer-assisted).** ℳ ⊆ [1121] ∪ [1211].

*Proof.* If l_N(2, p) > 1 for a word p with |p| ≥ N, then no ray in [p] is a contact, since l ≥ l_N and l_N is
constant on [p]; and 3^N·l_N is an integer, so the inequality is an integer inequality. `code/cert.txt` and
`code/cert-rest.txt` list 6529 words p with N = |p| ≤ 24. `code/cert_check.py` evaluates 3^N l_N(2, p) from the
literal rows W_0, …, W_N, using Python integers and no crossing tables, and verifies that the listed words exactly
tile each of the 20 cylinders [1^(k−1)2] (4 ≤ k ≤ 18), [2], [122], [1212], [1122] and [1^18]. `code/cover.py`
verifies that these 20 cylinders together with [1121] and [1211] are pairwise disjoint and have total measure 1.
The smallest excess l_N − 1 over all lines is 317/3^17. ∎

The same inclusion follows independently from the width-27 computation of Theorem 4.1.

**The returns.** Let S = [1121]. For v = 112u ∈ S call u the *offshoot* of v, and define the *return*

  Φ(v) = ρ(1·g(u)).

*Lemma 2.2.* For v = 112u and n ≥ 3, L_n(2, v) = L_{n−3}(2, u) + L_{n−2}(2, 1gu), and

  l(v) = max(1, a³·l(u) + a²·l(Φv)).

*Proof.* By Lemma 1.1(b) the children of (2, 112u) are (1, 12u) and (1, g_1(12u)) = (1, 21gu). The first has the
single child (1, 2u), whose only child is the double (2, u); the second has the single child (2, 1gu). So the two
doubles nearest the root are (2, u) at depth 3 and (2, 1gu) at depth 2, and l(1gu) = l(Φv) by Lemma 1.2(f). Apply
Lemma 1.2(c) to the root and the three unary vertices. ∎

*Lemma 2.3.* Φ is a bijection from S onto [11]. For m ≥ 2 it maps each (m+2)-letter cylinder inside S onto an
m-letter cylinder inside [11]. Its inverse Ψ: [11] → S has a unique fixed point v_f, and for m ≥ 2,

  x ∈ S and Φx ∈ [v_f|m]  imply  x ∈ [v_f|m+2].

*[Not in the refereed version: this proof. The refereed source proves the cylinder statement for chains of length
at most 6 by exhaustive enumeration and states the general form.]* Put y = 1gu. By Lemma 1.1(a), letter j of Φv is
C applied to y_j flipped according to the parity of L_j(2, y), which depends on y_0, …, y_{j−2}; and for j ≥ 1,
y_j = (gu)_{j−1} is u_{j−1} = v_{j+2} flipped according to the parity of L_{j−1}(2, u), which depends on
u_0, …, u_{j−3}. Hence letter j of Φv depends only on v_0, …, v_{j+2} and, once v_0, …, v_{j+1} are fixed, is a
bijective function of v_{j+2}. Letter 0 of Φv is 1, and letter 1 is v_3 = 1 on S. This gives the cylinder statement and
the bijection onto [11]. So Ψ maps m-letter cylinders in [11] onto (m+2)-letter cylinders in S ⊆ [11]; it is a
contraction of [11] for the usual 2^(−k) metric, and has a unique fixed point v_f ∈ S. Finally if Φx ∈ [v_f|m], then
x = Ψ(Φx) ∈ Ψ([v_f|m]) = [Ψ(v_f)|m+2] = [v_f|m+2]. ∎

Write v_f = 112u_f. Solving Φ(v) = v letter by letter as in the proof (`code/vf_digits.py`) gives

  u_f = 111122211111211212212112212222122122212121111…  (45 letters),

and the same 45 letters satisfy g(u_f) = 2112u_f letter by letter (second computation in the same program).
`code/defs.py` confirms Φ(v_f) = v_f on its first 38 letters by direct evaluation.

*Corollary 2.4* (the 15/8 test). If v = 112u and l(u) > 15/8, then v is not a contact. Moreover v_f is a contact if
and only if l(u_f) ≤ 15/8.

*Proof.* l(Φv) ≥ 1, so by Lemma 2.2, l(v) ≥ a² + a³·l(u) = 4/9 + (8/27)·l(u), which exceeds 1 exactly when
l(u) > 15/8. At v_f, Lemma 2.2 reads l(v_f) = max(1, (4/9)·l(v_f) + (8/27)·l(u_f)). If l(u_f) ≤ 15/8, then by
induction on h, l_h(v_f) ≤ max(1, (4/9)·1 + (8/27)·(15/8)) = 1 (the finite-depth form of Lemma 2.2 has l_{h−2} and
l_{h−3} on the right). ∎

The ray v_f was the one explicit candidate for a contact with a self-similar structure: by Corollary 2.4 it is a
contact exactly when the single inequality l(u_f) ≤ 15/8 holds, and finite-depth packings do not decide it:
l_40(v_f) = 1 and l_40(u_f) = 1.4756 (`code/hyb.cpp`, exact).

## 3. A lower-bound function for l

Fix a width w. For s ∈ {1, 2} and p ∈ {1, 2}^w start from ψ(1, p) = 0, ψ(2, p) = 1 and repeatedly apply, for
p = iq (so q has w − 1 letters) and e ranging over {1, 2},

  ψ(1, iq) ← max(ψ(1, iq), a·min_e ψ(i, qe)),
  ψ(2, iq) ← max(ψ(2, iq), 1, a·min_e [ψ(i, qe) + ψ(i, g_i(qe))]).

*Lemma 3.1.* Every value ever stored satisfies ψ(s, p) ≤ l(s, v) for every ray v ∈ [p]. This survives rounding the
updates down, updating in place in any order or in parallel, starting from a table of smaller width (extended to
longer prefixes), and stopping at any time. Moreover, for every ray u and every n,

  l(2, u) ≥ a^n·Σ_{x in row n of (2,u)} ψ(type of x),                                          (3.1)

where the ray of the first letter of row n is σ^n u and each later letter has the ray of its predecessor crossed by
the predecessor's letter (Lemma 1.1(b)), each truncated to its first w letters.

*Proof.* The start values are valid since l ≥ 0, and l ≥ 1 on doubles. Suppose all stored values are valid, and let
v ∈ [iq] have letter e in position w (counting from 0). By Lemma 1.1(b) the children of (2, v) are (i, σv) and (i, g_iσv), whose first
w letters are qe and g_i(qe), because g_i is compatible with prefixes. So l(2, v) ≥ max(1, Tl(2, v)) is at least the
new value; the case s = 1 is the same with one child. Rounding down and taking maxima with older valid values keep
validity, and a table of smaller width extended to longer prefixes is valid on the smaller cylinders. (3.1) is
l ≥ T^n l (Lemma 1.2(c)) with each term bounded by ψ. ∎

Validity comes from the start values: a function that merely satisfies ψ ≤ (its own update) need not be a lower
bound.

## 4. The contact set near v_f, and the returns of a contact

Call a w-letter word p a *survivor* if ψ_w(2, p) = 1. Every contact begins with a survivor, by Lemma 3.1.

**Theorem 4.1 (computer-assisted).** At width w = 27, iterated as in `code/psi.cpp` (exact integers in units of
2^(−28), floor rounding):

1. ψ(2, u_f|27) > 15/8. Hence l(u) > 15/8 for every u ∈ [u_f|27], and no ray in [v_f|30] is a contact; in
   particular **v_f ∉ ℳ**. Evaluating (3.1) at n = 17 gives **l(u_f) ≥ 1.8813**.
2. Every survivor lies in [1121] ∪ [1211], and the survivors in [1121] begin with 11211111, 11211112 or 11212111.
   Hence every contact v, or its reflection ρv, begins with one of these three words.
3. For every survivor 112u in [1121], ψ(u) ≥ 1.275 (minimised over the unknown last three letters of u). Hence if
   v = 112u is a contact, then **l(u) ≥ 1.275**, so u ∉ ℳ, and by Lemma 2.2, **l(Φv) ≤ (9/4)(1 − (8/27)·1.275) = 1.400**.
4. For every survivor 112u in [1121] with ψ(1gu) = 1 (minimised over the unknown letters), the survivor begins with
   112111122. Hence a contact v ∈ [1121] with Φv ∈ ℳ lies in [112111122].
5. No survivor in [1121] agrees with v_f in more than 14 letters. Hence no contact in [1121] does.

*Proof.* `code/psi.cpp` runs widths 20, 23, 25 and 27, each warm-started from the previous one, and at width 27 tests
items 1–5 every 25 sweeps, in exact integer comparisons, stopping when all hold. Each item is monotone in the table
(values only increase), so it remains true for every later table. Lemma 3.1 turns each item into the stated property
of l; the 15/8 comparison in item 1 is exact (8·ψ > 15 in integer units), and item 1 at n = 0 excludes [v_f|30] by
Corollary 2.4. ∎

**Checks.** At widths 16 and 18, `psi.cpp` run to convergence and a separate numpy Jacobi iteration
(`code/psi_jacobi.py`, which checks its crossing tables against literal crossing) produce identical tables (4114 and
11238 survivors). At width 27 three separately written programs were run: the bound at n = 0 lies between 1.8776 and
1.8779 in each (any value above 15/8 suffices), the bound at n = 17 is 1.88139 or more, about 1.14% of the 2^27
prefixes survive, the least offshoot bound lies between 1.27511 and 1.27526, and the longest agreement with v_f is
14. Width 26 is not enough (the best bound at u_f was 1.868), nor are exact finite-depth packings
(l_40(u_f) = 1.4756).

**Corollary 4.2 (chains).** Let v_0 ∈ ℳ ∩ [1121] and v_{t+1} = Φ(v_t) while v_t ∈ [1121].
- If v_0, …, v_T all lie in [1121], then T ≤ 5. So at most 6 consecutive members of the chain lie in [1121].
- If v_0, …, v_{k−1} are all contacts with k ≥ 2, then k ≤ 4.

*Proof.* If v_0, …, v_T ∈ [1121] = [v_f|4], then applying Lemma 2.3 T times gives v_0 ∈ [v_f|4 + 2T], and Theorem
4.1(5) gives 4 + 2T ≤ 14. If v_0, …, v_{k−1} are contacts, then v_{k−2} ∈ [112111122] = [v_f|9] by Theorem 4.1(4),
and pulling back k − 2 times gives v_0 ∈ [v_f|9 + 2(k − 2)], so 9 + 2(k − 2) ≤ 14. ∎

By reflection the same holds in [1211] with ρ-conjugated returns.

**Remark 4.3 (scope).** Theorem 4.1 and Corollary 4.2 show that ℳ cannot be infinite through an infinite chain of
consecutive contacts under the two returns v ↦ Φv and v ↦ u, and they exclude v_f, the fixed ray of the single map
Ψ. They do not exclude infinitely many contacts unrelated by returns. Nor do they exclude a contact that reappears
as a deeper descendant of a contact through non-contacts, or the fixed rays of compositions of other inverse branches
of the returns.

## 5. Contacts with equidistributed rows

For a ray v let ν_n be the *row-counting law* at height n: the type of a uniformly chosen letter of W_n(2, v). Then
T^n f(2, v) = Z_n(v)·ν_n(f).

**Theorem 5.1.** Let v ∈ ℳ.
1. ν_n(l_h) ≤ 1/Z_n(v) for all n and h.
2. If ν_{n_i} → U weakly along a sequence n_i → ∞, then Z_{n_i}(v) → c_*. In particular, if the rows of a contact
   are equidistributed for the fair law, then Z_n(v) → c_*.

*Proof.* (1) Z_n(v)·ν_n(l_h) = T^n l_h(v) ≤ l_{n+h}(v) ≤ l(v) = 1. (2) l_h depends on finitely many letters, so
ν_{n_i}(l_h) → E_U l_h, and limsup_i Z_{n_i}(v) ≤ 1/E_U l_h for every h. Letting h → ∞, E_U l_h ↑ b, so
limsup_i Z_{n_i}(v) ≤ 1/b ≤ c_* by Lemma 1.3 (if b = ∞, the limit is 0 = c_*). Conversely Z_n(v) ≥ c_n ≥ c_*. ∎

The hypothesis of part 2 is the passage from the row law of one ray to the fair law; it is not known for any ray.
Theorem 5.1 has no measure hypothesis and applies to a single named ray.

**Proposition 5.2.** ρ maps ℳ to itself without fixed points. So ℳ has an even number of members, at least 2, or
infinitely many.

*Proof.* ρ preserves l (Lemma 1.2(f)), exchanges the disjoint cylinders [1121] and [1211], which contain ℳ
(Theorem 2.1), and ℳ ≠ ∅ (Lemma 1.2(d)). ∎

## 6. Discounted contacts

Fix β > q and put θ = 1 − q/β ∈ (0, 1) and T_β = (q/β)·T, so T_β f = β^(−1)·Σ_children f. Define l^β_0 = I,
l^β_{h+1} = max(I, T_β l^β_h), l^β = sup_h l^β_h, d^β = (I − T_β l^β)_+, and the set of *β-contacts*

  F_β = {v : l^β(2, v) = 1}.

**Theorem 6.1.**
1. l^β(t) is the supremum, over finite double antichains A in the tree of t, of Σ_{x∈A} β^(−|x|). Moreover l^β ≤ l,
   l^β = max(I, T_β l^β) and E_U l^β ≤ 1/θ.
2. l^β = T_β l^β + d^β and E_U d^β = θ·E_U l^β.
3. d^β ≤ 1_{s=2, l^β=1}. Hence P(F_β) ≥ 2θ·E_U l^β ≥ θ, that is P(F_β) ≥ 2(1 − q/β)·E_U l^β ≥ 1 − q/β.
4. F_β is closed, it shrinks as β decreases, and ∩_{β>q} F_β = ℳ. For v ∈ F_β, l_h(2, v) ≤ (β/q)^h for every h.

*Proof.* (1) Induction on h exactly as for l_h. Since β^(−d) ≤ a^d, l^β_h ≤ l_h. Letting h → ∞ in the recursion gives
the fixed-point equation. A double antichain has at most L_n(t) members at depth n, so
Σ_A β^(−|x|) ≤ Σ_n β^(−n) L_n(t) = Σ_n (q/β)^n Z_n(t); with E_U Z_n = 1 and monotone convergence,
E_U l^β ≤ Σ_n (q/β)^n = 1/θ. (2) max(I, y) = y + (I − y)_+ with y = T_β l^β. Since T preserves U-integrals of
nonnegative functions, E_U T_β l^β = (q/β)·E_U l^β, and all terms are finite by (1). (3) If d^β(t) > 0 then I(t) = 1
and T_β l^β(t) < 1, so l^β(t) = 1; and d^β ≤ I ≤ 1. Hence E_U d^β ≤ U(s = 2, l^β = 1) = P(F_β)/2. Combine with (2)
and E_U l^β ≥ E_U I = 1/2. (4) l^β_h(2, ·) depends on h letters, so F_β = ∩_h {l^β_h(2, ·) ≤ 1} is closed; lowering
β raises l^β, so F_β shrinks. For v ∈ F_β and a double antichain A of depth at most h,
Σ_A a^{|x|} = Σ_A (β/q)^{|x|} β^(−|x|) ≤ (β/q)^h·l^β(2, v) = (β/q)^h; maximise over A. If v ∈ F_β for every β > q,
letting β ↓ q gives l_h(2, v) ≤ 1 for all h, so v ∈ ℳ. Conversely l^β ≤ l, and l^β ≥ 1 on doubles, give ℳ ⊆ F_β. ∎

**Corollary 6.2 (contact defect).** Put δ(v) = sup_{h≥1} (1 − l_h(2, v)^(−1/h)) ∈ [0, 1). Then δ is lower
semicontinuous, {δ = 0} = ℳ, and for every t ∈ (0, 1),

  P(δ ≤ t) ≥ 2t·E_U l^{q/(1−t)} ≥ t.

As t → 0 the factor 2·E_U l^{q/(1−t)} increases to 2b ≥ 2/c_* > 4.0094 (Lemma 1.3, Proposition 6.5).

*Proof.* For β = q/(1 − t), (β/q)^h = (1 − t)^(−h), so F_β ⊆ {δ ≤ t} by Theorem 6.1(4). δ is a supremum of locally
constant functions. As β ↓ q, l^β ↑ l pointwise (each finite antichain sum increases to its a-weighted value, and l
is the supremum over finite antichains), so E_U l^β ↑ b by monotone convergence. ∎

**Corollary 6.3 (if ℳ were finite).** Suppose ℳ has exactly m members, and let N_k be the union of their k-letter
cylinders.
- For every k ≥ 1 with m·2^(−k) < 1 there is a ray v ∉ N_k with l_h(2, v) ≤ (1 − m·2^(−k))^(−h) for all h ≥ 0.
- Consequently, a certificate showing l_H(2, v) ≥ 1 + e at a single depth H for all v ∉ N_k must have
  H ≥ ln(1 + e)/(−ln(1 − m·2^(−k))) ≥ (1 − m·2^(−k))·2^k·ln(1 + e)/m.

*Proof.* P(N_k) ≤ m·2^(−k). For t > m·2^(−k), Corollary 6.2 gives P(δ ≤ t) ≥ t > P(N_k), so the compact set
{δ ≤ t} \ N_k is nonempty (N_k is clopen). These sets decrease as t ↓ m·2^(−k), so their intersection is nonempty,
and any v in it has δ(v) ≤ m·2^(−k). For the certificate, 1 + e ≤ (1 − x)^(−H) with x = m·2^(−k), and
−ln(1 − x) ≤ x/(1 − x). ∎

*Scope.* Corollary 6.3 does not contradict finiteness. The bound on l_h grows exponentially in h, so it restricts
only depths up to about 2^k/m. Any certificate at depth H has margin at least 3^(−H), since l_H ∈ 3^(−H)·ℤ; with
e = 3^(−H) the bound only asks H ≳ 0.63k − log₃ m. What it rules out is a fixed margin uniform over the whole
complement of N_k: for example a certificate l_1002 > 41/40 cannot cover that complement once 2^k/m > 1002/ln(41/40),
about 4.06·10⁴, that is once k ≳ 15.3 + log₂ m.

**Corollary 6.4 (a sufficient condition for c_* > 0).** b = lim_{β↓q} E_U l^β ≤ liminf_{β↓q} P(F_β)/(2(1 − q/β)).
So if P(F_β) = O(β − q) along some sequence β ↓ q, then b < ∞ and c_* ≥ 1/b > 0.

*Proof.* The limit is from the proof of Corollary 6.2; the inequality is Theorem 6.1(3); and c_* ≥ 1/b is
Lemma 1.3. ∎

This is a one-sided criterion; we do not know whether its converse holds.

**Proposition 6.5 (computer-assisted).** Expanding a letter 2 along the 44 letters
11211112111111111222121111222112111222211111 gives L_45 = 41884043. Hence

  c_* ≤ c_45 ≤ 41884043·2^45/3^45 = 0.49881779617… < 0.4988177962,  and  b = E_U l ≥ 1/c_* > 2.0047400.

*Proof.* `code/records.py` expands the rows literally and checks both inequalities in exact rationals; the second
follows from Lemma 1.3. It also gives L_44 = 27923048 for 1121111211111111122212111122211222222212221. ∎

These rays were found by a heuristic search and are not claimed to be minimisers. Both are depth-n contacts in the
sense l_n(2, ·) = 1 (`code/hyb.cpp`, exact). The record decrements per level are of order 10⁻⁶ to 10⁻⁵,
so these digits say nothing about whether c_* > 0.

**Remark 6.6 (finite depth sees little).** Let 𝒜_n = {v : l_n(2, v) = 1} ⊇ ℳ. Exactly, P(𝒜_24) = 0.118476, which is
94.8% of P([1121] ∪ [1211]) = 1/8, and every 10-letter cylinder inside [1121] ∪ [1211] meets 𝒜_24 (`code/surv.cpp`).
By contrast the width-27 bound function of Theorem 4.1 leaves only 6 of the 32 eight-letter cylinders inside
[1121] ∪ [1211]: it encodes much deeper packings than any feasible exact depth.

**Remark 6.7 (the only existence principle).** If V is a closed set of rays with liminf_n min_{v∈V} Z_n(v)/c_n = 1,
then V ∩ ℳ ≠ ∅. Indeed, otherwise l > 1 on V, l attains its minimum b > 1 on the compact set V (lower
semicontinuity), and Lemma 1.2(e) gives liminf ≥ b. Lemma 1.2(d) is the case where V is the whole space. Both need
information at infinitely many depths.

## 7. The open question

**Is the contact set ℳ finite?** We do not know. Proposition 5.2 says only that |ℳ| is even, at least 2, or
infinite.

What blocks each answer:
- **Finite.** One would have to show l > 1 on every small cylinder next to each contact, at all scales. A bound
  function of fixed width has a fixed loss (the fair mean of ψ_27 is about 1.79, against b = E_U l > 2.0047), and we
  expect each width to certify only finitely many scales (argued, not proved). What is proved is Corollary 6.3: a
  certificate with a fixed margin needs depth exponential in the scale. The fixed ray v_f, where a self-similar
  argument could have reduced infinitely many inequalities to finitely many, is not a contact (Theorem 4.1).
- **Infinite.** One would need contacts in infinitely many disjoint closed sets. The returns do not supply them
  (Corollary 4.2), finite-depth survival does not (Remark 6.6), and the only existence principle known (Remark 6.7)
  needs control of minima at infinitely many depths. If P(ℳ) > 0, then ℳ would be uncountable, but whether
  P(ℳ) = 0 is not known.

The exact data computed so far are consistent both with ℳ being a single reflection pair and with ℳ being
infinite; we do not lean either way.

## 8. Related work

As far as we can find, neither c_* nor the packing value l nor the contact set has been studied in print. The
nearest published question is Dekking's, quoted in Y.-B. Huang, *Maximal right smooth extension chains*,
arXiv:1012.5617, p. 3: whether |K_i| ∼ α(3/2)^i, where K_i is the expansion of 2 along the alternating ray that
produces the Kolakoski sequence itself. That is a limit along one fixed ray; c_* is the infimum over all rays of the
same normalised length, and is much smaller (c_* < 0.4989, against about 0.87 for Dekking's α with that indexing).

Within this collection, c_* is the constant c of `results/returns/packing-ratio/NOTE.md` (where R = C/c and
Theorem 1 relates c to the fair mean of l), and c_* > 0 would give the shortest expansions the growth rate
λ₋ = 3/2 of `results/structure/dekking-zero-one/NOTE.md` Theorem 11 *[Not in the refereed version: this remark;
it is immediate from m_n ≥ c_*·(3/2)^n]*.

## 9. Reproducing the computations

`./check.sh` rebuilds the C++ programs (g++ with OpenMP) and reruns every check below with `python3 -I` (numpy is
needed for `vf_digits.py`, `psi_jacobi.py` and `records.py`), diffing each output against `expected/`.

| program | what it checks | time |
|---|---|---|
| `vf_digits.py 45` | 45 letters of u_f, from Φ(v) = v and from g(u_f) = 2112u_f | 6 s |
| `defs.py` | Lemma 1.1, Lemma 2.2 (lengths), Φ(v_f) = v_f on 38 letters | 3 s |
| `cover.py`, `cert_check.py` (two lists) | Theorem 2.1 | 12 s |
| `psi small 16`, `psi small 18`, `psi_jacobi.py` | Section 3, two programs agree | 25 s |
| `records.py` | Proposition 6.5 | 3 s |
| `hyb 20 …` | exact l_h on v_f, u_f and the record rays (Corollary 2.4 remark, Proposition 6.5) | < 1 s |
| `surv 24 8` | Remark 6.6 | 3 s |
| `psi cert` (only with `./check.sh --full`) | Theorem 4.1 | about 5 min on 4 cores, 2 GB |

The width-27 run updates in place in parallel, so its sweep count varies slightly between runs; by Lemma 3.1 this
does not affect validity, and its printed output is fixed.

## References

- Y.-B. Huang, *Maximal right smooth extension chains*, arXiv:1012.5617 (preprint), p. 3 (quoting Dekking's
  question).
- J. Paglino, *The packing ratio of the Kolakoski tree*, kolakoski-results, `results/returns/packing-ratio/NOTE.md`
  (§1, fact (F3), Theorem 1).
- J. Paglino, *A zero-one law for opposite-parity repeats, and Dekking's conjecture*, kolakoski-results,
  `results/structure/dekking-zero-one/NOTE.md` (Theorem 11).
