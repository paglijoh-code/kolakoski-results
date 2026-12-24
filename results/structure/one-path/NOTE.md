# One path for all future heights: a condition on the expansion tree of the Kolakoski sequence under which its 2s have a density

**Author:** Johnny Paglino

*Version 1 (24 December 2026).*

**Abstract.** Let K = 1221121221… be the Kolakoski sequence, which starts with 1 and equals its own run-length sequence. Whether the letter 2 has a density in K is open. Expand the second letter of K again and again inside K, and cut each image into pieces of at most two letters, in a binary tree. Let x_t be the largest difference between the biases (#2−#1)/length of the two parts of a cut after t more expansions. We prove: if the sums of x_t over blocks of h consecutive t, squared and added over all blocks after the first, tend to 0 as h → ∞, then 2 has a density in K, and it is 1/2 *if and only if* K is not morphic. It is enough to know this for two kinds of cuts: the middle cuts of all words 22 of K, and the cuts where a letter 1 first becomes a 2. **The condition is not proved**, and nothing follows for Keane's question or Dekking's conjecture. It is implied by the conditions on the worst columns in an earlier note; for nonincreasing sequences it asks for the same rate, o(1/t). The tool does not refer to K: in a finite binary tree one path keeps many weighted sums, one for each future height, small at once, with a bound free of the number of sums and of the depth.

**Status.** All results are proved here by hand. Taken from our notes: finitely many columns make K morphic [RM, Lemma 11]; a morphic K has a parity lock [PL, Theorem A] and then no rational density [PL, Appendix A(iii)]; for Theorem 3 only, [PF, §3, Step 1]. Elementary facts on tiles and columns are quoted from [RM] where they are used. No proof uses a computation. The hypothesis (A) is open.
- *Sources.* Theorem 2 is from one unpublished write-up made with AI research tools, Sections 5 and 6 and the reduction in Section 7 from a second, Lemma 11 and Lemma 13(b) from a third. For each, a second AI reader rebuilt the proofs in the write-up, found no false step and asked for clauses, which are included here.
- *Reading of this text.* An independent blind AI referee read the whole text line by line and rebuilt every proof in it. Sections 3 and 4 were read in an earlier version with another application; only the changes were read again. Most care went to Proposition 8, the order of the choices in Section 6.3, Lemmas 11 to 13 and the proof of Theorem 3. The referee compared the statements quoted from our notes, from [SS] and from [KRR] with their sources, but did not open [De], [Ke], [Sh] and [Sp], and saw only the summary of [Pe]. The referee ran the check script and tested the tree, (5.1), (5.3), the parities in Lemma 11 and the counting of blocks in the proof of Theorem 3 with a separate program. No false step was found. The repairs asked for concern one added reason in Lemma 12, the wording of what Theorem 3 gives, and the status. They were not read again.

**Disclosure.** These results were discovered with AI research tools, directed by the author. For the checking of the proofs see the status.

---

## 1. Setting and results

### 1.1 Notation

One *expansion* of a word over {1,2} replaces each letter by a run of that length, with 1s and 2s in turn; the first letter of the new word is free. E_h(u; y) is the word obtained from u by h expansions with the first letters y₁, …, y_h. A *2-tile* is E_h(2; y), and ψ_h(y) is its bias. The *bias* β(w) of a word is (#2−#1)/length, so its mean letter is (3+β(w))/2.

K is its own expansion with first letter 1. Let P(x) = K₁+…+K_x. The *cut* x ≥ 0 is the place after the first x letters. For U = K(p, q] = K_{p+1}…K_q let U_t = K(P^t(p), P^t(q)] be its t-th image. The *column* of the cut p is c(p) = (K_{P^i(p)+1})_{i≥1}, so U_t = E_t(U; c(p)). The length of a word after one expansion is its letter sum, so

  |U_{t+1}| = |U_t|·(3+β(U_t))/2.                 (1.1)

Facts used throughout: K contains no 111 and no 222. A 2-tile of height h ≥ 3 has at least 2+(4/3)^{h−3} letters [RM, Lemma 1(b)]. The column of the next cut is c(x+1) = g_c(c(x)) with c = K_{x+1}, and g₁, g₂ are bijections on infinite columns [RM, §2 and (6.1)]. *Sign:* for every word u and h ≥ 1, changing only y_h replaces E_h(u; y) by the word with 1 and 2 exchanged, since the run lengths are those of E_{h−1}(u; y); so the bias changes its sign. *Morphic* is meant as in [PL] and [RM].

### 1.2 The tree at cut 1

A *piece* is an occurrence K(p, q] of one of the words 2, 11, 12, 21. The tree has vertices at depths j = 0, 1, 2, …; each vertex carries a piece. The root carries the letter K(1, 2] = K₂ = 2. A vertex with the piece U has as children the pieces of U₁, at the next depth:
- 2 becomes 11 (one child) or 22, cut as 2|2;
- 11 becomes 12 or 21 (one child);
- 12 becomes 122, cut as 12|2, or 211, cut as 2|11;
- 21 becomes 221, cut as 2|21, or 112, cut as 11|2.

A vertex with two children is *binary*, and its cut is a *split*. The pieces at depth j partition U_j for the root U, that is K(P^j(1), P^j(2)] = K(1, N_j] with N_j = P^j(2), since P(1) = 1. As N_j → ∞, every cut x ≥ 1 satisfies x ≤ N_j for all large j. The root expands to K(1, 3] = 22, so *its left child carries the root's piece again.* So the pieces at depth j+1 inside K(1, N_j] are the pieces at depth j, and every letter of K after the first lies in only one piece. The *class* of a vertex is its word together with the column of the cut at its left end. For a vertex V with the piece U = K(p, q], the class determines F_h(V) = β(U_h) for all h, since U_h = E_h(U; c(p)).

For t ≥ 1 let x_t be the supremum of |β(L_t)−β(R_t)| over all splits of the tree, L and R being the two parts; x₀ = 2. For a sequence z = (z_t) of numbers ≥ 0 and h ≥ 1 put

  A(h; z) = Σ_{b≥1} ( Σ_{bh≤t<(b+1)h} z_t )².

The hypothesis, with A(h) = A(h; x), is

> **(A)** A(h) → 0 as h → ∞.

The term b = 1 gives x_h ≤ Σ_{h≤t<2h} x_t ≤ √A(h).

### 1.3 Results

> **Theorem 1.** Suppose that (A) holds. Then the letter 2 has a density in K, and this density is 1/2 if and only if K is not morphic.

The proof rests on a statement about trees. Consider a finite rooted tree in which every inner node v has two children, left and right. It has a *label* r(v) ∈ {0, 1, 2, …}, and labels decrease strictly along every path from the root; they may skip values. It has a number 0 < p_v < 1, and for each h with 1 ≤ h ≤ r(v) a real number g_{v,h}. For a path from the root to a leaf put

  Z_{v,h} = (1−p_v)·g_{v,h} if the path goes from v to the left, and −p_v·g_{v,h} if it goes to the right.

> **Theorem 2 (one path).** Let x = (x_t)_{t≥1} be numbers ≥ 0 and let H ≥ 1 be such that A(h; x) ≤ 1 for all h ≥ H. Put
>
>   ε_h = √A(h; x)·(2620 + 110·log(1/A(h; x))), and ε_h = 0 if A(h; x) = 0.
>
> If |g_{v,h}| ≤ x_{r(v)+h} for all v and h, then there is a path from the root to a leaf such that, for **all** h ≥ H,
>
>   | Σ_{v on the path, r(v) ≥ h} Z_{v,h} | ≤ ε_h.

All logarithms are natural, except log₂. If p_v is taken as the probability of the left child, each sum has mean 0. For a single h a good path is then easy to find. The point is that one path serves all h at once. g_{v,h} and p_v can depend on all earlier decisions. The bound depends only on x.

Two kinds of cuts are enough. Let b_t, t ≥ 1, be the supremum of |β(L_t)−β(R_t)| over **all** words LR = 22 of K, whether they are splits of the tree or not. A *release* is a split 2|11 or 11|2. Its 2 is the first image 2 of the letter 1 of a piece 12 or 21, and its 11 is the image of the other letter of this piece. Let c*_t be the supremum of the gap after t expansions over the releases, and y_t = max(b_t, c*_t). A word is *smooth* if its run lengths, theirs, and so on, are words over {1,2} (end runs may be incomplete). Dekking conjectured that K contains every smooth word [De].

> **Theorem 3 (two kinds of cuts).** If A(h; y) → 0, then (A) holds, and so the conclusion of Theorem 1. If K contains every smooth word, A(h; b) → 0 is enough.

So the hypothesis of Theorem 3 implies (A). We do not know the converse, since b_t is taken over all words 22 of K. The number of shifts used in the proof (Section 7) is not known.

### 1.4 What this does not say

- **(A) is not known for K**, not even x_t → 0. It needs a rate at the *worst* split.
- *Nothing on Keane's question [Ke] or Dekking's conjecture [De] follows*, and a morphic K with an irrational density is not excluded.
- *For nonincreasing sequences the rate is the old one*, o(1/t); see Section 8.
- *No probability on K.* The p_v in Section 5 are shares of letters in one word; they only centre the sums.

### 1.5 Credit

- Theorem 1 has the conclusion of [RM, Theorem 1], which also gives a uniform frequency if K is morphic; its condition (F) is on the worst columns. [RM, Theorem 3] has the same conclusion under two conditions on K only; we know no implication between them and (A). Section 8 compares. The plan of Section 6 follows [RM, §6]. New against [RM] are the one tree of actual words of K, Lemma 7 and Theorem 2.
- The polynomial in Section 4 is the independent-set polynomial at negative arguments, used for the local lemma by Shearer [Sh]. Pair weights in [0,1], the recursion (4.1) and a local lemma for it are in [SS, §§3.1, 4.2]. The choice of a child that keeps a potential good is the method of conditional expectations. Lemma 5 combines the two; we did not find this combination elsewhere. We did not open [Sh] and [Sp]; what is said of them is taken from [SS] and [KRR].
- Balancing games [Sp] have an opponent who sees the past. In discrepancy on trees [KRR, Theorems 15 and 19] the opponent chooses the path; here the path is our choice. The bounds we found there depend on the number of steps, of coordinates or the size of the tree, or are for random signs, with one norm for each step. Here each test has its own bound. Pegden [Pe] has a local lemma for adaptive games, by another extension.
- We did not find Theorems 1–3 or Lemma 5 in the literature. The search was short, and Theorem 2 may be known in another form.

## 2. The idea

Going down one level of the tree, a piece is replaced by one of its parts. At a split with r levels still to go this changes the bias at a fixed final height h by at most x_{r+h}. For r < h this is paid by Σ_{h≤t<2h}x_t. For r ≥ h the side must be chosen so that the errors cancel, for all h at once: Theorem 2. So, under the condition, at every depth below a vertex one piece follows the vertex at all large heights. If the root's biases tend to m ≠ 0, the sign of m fixes the columns of such pieces, and a reset every w levels leaves finitely many columns.

## 3. The cost of the later heights

In Sections 3 and 4 x = (x_t) is as in Theorem 2, and A(h) = A(h; x). For t ≥ 2h with x_t > 0 put

  B_h(t) = Σ_{s=t−h}^{t} x_s, n(h, t) = ⌊log₂(B_h(t)/x_t)⌋ ≥ 0.            (3.1)

> **Lemma 3.** Let h ≥ 1 and A(h) < ∞. Then
> - Σ_{t≥2h} x_t·B_h(t) ≤ 2A(h);                     (3.2)
> - for each n ≥ 0, V_{h,n} := Σ x_t² over all t ≥ 2h with x_t > 0 and n(h, t) = n is at most 2^{1−n}A(h);      (3.3)
> - with W_r = Σ_{1≤j≤r} x_{r+j}·(x_{r+j}/B_j(r+j))², where terms with x_{r+j} = 0 are 0, Σ_{r≥h} x_{r+h}·W_r ≤ 3A(h).   (3.4)

*Proof.* Let z_b = Σ_{bh≤t<(b+1)h}x_t. If bh ≤ t < (b+1)h with b ≥ 2, the interval [t−h, t] lies in the blocks b−1 and b. So these t contribute at most z_b(z_{b−1}+z_b) ≤ ½z_{b−1}²+(3/2)z_b² to (3.2). The sum over b ≥ 2 is at most 2A(h).

If n(h, t) = n, then x_t ≤ 2^{−n}B_h(t). So (3.3) follows from (3.2).

(3.4): split W_r into the terms with j ≤ h and those with j > h. In the first part drop the squared quotient, which is at most 1. For t = r+h, Σ_{1≤j≤h}x_{r+j} ≤ B_h(t). So by (3.2) the first part contributes at most 2A(h).

In the second part put s = r+h and t = r+j. Then 2h ≤ s < t, and (s, t) determines r and j. B_j(t) is the sum of x_k over r ≤ k ≤ t, so it is at least L_s := Σ_{k=s}^{t}x_k. Fix t with x_t > 0. For s < t we have L_s ≥ L_{s+1} ≥ x_t and L_s−L_{s+1} = x_s. So

  Σ_{2h≤s<t} x_s/L_s² ≤ Σ_{2h≤s<t} (1/L_{s+1}−1/L_s) ≤ 1/L_t = 1/x_t.

The contribution of t is x_t·Σ_s x_s·(x_t/B_j(t))² ≤ x_t³/x_t = x_t². The sum over t > 2h is at most Σ_{t≥h}x_t² ≤ A(h). ∎

## 4. Proof of Theorem 2

### 4.1 A polynomial

Let E be a finite set and w_{ij} = w_{ji} ∈ [0,1] for i ≠ j in E. For z ∈ [0,∞)^E and S ⊆ E put

  Q_S(z) = Σ_{J⊆S} (−1)^{|J|}·Π_{i∈J}z_i·Π_{{i,j}⊆J}w_{ij}, Q_∅ = 1.

Let z·w_i be the vector with the entries z_kw_{ik}. The sets J with and without i give, for i ∈ S,

  Q_S(z) = Q_{S∖i}(z)−z_i·Q_{S∖i}(z·w_i).                  (4.1)

Call z *good* on E if Q_S(z) > 0 for all S ⊆ E. Inequalities between vectors are meant entry by entry.

> **Lemma 4.** (a) If z is good and 0 ≤ z′ ≤ z, then z′ is good, and Q_S(z′) ≥ Q_S(z) for all S.
> (b) If z(θ), 0 ≤ θ ≤ 1, is continuous with values in [0,∞)^E, z(0) is good, and Q_E(z(θ)) > 0 for all θ, then z(1) is good.

*Proof.* (a) Induction on |S|. By (4.1), Q_S is affine in z_i with slope −Q_{S∖i}(z·w_i). At a point z″ with 0 ≤ z″ ≤ z this slope is negative, by the induction hypothesis for S∖i and z″·w_i ≤ z. So Q_S does not increase in any coordinate on the box between 0 and z.

(b) Otherwise let θ* be the first θ at which some Q_S(z(θ)) is 0. For θ < θ* the vector z(θ) is good, so by (4.1) and (a) Q_{S∪i}(z(θ)) ≤ Q_S(z(θ)) for i ∉ S. By continuity this holds at θ*. Here S ≠ ∅, as Q_∅ = 1. Add the elements of E∖S, if there are any, one after another: Q_E(z(θ*)) ≤ Q_S(z(θ*)) = 0, a contradiction. ∎

### 4.2 Many tests with different sizes

> **Lemma 5.** Let R be a finite set of positive integers and I a finite set of *tests*. Let b_{ri} ≥ 0 and v_{ri} = 16b_{ri} ≤ 1 for r ∈ R, i ∈ I. Let 0 < ρ_i ≤ 1/8 and
>
>   U_r = Σ_i ρ_iv_{ri} ≤ 1/100 for all r ∈ R.
>
> Take a tree as in Section 1.3 with labels in R and, at each inner node v with label r, real numbers u_{v,i} with |u_{v,i}| ≤ b_{ri}. Let X_v = 1−p_v if the path goes to the left and X_v = −p_v if it goes to the right. Then there is a path such that for **all** i ∈ I
>
>   Σ_{v on the path} u_{v,i}X_v ≤ log(1/ρ_i)+4·Σ_{r∈R}v_{ri}U_r+Σ_{r∈R}b_{ri}².            (4.2)

*Proof.* Let E = R ∪ I (disjoint union), w_{ri} = 1−v_{ri} for r ∈ R and i ∈ I, and w = 1 for all other pairs. Put α = 1/4. The start vector is z_r = 1/5 for r ∈ R, and for i ∈ I

  z_i = ρ_i·exp(−4Σ_{r∈R}v_{ri}U_r)·Π_{r∈R}(1+αv_{ri})^{−1}.               (4.3)

*The start vector is good.* We show, by induction on the number of tests in S: for all 0 ≤ z′ ≤ z, Q_S(z′) > 0, and Q_S(z′) ≥ (1−ρ_i)Q_{S∖i}(z′) for each test i ∈ S. If S has no test, Q_S(z′) = Π_{r∈S}(1−z′_r) > 0. Let i ∈ S be a test and T = S∖i. By (4.1) we have to compare Q_T(z′·w_i) with Q_T(z′). The vector z′·w_i arises from z′ by multiplying the entries z′_r, r ∈ R∩T, by 1−v_{ri}. Do this for one r after another. By (4.1) each step multiplies Q_T by

  1+v_{ri}·y/(1−y), where y = z′_r·Q_{T∖r}(z′·w_r)/Q_{T∖r}(z′)

for the present vector z′. Passing from z′ to z′·w_r multiplies the entries of the tests j ∈ T by 1−v_{rj}. By (4.1) and the induction hypothesis (Q_{S′}(z′) ≥ (1−ρ_j)Q_{S′∖j}(z′)), one such step multiplies the polynomial by at most 1+v_{rj}ρ_j/(1−ρ_j) ≤ 1+(8/7)v_{rj}ρ_j. So y ≤ (1/5)·exp(8U_r/7). The function y/(1−y) of u = U_r, with y = (1/5)e^{8u/7}, is 1/4 at u = 0, and its derivative (8/7)y/(1−y)² is less than 4 for u ≤ 1/100. So y/(1−y) ≤ α+4U_r, and

  Q_T(z′·w_i) ≤ Q_T(z′)·Π_r(1+(α+4U_r)v_{ri}) ≤ Q_T(z′)·Π_r(1+αv_{ri})·exp(4v_{ri}U_r).

With z′_i ≤ z_i and (4.3), z′_iQ_T(z′·w_i) ≤ ρ_iQ_T(z′). Now (4.1) gives the claim for S.

*One step.* Go through the labels r ∈ R in decreasing order, and down the tree at the same time. Suppose that z is good on E′, where E′ consists of I and of the labels in R from r downwards, and that z_r = 1/5. Let T = E′∖r. Put v_i = v_{ri} for i ∈ I and v_k = 0 for k ∈ T∩R.

For numbers s_i ≥ −1, i ∈ T, multiplying out gives

  Q_T((z_i(1+s_i))_i) = Σ_{J⊆T}(−1)^{|J|}·R_J·Π_{i∈J}s_i, R_J = Π_{i∈J}z_i·Π_{{i,j}⊆J}w_{ij}·Q_{T∖J}((z_kΠ_{i∈J}w_{ik})_k) ≥ 0.   (4.4)

R_J ≥ 0 holds by Lemma 4(a). With s = −v this gives Q_T(z·w_r) = Σ_J R_JΠ_{i∈J}v_i. As Q_{E′}(z) > 0, (4.1) gives Q_T(z) > (1/5)·Q_T(z·w_r), that is

  R_∅ > α·Σ_{J≠∅}R_J·Π_{i∈J}v_i.                       (4.5)

Suppose first that the path stands at an inner node with label r. Write p, u_i for p_v, u_{v,i}. Let c = Σ_{i∈I}R_{{i}}(1+αv_i)u_i. Go to the left if c ≤ 0, and to the right if c > 0. Then cX ≤ 0. Change z_i to z_i(1+αv_i)(1+u_iX) for i ∈ I, along the segment

  s_i(θ) = θ·[αv_i+(1+αv_i)u_iX], 0 ≤ θ ≤ 1.

As |u_iX| ≤ v_i/16, |s_i| ≤ v_i(1/4+5/64) ≤ v_i/2. In (4.4) the terms with |J| = 1 add up to −Σ_iR_{{i}}s_i ≥ −αΣ_iR_{{i}}v_i, by the choice of the child. A term with |J| ≥ 2 is at least −R_J·2^{−|J|}Πv_i ≥ −αR_JΠ_{i∈J}v_i. So by (4.5) Q_T stays positive on the segment. By Lemma 4(b) the new vector is good on T. Since 1+t ≥ exp(t−t²) for |t| ≤ 1/16, it stays good by Lemma 4(a) if we replace the factor 1+u_iX by exp(u_iX−b_{ri}²).

If the path does not stand at an inner node with label r, because the label is skipped or the path has reached a leaf, multiply z_i by 1+αv_i only. This is the same argument with u = 0. In both cases the entries for the smaller labels remain 1/5.

*End.* After all labels the vector is good on I. So z_i = 1−Q_{{i}}(z) < 1 for each test. The factors 1+αv_{ri} have cancelled, and by (4.3) the final value is

  z_i = ρ_i·exp(−4Σ_rv_{ri}U_r+Σ_{v on the path}(u_{v,i}X_v−b_{r(v)i}²)).

Take logarithms. ∎

The numbers b_{ri} and ρ_i are fixed before the path is chosen. Everything else may depend on the node.

### 4.3 The choice of the tests

*Proof of Theorem 2.* A node with label 0 has no numbers g_{v,h}, and it is the last inner node of its path; choose any child there, and cut the tree off at such nodes for the use of Lemma 5. Labels r < H do not occur in the sums with h ≥ H, so any child will do there too. Let L be the largest label. If H ≤ L, use the labels R = {1, …, L} and one test i = (h, n, σ) for each h with H ≤ h ≤ L and A(h) > 0, each n ≥ 0 and each sign σ = ±1, if the *class*

  {r : h ≤ r ≤ L, x_{r+h} > 0, n(h, r+h) = n}

is not empty. These are finitely many tests. If A(h) = 0, all g_{v,h} with r(v) ≥ h are 0, and nothing is to be shown. Put

  λ_{h,n} = 2^{n/2}/(64√A(h)), ρ_i = 2^{−10−3n}√A(h), u_{v,i} = σλ_{h,n}g_{v,h}, b_{ri} = λ_{h,n}x_{r+h}

for r = r(v) in the class of (h, n), and u_{v,i} = b_{ri} = 0 for the other r.

*The hypotheses of Lemma 5.* Since A(h) ≤ 1, ρ_i ≤ 2^{−10}. In the class, (3.2) gives x_{r+h}² ≤ 2^{−n}x_{r+h}B_h(r+h) ≤ 2^{1−n}A(h). So v_{ri} = 2^{n/2}x_{r+h}/(4√A(h)) ≤ √2/4 < 1. For each r and h there is at most one n, and there are two signs. So

  U_r = Σ_h 2·2^{−10−3n}·2^{n/2}·x_{r+h}/4 = 2^{−11}·Σ_h 2^{−5n/2}x_{r+h}, with n = n(h, r+h) and H ≤ h ≤ r.

As 2^{−n} < 2x_{r+h}/B_h(r+h), we have 2^{−5n/2} ≤ 2^{−2n} ≤ 4(x_{r+h}/B_h(r+h))², and so U_r ≤ 2^{−9}W_r. If r < H, then U_r = 0. If r ≥ H, then W_r ≤ Σ_{r<t≤2r}x_t. These t lie in the blocks 1 and 2 of A(r), so W_r ≤ √(2A(r)) ≤ √2, and U_r ≤ √2/512 < 1/100.

*The three costs.* Take the path of Lemma 5. Fix h and n and use (4.2) for both signs, divided by λ = λ_{h,n}. The sum of Z_{v,h} over the nodes on the path with labels in the class is at most

  λ^{−1}log(1/ρ)+64·Σ_{r in the class}x_{r+h}U_r+λV_{h,n}

in absolute value, since 4v_{ri} = 64λx_{r+h}. Now add over n. The labels r ≥ h with x_{r+h} > 0 are divided into the classes, and the other terms are 0.
- First: 64√A(h)·Σ_{n≥0}2^{−n/2}[(10+3n)log 2+½log(1/A(h))]. Here Σ2^{−n/2} < 3.4143 and Σn2^{−n/2} < 8.2427. So this is at most √A(h)·(2611.7+109.3·log(1/A(h))).
- Second: at most 64·2^{−9}·Σ_{r≥h}x_{r+h}W_r ≤ 3A(h)/8, by (3.4).
- Third: by (3.3), λ_{h,n}V_{h,n} ≤ 2^{−n/2}√A(h)/32. The sum is at most 0.11·√A(h).

As A(h) ≤ √A(h), the total is at most ε_h. ∎

## 5. The tree at cut 1

From now on x is the sequence of Section 1.2, and (A) is assumed only where this is said. For a vertex V with the piece U let F_h(V) = β(U_h). Let M_h = F_h(root) = β(K(1, N_h]).

> **Lemma 6 (telescoping).** If W is exactly w levels below V, then for h ≥ 0
>
>   |F_h(W)−F_{h+w}(V)| ≤ Σ_{h≤i<h+w} x_i.                      (5.1)
>
> Moreover |M_{h+1}−M_h| ≤ x_h for h ≥ 0.                         (5.2)

*Proof.* Let V = V₀, V₁, …, V_w = W be the path. If V_i has one child, the (h+w−i)-th image of its piece is the (h+w−i−1)-th image of the piece of V_{i+1}, so F does not change. If V_i is binary, the (h+w−i)-th image of its piece is the union of the (h+w−i−1)-th images of the two parts. So its bias is a weighted mean of their biases, which differ by at most x_{h+w−i−1}. Add over i < w. For (5.2) use w = 1 at the root: its left child has the root's piece, so F_h of the left child is M_h. ∎

So for fixed W at depth w, |F_h(W)−M_h| ≤ 2Σ_{h≤i<h+w}x_i.     (5.3)

**The shares.** Fix V and w ≥ 1. A binary vertex v exactly i < w levels below V gets the *label* r = w−i−1. For h ≥ 0 let g_h be the bias of the (r+h)-th image of the left part minus that of the right part, and π_h the share of the letters of the left part among both, in these images. Pieces have positive length, so 0 < π₀ < 1. Passing from F_{r+h+1}(v) to F_{r+h} of the child changes the bias by

  (1−π_h)g_h (left) or −π_hg_h (right).                   (5.4)

F_h(W)−F_{h+w}(V) is the sum of these changes on the path, and |g_h| ≤ x_{r+h}.

> **Lemma 7.** For h ≥ 1, |π_h−π₀| ≤ (1/8)·Σ_{0≤i<h}x_{r+i}. On every path from V down w levels, the sum of |π_h−π₀|·|g_h| over the binary vertices with labels r ≥ h is at most A(h)/4.

*Proof.* Let L and R be the two parts. By (1.1)

  log(π_{i+1}/(1−π_{i+1}))−log(π_i/(1−π_i)) = log(3+β(L_{r+i}))−log(3+β(R_{r+i})).

The logarithm has slope at most 1/2 on [2, 4], so the right side is at most x_{r+i}/2 in absolute value. The function that takes log(π/(1−π)) to π has slope at most 1/4. This gives the first claim. So |π_h−π₀|·|g_h| ≤ (1/8)·x_{r+h}·Σ_{0≤i<h}x_{r+i}. Let z_b = Σ_{bh≤t<(b+1)h}x_t. If bh ≤ r < (b+1)h with b ≥ 1, then r+h is in block b+1, and the r+i are in the blocks b and b+1. Each label occurs at most once on a path. So the sum is at most (1/8)Σ_{b≥1}z_{b+1}(z_b+z_{b+1}) ≤ (1/8)·2A(h). ∎

> **Proposition 8 (one piece for all heights).** Suppose that H ≥ 1 is such that A(h) ≤ 1 for all h ≥ H. Put δ_h = √A(h)·(2622+110·log(1/A(h))), and δ_h = 0 if A(h) = 0. Then for every vertex V and every w ≥ 0 there is a vertex W exactly w levels below V such that
>
>   |F_h(W)−F_{h+w}(V)| ≤ δ_h for all h ≥ H.                      (5.5)

*Proof.* For w = 0 take W = V. Otherwise take the vertices at most w levels below V and omit those with one child, joining each remaining vertex to the next binary vertex or vertex at depth w below it. This is a tree as in Section 1.3, with the labels r, p_v = π₀ and, for h ≤ r, g_{v,h} = g_h; |g_{v,h}| ≤ x_{r(v)+h}. Take the path of Theorem 2, and let W be its end. Let h ≥ H. Write the change (5.4) at a label r ≥ h as Z_{v,h}+(π₀−π_h)g_h. The sum of the Z_{v,h} is at most ε_h, by Theorem 2, and the sum of the other terms at most A(h)/4, by Lemma 7. The changes at labels r < h are at most x_{r+h}, with distinct r+h in [h, 2h), together at most √A(h). As A(h) ≤ √A(h), the total is at most ε_h+(5/4)√A(h) ≤ δ_h. ∎

> **Lemma 9 (signs fix the class).** Let h₀ ≥ 1, and let V be a vertex with F_h(V) ≠ 0 of one sign σ for all h ≥ h₀. Then the class of V is determined by its word, the first h₀−1 letters of its column and σ. So such vertices have at most 4·2^{h₀−1} classes for each σ.

*Proof.* Let u be the word and y the column. For h ≥ h₀ the letters y₁, …, y_{h−1} and the sign rule of Section 1.1 leave one choice of y_h with σβ(E_h(u; y)) > 0. ∎

## 6. Proof of Theorem 1

From now on assume (A), and let H be as in Proposition 8. Then Σ_{h≤t<2h}x_t → 0, δ_h → 0, and for each constant C

  Σ_{h≤t≤Ch} x_t → 0 as h → ∞,                       (6.0)

since [h, Ch] is covered by at most log₂C+1 intervals [n, 2n) with n ≥ h.

### 6.1 The biases of the root converge

By (5.2), M_{h+1}−M_h → 0, so the cluster values of (M_h) form a closed interval. An interval with only finitely many points outside (−κ, κ), for every κ > 0, is one point. So it suffices to show this finiteness.

Let κ > 0, and choose h_κ ≥ H with δ_h < κ for all h ≥ h_κ. Let m be a cluster value with |m| ≥ κ, and M_j → m along a sequence of j. Proposition 8 at the root with w = j gives a vertex W_j at depth j with |F_h(W_j)−M_{h+j}| ≤ δ_h for h ≥ H. Pass to a subsequence along which the word of W_j is constant, u, and its column converges letter by letter to y. For fixed h, M_{h+j}−M_j → 0 by (5.2), so M_{h+j} → m. Hence

  |β(E_h(u; y))−m| ≤ δ_h for all h ≥ H.                      (6.1)

So for h ≥ h_κ these biases have the sign of m and are not 0. By the argument of Lemma 9, (u, y) is determined by u, y₁…y_{h_κ−1} and the sign of m, and by (6.1) (u, y) determines m. So at most 2·4·2^{h_κ−1} cluster values have |m| ≥ κ. **Let m = lim M_h.**

### 6.2 The density

> **Lemma 10.** The letter 2 has the density (1+m)/2 in K.

*Proof.* Let N_H < N ≤ N_{H+1} with H large, and k = ⌊(H+1)/4⌋. The vertices at depth H+1−k have pieces whose k-th images partition K(1, N_{H+1}]. Each has at most 2^{k+1} letters. By (5.1) at the root with h = k, each has a bias within Σ_{k≤i≤H}x_i of M_{H+1}, and this is o(1) by (6.0). K(1, N] is the union of some of these blocks and a part of one more. So the difference #2−#1 in K₁…K_N is m·N+o(N)+O(2^{H/4}). As N > N_H ≥ 2+(4/3)^{H−3} and 2^{1/4} < 4/3, the last term is o(N). ∎

### 6.3 If m ≠ 0, K has finitely many columns

Let m ≠ 0 and d = |m|. The choices are made in this order.
- H₀ ≥ H with δ_h ≤ d/8 and |M_h−m| ≤ d/8 for all h ≥ H₀. Call a vertex V *good* if |F_h(V)−m| ≤ d/2 for all h ≥ H₀. **The root is good.**
- By Lemma 9 the good vertices have finitely many classes. F_h depends only on the class. Take one good vertex of each class. By (5.3) and M_h → m there is H₁ ≥ H₀ such that |F_h(V)−m| ≤ d/8 for **all** good V and all h ≥ H₁. For the root this is |M_h−m| ≤ d/8 for h ≥ H₁.
- w ≥ H₁ with Σ_{h≤i<2h}x_i ≤ d/8 for all h ≥ w.

No choice depends on a later one.

*Claim.* For every j ≥ 0: (i) every vertex V at depth jw has |F_h(V)−m| ≤ 3d/8 for all h ≥ w; (ii) if j ≥ 1, every vertex U at depth (j−1)w has a good vertex exactly w levels below it.

*Proof.* (i) for j = 0 is the case of the root in the choice of H₁, as w ≥ H₁. Suppose (i) for j, and let U be at depth jw. Proposition 8 gives W exactly w levels below U with |F_h(W)−F_{h+w}(U)| ≤ δ_h ≤ d/8 for h ≥ H₀. As h+w ≥ w, (i) gives |F_{h+w}(U)−m| ≤ 3d/8. So |F_h(W)−m| ≤ d/2 for h ≥ H₀, and W is good. This is (ii) for j+1. Now let V be any vertex exactly w levels below U, and h ≥ w. By (5.1), F_h(V) and F_h(W) are both within Σ_{h≤i<h+w}x_i ≤ d/8 of F_{h+w}(U), and |F_h(W)−m| ≤ d/8 since h ≥ H₁ and W is good. So |F_h(V)−m| ≤ 3d/8. This is (i) for j+1. ∎

*Finitely many columns.* Let j ≥ 1 and U at depth (j−1)w. The pieces exactly w levels below U fill U_w, a word of at most 2^{w+1} letters, and by (ii) one of them is good. Every cut x of U_w is within 2^{w+1} of the left cut z of this good piece. So c(x) arises from c(z) by at most 2^{w+1} maps g₁, g₂ or their inverses. c(z) is one of finitely many columns, those of the good classes. Hence the cuts of U_w have their columns in one finite set S, which does not depend on j or U. The words U_w for the vertices U at depth (j−1)w fill K(1, N_{jw}], and N_{jw} → ∞. So every cut x ≥ 1 has its column in S, and the cut 0 adds one more. **The set of all columns of K is finite.** Then K is morphic [RM, Lemma 11], see also [PL, §3].

### 6.4 End of the proof

By Lemma 10 the density exists, and it is (1+m)/2. If it is not 1/2, then m ≠ 0 and K is morphic by Section 6.3. Conversely, let K be morphic. Then K has a parity lock [PL, Theorem A], and the density, which exists, is irrational [PL, Appendix A(iii)]. So it is not 1/2. ∎

*Where K enters.* No 111 (lengths, the list of pieces); P(1) = 1 and K₂K₃ = 22 (the root is its own left child); two letters (a sign fixes a letter of a column); 3/2 is not an algebraic integer (irrationality). Theorem 2 does not refer to K. Over {1,3} the pieces fail, and we claim nothing there.

## 7. Two kinds of cuts are enough

**Waits.** Let a letter 1 of K stand after the cut p. It *waits k steps*, 0 ≤ k ≤ ∞, if its images after 1, …, k steps are the letter 1 and, for k < ∞, its image after k+1 steps is the letter 2.

> **Lemma 11 (bounded waits).** If K misses a smooth word, there is E₀ ≥ 1, depending only on K, such that every letter 1 of K with a finite wait k has k < E₀.

*Proof.* The letter after the cut P(y) is 1 if y is even and 2 if y is odd. So p, P(p), …, P^{k−1}(p) are even and P^k(p) is odd. As long as the image of the 1 is one letter, P^i(p+1) = P^i(p)+1, for i ≤ k. So p+1, P(p+1), …, P^{k−1}(p+1) are odd and P^k(p+1) is even. By [PF, §3, Step 1] there is E₀ such that every cut m ≥ 1 with m, P(m), …, P^{E₀−1}(m) all odd has P^i(m) odd for all i. (Otherwise K would contain arbitrarily long beginnings of K with 1 and 2 exchanged, and then K would contain every smooth word, against the assumption.) With m = p+1 this gives k < E₀. ∎

> **Lemma 12 (a shed).** Let a split 12|2 or 2|21 have the parts L and R, and let k be the wait of the letter 1 in it. For t ≥ 3:
> - if k ≤ t−2, then |β(L_t)−β(R_t)| ≤ b_t+Σ_{1≤j≤k}b_{t−j}+c*_{t−k−1};
> - if k ≥ t−1, then |β(L_t)−β(R_t)| ≤ b_t+5·(3/4)^t.

*Proof.* Take 12|2; the case 2|21 is the same read from right to left. The left part is L = 12 = 1·2⁽⁰⁾, and the right part is a 2 such that 2⁽⁰⁾R is a word 22 of K. This 22 is not a split of the tree, since its letter 2⁽⁰⁾ lies in the piece L (Section 1.2). This is why b_t is taken over all words 22 of K. So |β(2⁽⁰⁾_t)−β(R_t)| ≤ b_t. The bias of L_t lies between those of 1_t and 2⁽⁰⁾_t, and

  |β(L_t)−β(2⁽⁰⁾_t)| = (|1_t|/|L_t|)·|β(1_t)−β(2⁽⁰⁾_t)|.

*k ≥ t−1.* Then 1_t is one letter, and |L_t| ≥ 3+(4/3)^{t−3}. So the right side is at most 2(3/4)^{t−3} ≤ 5(3/4)^t.

*k ≤ t−2.* While the image of the 1 is a 1, it is a complete run, so the 2 next to it becomes 22. The 1 and the near 2 form the next piece 12 of the tree. Let 2⁽ⁱ⁾ be the near 2 after i steps, i ≤ k. The (t−i+1)-th image of 2⁽ⁱ⁻¹⁾ consists of the (t−i)-th images of 2⁽ⁱ⁾ and of the other 2, so its bias is within b_{t−i} of that of 2⁽ⁱ⁾. Hence |β(2⁽⁰⁾_t)−β(2⁽ᵏ⁾_{t−k})| ≤ Σ_{1≤i≤k}b_{t−i}. In the next step the 1 becomes a letter 2 and 2⁽ᵏ⁾ becomes 11: the piece splits as 2|11, a release. Both have t−k−1 ≥ 1 steps to go, and their images are 1_t and the image (2⁽ᵏ⁾)_{t−k}. So |β(1_t)−β(2⁽ᵏ⁾_{t−k})| ≤ c*_{t−k−1}. Add. ∎

**When K contains every smooth word.** Let e_m, m ≥ 0, be the largest difference |ψ_{m+1}(y)−ψ_{m+1}(Cy)| over *all* columns y of height m+1, where Cy is y with 1 and 2 exchanged.

> **Lemma 13.** (a) For h ≥ 1, x_h ≤ 13·(e_{h−1}+e_h+e_{h+1}) and b_h ≤ e_{h−1}. (b) If K contains every smooth word, b_h = e_{h−1}.

*Proof.* (a) Put η_h = e_{h−1}. Let y be the first h letters of the column at the left end of a part. A part 2, 11, 12 or 21 is the expansion of a 2 by 0, 1, 2 or 2 steps. So its h-th image is a 2-tile with column y, 1y, 11y or 12y. By [RM, (2.3)] its bias differs from ψ_h(y) by at most η_{h+2}+3η_{h+1}+2η_h, and not at all for the part 2. In each of the five divisions one part is 2, and the left part has at most two letters. Crossing a letter changes ψ_h(y) by at most 5η_h+5η_{h+1}+2η_{h+2} [RM, (2.4)]. So x_h ≤ 12η_h+13η_{h+1}+5η_{h+2}.

For b_h, let 22 stand at the cuts z, z+1, z+2, and let y be the first h letters of c(z+1). The right 2 has the bias ψ_h(y). In each row below, the letters on the two sides of the image of the cut z+1 are different, since images of letters are complete runs. So the left 2, read backwards, is a 2-tile with the column Cy, and b_h ≤ e_{h−1}.

(b) Let y be any word of length h. Take a two-sided smooth sequence with a 22 and expand it h times, so that the letters right of the image of the middle cut are y₁, …, y_h. In the last row take a finite window around this cut so long that, row by row upwards, it contains the complete runs that spell a window of the row above, with one more letter at each end, up to the word 22. This window is a smooth word, so it occurs in K. K is its own sequence of run lengths, so each window above it is again a word of K. At the top there is a 22 of K whose middle cut has a column beginning with y. So b_h ≥ |ψ_h(y)−ψ_h(Cy)| for every y. ∎

*Proof of Theorem 3.* Let K miss a smooth word, E₀ as in Lemma 11 and D = max(E₀, 2). Let t > D. A split 2|2 costs at most b_t, a release at most c*_t. In a shed with k ≤ t−2 the wait is finite, so k ≤ D−1 and all indices in Lemma 12 lie in [t−D, t]. So

  x_t ≤ Σ_{0≤j≤D} y_{t−j}+5·(3/4)^t for t > D.                       (7.1)

If K contains every smooth word, Lemma 13 gives

  x_t ≤ 13·(b_t+b_{t+1}+b_{t+2}) for t ≥ 1.                         (7.2)

Put D = 2 in this case. In both cases, for t > D, x_t is at most a sum of fixed shifts z_{t+i}, |i| ≤ D, of z = y or z = b, plus r_t = 5(3/4)^t. Let k > 2D and m = ⌊k/2⌋. The intervals [jk+i, (j+1)k+i), j ≥ 1, begin at m or later and have k ≤ 2m+1 terms, so each meets at most three of the blocks [bm, (b+1)m), b ≥ 1; each such block has fewer than k terms and meets at most two of the intervals. By Cauchy–Schwarz A(k; (z_{t+i})_t) ≤ 6·A(m; z) → 0. Also A(k; r) ≤ (Σ_{t≥k}r_t)² → 0. √A(k; ·) satisfies the triangle inequality, and A(k; ·) for k > 2D uses only terms with t > D. So A(k; x) → 0. ∎

**Remarks.** (1) If K contains every smooth word, then e_{t−1} = b_t ≤ y_t, and by Lemma 13(a) c*_t ≤ x_t ≤ 13(e_{t−1}+e_t+e_{t+1}). So then A(h; y) → 0 is equivalent to A(h; e) → 0: the two kinds of cuts can be much better than the worst columns only if K misses a smooth word. (2) D is not explicit; we know no bound for it.

## 8. Comparison with the earlier conditions

The conditions on e_m in our earlier notes are
- (F) k·Σ_{m≥k}e_m² → 0 in [RM, Theorem 1], with the conclusion of Theorem 1;
- Σe_m < ∞, with the same conclusion, see [RM, §1.5];
- Σe_m² < ∞ in [OM]. It gives one mean letter for almost all components of each limit law of K, but the mean may depend on the law. It gives no density.

By Lemma 13(a), (A) holds if A(k; e) → 0. Indeed, A(k; e) ≥ e_m² for all m ≥ k, so e_m → 0. Shifting the index by one changes a block sum by at most one term at an end. For the shift to e_{t−1}, for example, the sum of the squares is at most 2Σ_{b≥1}e_{bk−1}²+2A(k; e) ≤ 2e_{k−1}²+4A(k; e) → 0. The other shifts are similar.

**For sequences x_t ≥ 0:**

| Condition | Relation to A(k; x) → 0 |
|---|---|
| k·Σ_{t≥k}x_t² → 0 | implies it. Converse false: x_t = j^{−2/3} at t = 2^j, j ≥ 1, else 0 |
| Σx_t < ∞ | implies it. Converse false: the same example |
| Σx_t² < ∞ | is implied by it. Converse false: x_t = 1/t |
| Σ_{k≤t<2k}x_t → 0 | is implied by it. Converse false: x_t = n^{−1/2} at t = 4^n, n ≥ 1, else 0 |
| x nonincreasing | then A(k; x) → 0 ⟺ x_t = o(1/t) ⟺ k·Σ_{t≥k}x_t² → 0 |

*Proof.* A block has k terms, so by Cauchy–Schwarz A(k; x) ≤ k·Σ_{t≥k}x_t². Also Σ_{t≥k}x_t² ≤ A(k; x) ≤ (Σ_{t≥k}x_t)², and the block b = 1 gives (Σ_{k≤t<2k}x_t)² ≤ A(k; x). This proves the implications. *First example:* a block [bk, (b+1)k), b ≥ 1, contains at most one power of 2. So A(k; x) = Σ_{2^j≥k}j^{−4/3} → 0. But Σj^{−2/3} = ∞, and k·Σ_{t≥k}x_t² → ∞. *1/t:* the first block sum tends to log 2. *Last example:* the block sums in question are at most n^{−1/2} with 4^n ≥ k, and A(k; x) = Σ_{4^n≥k}1/n = ∞. *Nonincreasing:* k·x_{2k−1} ≤ Σ_{k≤t<2k}x_t ≤ √A(k; x). So A(k; x) → 0 gives x_t = o(1/t), and this gives k·Σ_{t≥k}x_t² → 0. ∎

**What this means.**
- Theorem 1 covers (F) and Σe_m < ∞ by one proof; neither implies the other [RM, §1.5]. If A(k; e) → 0 and K is morphic, 2 has a uniform frequency [RM, Proposition 5].
- For nonincreasing sequences the conditions ask for the same rate, x_t = o(1/t) here and e_m = o(1/m) in (F). A gain needs rare large values, or gaps much smaller than the e_t. For Theorem 3 the gaps are the y_t, and they can be much smaller only if K misses a smooth word (Remark 1 of Section 7). We know neither for K.

## 9. What is open

- Is (A) true for K? Is x_t → 0?
- Is Σ_{k≤t<2k}x_t → 0 enough for Theorem 1? All blocks of (A) are used only in Proposition 8.
- Is A(h; b) → 0 enough if K misses a smooth word?
- Is A(h; z) → 0 necessary for a statement like Theorem 2? We have no example that shows it.

## 10. Checks

`check.sh` (under 20 seconds, Python 3, standard library) runs three programs and compares with `expected/`. No proof depends on them.
- `code/lemma.py`: Lemmas 3 and 5 in exact fractions (Lemma 5 against an opponent that sees the past), and the constants of Theorem 2.
- `code/pieces.py`: the tree on the first 400,000 letters of K (levels spell K(1, N_j], five divisions), the measured x_t, b_t, c*_t, and with them Lemma 6, (5.2), Lemma 7, Lemma 12; Lemma 13(a) for h ≤ 13.
- `code/sequences.py`: the inequalities of Section 8 in exact fractions, and the examples.

They do not test (A), Proposition 8 for the true x_t, Lemma 11 or limits.

## References

- [De] F. M. Dekking, *On the structure of self-generating sequences*, Séminaire de Théorie des Nombres de Bordeaux 1980–81, Exposé 31.
- [Ke] M. S. Keane, *Ergodic theory and subshifts of finite type*, in: Ergodic Theory, Symbolic Dynamics and Hyperbolic Spaces, Oxford University Press, 1991, 35–70.
- [KRR] J. Kulkarni, V. Reis, T. Rothvoss, *Optimal online discrepancy minimization*, arXiv:2308.01406. Theorems 15 and 19 are for trees.
- [OM] J. Paglino, *One mean letter in every limit law of the Kolakoski sequence, under a condition on cancellation*, this repository, [structure/one-mean](../one-mean/NOTE.md).
- [Pe] W. Pegden, *Highly nonrepetitive sequences: winning strategies from the local lemma*, arXiv:1010.5772.
- [PF] J. Paglino, *Two long beginnings and the frequencies of all words in the Kolakoski sequence, if it misses a smooth word*, this repository, [returns/prefix-frequencies](../../returns/prefix-frequencies/NOTE.md).
- [PL] J. Paglino, *Parity lock is equivalent to morphicity for the Kolakoski word*, this repository, [structure/parity-lock-morphicity](../parity-lock-morphicity/NOTE.md).
- [RM] J. Paglino, *Density 1/2 and morphicity of the Kolakoski sequence, under a rate of cancellation*, this repository, [structure/rate-and-morphicity](../rate-and-morphicity/NOTE.md).
- [Sh] J. B. Shearer, *On a problem of Spencer*, Combinatorica 5 (1985), 241–245.
- [Sp] J. Spencer, *Balancing games*, J. Combin. Theory Ser. B 23 (1977), 68–74.
- [SS] A. D. Scott, A. D. Sokal, *The repulsive lattice gas, the independent-set polynomial, and the Lovász local lemma*, J. Stat. Phys. 118 (2005), 1151–1261; arXiv:cond-mat/0309352.
