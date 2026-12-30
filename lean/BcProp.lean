import BcTree
import BcRows
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# structure/balanced-columns, Propositions 3 and 4

Public note `results/structure/balanced-columns/NOTE.md`. An edge is a pair (t,c) of a string of k
digits and a letter. `el a b j e` is the number ℓ_j(t,c).

* `prop_three`, `prop_four`: **Propositions 3 and 4** for a circulation x ≥ 0 with Σ x·ℓ_j = β^j.
* `exists_circ`: such a circulation exists as soon as the words in the lower rows have the right mean
  lengths along one sequence of letters; no law is needed.
-/

namespace Kol.Bc
open Finset Oa Filter Topology

variable {a b k : ℕ}

/-- Edges. -/
abbrev Ed (k : ℕ) := List.Vector Bool k × Bool

/-- The length of the word into which the letter has expanded after j steps. -/
def el (a b j : ℕ) (e : Ed k) : ℕ := (Ex a b [e.2] (e.1.1.take j)).length

/-- The rows of whole numbers, one entry for each cycle. -/
lemma rows (hb : a < b) (odd : Odd (b-a)) {E : Finset (Ed k)} {V : Finset (List.Vector Bool k)}
    (hV : ∀ e ∈ E, e.1 ∈ V) {t₀ : List.Vector Bool k} (h0 : t₀ ∉ V) {x : Ed k → ℝ}
    (hx : x ∈ Circ (gk a b k) E) (p : ∀ e, 0 ≤ x e) {β : ℝ}
    (hl : ∀ j ≤ k, ∑ e, x e*el a b j e = β^j) :
    ∃ (d : ℕ) (F : Fin d → Finset (Ed k)) (w : Fin d → ℝ), d ≤ V.card ∧
      (∀ i, F i ⊆ E ∧ (F i).card ≤ V.card) ∧
      ∀ j ≤ k, ∑ i, (((∑ e ∈ F i, el a b j e : ℕ) : ℤ) : ℝ)*w i = β^j := by
  obtain ⟨d,F,w,h1,h2,h3⟩ := cycles (trans_gk hb odd k) hV h0 hx p
  refine ⟨d,F,w,h1,h2,fun j hj => ?_⟩
  rw [← hl j hj,h3]
  exact sum_congr rfl fun i _ => by push_cast; rfl

/-- **Proposition 3**, inequality (4). -/
theorem prop_three {E : Finset (Ed k)} {V : Finset (List.Vector Bool k)}
    (hV : ∀ e ∈ E, e.1 ∈ V) (h0 : V ≠ univ) {x : Ed k → ℝ} (hx : x ∈ Circ (gk 1 2 k) E)
    (p : ∀ e, 0 ≤ x e) (hl : ∀ j ≤ k, ∑ e, x e*el 1 2 j e = (3/2 : ℝ)^j)
    {B α : ℝ} (hB : 1 ≤ B) (hα : 0 < α) (hb : ∀ e ∈ E, ∀ j ≤ k, (el 1 2 j e : ℝ) ≤ B*2^(α*j)) :
    (k : ℝ)+1 ≤ (1+Real.logb 2 (B*V.card^2))*((1+α)^V.card-1)/α := by
  obtain ⟨t₀,ht⟩ : ∃ t, t ∉ V := by
    by_contra c; push Not at c; exact h0 (eq_univ_of_forall c)
  obtain ⟨d,F,w,h1,h2,h3⟩ := rows (by norm_num) (by decide) hV ht hx p hl
  have r1 : 1 ≤ V.card := by
    by_contra c
    have d0 : d = 0 := by omega
    subst d0
    have := h3 0 (by omega)
    simp at this
  have r1' : (1 : ℝ) ≤ V.card := by exact_mod_cast r1
  have := lemma_one (k := k) (L := fun j i => ((∑ e ∈ F i, el 1 2 j e : ℕ) : ℤ)) (w := w)
    (E := V.card*B) (a := α) (by nlinarith) hα (by
      intro j hj i
      rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _),Nat.cast_sum]
      calc _ ≤ ∑ e ∈ F i, B*(2 : ℝ)^(α*j) := sum_le_sum fun e he => hb e ((h2 i).1 he) j hj
        _ = (F i).card*(B*2^(α*j)) := by rw [sum_const,nsmul_eq_mul]
        _ ≤ V.card*(B*2^(α*j)) := by
          have : ((F i).card : ℝ) ≤ V.card := by exact_mod_cast (h2 i).2
          exact mul_le_mul_of_nonneg_right this (by positivity)
        _ = _ := by ring) h3
  refine this.trans ?_
  set m := (piv (fun j i => ((∑ e ∈ F i, el 1 2 j e : ℕ) : ℤ)) (k+1)).card with hm
  have md : m ≤ V.card := by
    have := (piv_ind (L := fun j i => ((∑ e ∈ F i, el 1 2 j e : ℕ) : ℤ))
      (n := k+1)).fintype_card_le_finrank
    rw [Fintype.card_coe,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at this
    exact this.trans h1
  rcases Nat.eq_zero_or_pos m with z | z
  · rw [z]
    have l : 0 ≤ Real.logb 2 (B*V.card^2) := Real.logb_nonneg (by norm_num) (by nlinarith)
    have q : 0 ≤ (1+α)^V.card-1 := by have := one_le_pow₀ (n := V.card) (by linarith : 1 ≤ 1+α); linarith
    simp only [pow_zero,sub_self,mul_zero,zero_div]
    positivity
  have z' : (0 : ℝ) < m := by exact_mod_cast z
  have md' : (m : ℝ) ≤ V.card := by exact_mod_cast md
  have l0 : Real.logb 2 (m*(V.card*B)) ≤ Real.logb 2 (B*V.card^2) := by
    refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
    have := mul_le_mul_of_nonneg_right md' (by positivity : 0 ≤ V.card*B)
    calc _ ≤ _ := this
      _ = _ := by ring
  have q0 : (1+α)^m ≤ (1+α)^V.card := pow_le_pow_right₀ (by linarith) md
  have q1 : 1 ≤ (1+α)^m := one_le_pow₀ (by linarith)
  have l1 : 0 ≤ Real.logb 2 (m*(V.card*B)) := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast z
    refine Real.logb_nonneg (by norm_num) ?_
    have : 1 ≤ V.card*B := by nlinarith
    nlinarith
  refine div_le_div_of_nonneg_right ?_ hα.le
  exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)

lemma take_succ' {t : List Bool} {j : ℕ} (h : j < t.length) : t.take (j+1) = t.take j++[t[j]] := by
  rw [List.take_succ_eq_append_getElem h]

lemma Ex_snoc (x u : List Bool) (q : Bool) : Ex a b x (u++[q]) = ex a b q (Ex a b x u) := by
  rw [Ex_append]; rfl

/-- One step of the lengths. -/
lemma el_succ (e : Ed k) {j : ℕ} (hj : j < k) : (el a b (j+1) e : ℝ) =
    ((a+b : ℕ) : ℝ)/2*el a b j e+((b : ℝ)-a)/2*(sc (Ex a b [e.2] (e.1.1.take j)) : ℝ) := by
  have := two_su (a := a) (b := b) (Ex a b [e.2] (e.1.1.take j))
  have h : (2*(su a b (Ex a b [e.2] (e.1.1.take j)) : ℝ)) = (a+b)*(el a b j e : ℝ)+((b : ℝ)-a)*
      (sc (Ex a b [e.2] (e.1.1.take j)) : ℝ) := by exact_mod_cast this
  have l : el a b (j+1) e = su a b (Ex a b [e.2] (e.1.1.take j)) := by
    rw [el,take_succ' (by rw [e.1.2]; exact hj),Ex_snoc,length_ex]
  rw [l]; push_cast; linarith

lemma el_zero (e : Ed k) : el a b 0 e = 1 := by simp [el,Ex]

/-- The rows are nearly proportional. -/
lemma el_near (ha : 1 ≤ a) (hb : a < b) {G : ℝ} (e : Ed k)
    (h : ∀ j < k, |(sc (Ex a b [e.2] (e.1.1.take j)) : ℝ)| ≤ G) (G0 : 0 ≤ G) : ∀ i ≤ k,
    |(el a b (k-i) e : ℝ)-(((a+b : ℕ) : ℝ)/2)^(k-i)*(el a b k e/(((a+b : ℕ) : ℝ)/2)^k)| ≤ G := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (a : ℝ) < b := by exact_mod_cast hb
  set β := ((a+b : ℕ) : ℝ)/2 with hβ
  have b0 : 0 < β := by rw [hβ]; push_cast; linarith
  intro i
  induction i with
  | zero =>
    intro _
    rw [Nat.sub_zero,mul_div_cancel₀ _ (pow_pos b0 _).ne',sub_self,abs_zero]; exact G0
  | succ i ih =>
    intro hi
    have := ih (by omega)
    obtain ⟨j,hj⟩ : ∃ j, j = k-(i+1) := ⟨_,rfl⟩
    have e1 : k-i = j+1 := by omega
    rw [← hj]
    rw [e1,el_succ e (by omega),← hβ,pow_succ] at this
    have g := h j (by omega)
    set lm := (el a b k e : ℝ)/β^k
    rw [abs_le] at this g ⊢
    have s : (b : ℝ)-a+2 ≤ 2*β := by rw [hβ]; push_cast; linarith
    have q1 := mul_le_mul_of_nonneg_left g.1 (by linarith : 0 ≤ ((b : ℝ)-a)/2)
    have q2 := mul_le_mul_of_nonneg_left g.2 (by linarith : 0 ≤ ((b : ℝ)-a)/2)
    have q3 := mul_le_mul_of_nonneg_left s G0
    constructor
    · refine le_of_mul_le_mul_left ?_ b0
      nlinarith
    · refine le_of_mul_le_mul_left ?_ b0
      nlinarith

/-- **Proposition 4.** -/
theorem prop_four (ha : 1 ≤ a) (hb : a < b) (odd : Odd (a+b)) {E : Finset (Ed k)}
    {V : Finset (List.Vector Bool k)} (hV : ∀ e ∈ E, e.1 ∈ V) {x : Ed k → ℝ}
    (hx : x ∈ Circ (gk a b k) E) (p : ∀ e, 0 ≤ x e)
    (hl : ∀ j ≤ k, ∑ e, x e*el a b j e = (((a+b : ℕ) : ℝ)/2)^j) {G : ℝ} (G0 : 0 ≤ G)
    (h : ∀ e ∈ E, ∀ j < k, |(sc (Ex a b [e.2] (e.1.1.take j)) : ℝ)| ≤ G) :
    (k : ℝ) ≤ V.card*Real.logb 2 (2*(a+b : ℕ)*V.card^2*(1+G)) := by
  have N3 : 3 ≤ a+b := by omega
  have N3' : (3 : ℝ) ≤ (a+b : ℕ) := by exact_mod_cast N3
  by_cases h0 : V = univ
  · have c : V.card = 2^k := by rw [h0,card_univ,card_vector,Fintype.card_bool]
    have c' : (V.card : ℝ) = 2^k := by exact_mod_cast c
    have c1 : (1 : ℝ) ≤ V.card := by rw [c']; exact one_le_pow₀ (by norm_num)
    have l : (k : ℝ) ≤ Real.logb 2 (2*(a+b : ℕ)*V.card^2*(1+G)) := by
      have : (k : ℝ) = Real.logb 2 V.card := by
        rw [c',Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one]
      rw [this]
      refine Real.logb_le_logb_of_le (by norm_num) (by linarith) ?_
      have h1 : (V.card : ℝ) ≤ V.card^2 := by nlinarith
      have h2 : (V.card : ℝ)^2 ≤ 2*(a+b : ℕ)*V.card^2 := by nlinarith [sq_nonneg (V.card : ℝ)]
      have h3 : 2*((a+b : ℕ) : ℝ)*V.card^2 ≤ 2*(a+b : ℕ)*V.card^2*(1+G) := by
        have : 0 ≤ 2*((a+b : ℕ) : ℝ)*V.card^2 := by positivity
        nlinarith
      linarith
    have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  obtain ⟨t₀,ht⟩ : ∃ t, t ∉ V := by
    by_contra c; push Not at c; exact h0 (eq_univ_of_forall c)
  have odd' : Odd (b-a) := by
    rw [Nat.odd_iff] at odd ⊢; omega
  obtain ⟨d,F,w,h1,h2,h3⟩ := rows hb odd' hV ht hx p hl
  have r1 : 1 ≤ V.card := by
    by_contra c
    have d0 : d = 0 := by omega
    subst d0
    have := h3 0 (by omega)
    simp at this
  have r1' : (1 : ℝ) ≤ V.card := by exact_mod_cast r1
  set β := ((a+b : ℕ) : ℝ)/2 with hβ
  have b0 : 0 < β := by rw [hβ]; linarith
  have near : ∀ e ∈ E, ∀ j ≤ k, |(el a b j e : ℝ)-β^j*(el a b k e/β^k)| ≤ G := by
    intro e he j hj
    have := el_near ha hb e (h e he) G0 (k-j) (by omega)
    rwa [Nat.sub_sub_self hj] at this
  have lam : ∀ e ∈ E, |(el a b k e : ℝ)/β^k| ≤ 1+G := by
    intro e he
    have := near e he 0 (by omega)
    rw [el_zero,pow_zero,one_mul,Nat.cast_one,abs_le] at this
    rw [abs_of_nonneg (by positivity)]
    linarith
  have cF : ∀ i, ((F i).card : ℝ) ≤ V.card := fun i => by exact_mod_cast (h2 i).2
  obtain ⟨m,m1,m2,hm⟩ := minor (k := k) (N := a+b) (C := V.card*(1+G))
    (L := fun j i => ((∑ e ∈ F i, el a b j e : ℕ) : ℤ)) (w := w)
    (l := fun i => ∑ e ∈ F i, (el a b k e : ℝ)/β^k)
    (M := fun j i => ∑ e ∈ F i, ((el a b j e : ℝ)-β^j*(el a b k e/β^k))) N3
    (by obtain ⟨n,hn⟩ := odd; rw [hn]; simp [Nat.bodd_two]) (by nlinarith) h3
    (by
      intro j _ i
      rw [Int.cast_natCast,Nat.cast_sum,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun e _ => by ring)
    (by
      intro i
      calc _ ≤ ∑ e ∈ F i, |(el a b k e : ℝ)/β^k| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ e ∈ F i, (1+G) := sum_le_sum fun e he => lam e ((h2 i).1 he)
        _ = (F i).card*(1+G) := by rw [sum_const,nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (cF i) (by linarith))
    (by
      intro j hj i
      calc _ ≤ ∑ e ∈ F i, |(el a b j e : ℝ)-β^j*(el a b k e/β^k)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ e ∈ F i, (1+G) := sum_le_sum fun e he => (near e ((h2 i).1 he) j hj).trans (by linarith)
        _ = (F i).card*(1+G) := by rw [sum_const,nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (cF i) (by linarith))
  rw [Fintype.card_fin] at m2
  have mr : m ≤ V.card := m2.trans h1
  have mr' : (m : ℝ) ≤ V.card := by exact_mod_cast mr
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set Q : ℝ := 2*(a+b : ℕ)*V.card^2*(1+G) with hQ
  have base : ((a+b : ℕ) : ℝ)*(m+1)*(V.card*(1+G)) ≤ Q := by
    have : (m : ℝ)+1 ≤ 2*V.card := by linarith
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ ((a+b : ℕ) : ℝ)*(V.card*(1+G)))
    rw [hQ]; nlinarith
  have Q1 : 1 ≤ Q := by
    refine le_trans ?_ base
    have h1 : 1 ≤ ((a+b : ℕ) : ℝ)*(m+1) := by nlinarith
    have h2 : 1 ≤ V.card*(1+G) := by nlinarith
    nlinarith
  have fin : (2 : ℝ)^k ≤ Q^V.card :=
    hm.trans ((pow_le_pow_left₀ (by positivity) base m).trans (pow_le_pow_right₀ Q1 mr))
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) fin
  rwa [Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at this

/-! ### From one sequence to a circulation -/

/-- The first n letters. -/
def wn (s : ℕ → Bool) (n : ℕ) : List Bool := (List.range n).map s

lemma wn_succ (s : ℕ → Bool) (n : ℕ) : wn s (n+1) = wn s n++[s n] := by
  simp [wn,List.range_succ]

/-- The phase of the cut n, if t₀ is the phase of the cut 0. -/
def ph (a b : ℕ) (s : ℕ → Bool) (t₀ : List.Vector Bool k) (n : ℕ) : List.Vector Bool k :=
  ⟨sh a b (wn s n) t₀.1,(sh_length _ _).trans t₀.2⟩

lemma ph_succ (s : ℕ → Bool) (t₀ : List.Vector Bool k) (n : ℕ) :
    ph a b s t₀ (n+1) = gk a b k (s n) (ph a b s t₀ n) := by
  apply Subtype.ext
  change sh a b (wn s (n+1)) t₀.1 = sh a b [s n] (sh a b (wn s n) t₀.1)
  rw [wn_succ,sh_append]

lemma sh_take (x s : List Bool) (j : ℕ) : sh a b x (s.take j) = (sh a b x s).take j := by
  induction s generalizing x j with
  | nil => simp [sh]
  | cons q s ih =>
    cases j with
    | zero => rfl
    | succ j => simp [sh,ih]

/-- The length of a word in a lower row is the sum over the tiles. -/
lemma length_sum (s : ℕ → Bool) (t₀ : List.Vector Bool k) (j n : ℕ) :
    (Ex a b (wn s n) (t₀.1.take j)).length = ∑ i ∈ range n, el a b j (ph a b s t₀ i,s i) := by
  induction n with
  | zero =>
    have : ∀ u, Ex a b [] u = [] := by
      intro u
      induction u with
      | nil => rfl
      | cons q u ih => simpa [Ex,ex,wr] using ih
    simp [wn,this]
  | succ n ih => rw [wn_succ,Ex_app,List.length_append,ih,sum_range_succ,sh_take]; rfl

/-- **The circulation**, from words of growing lengths M n. -/
theorem circ_win (s : ℕ → ℕ → Bool) (t₀ : ℕ → List.Vector Bool k) {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop) {E : Finset (Ed k)}
    (hE : ∀ n, ∀ i < M n, (ph a b (s n) (t₀ n) i,s n i) ∈ E) {β : ℝ}
    (hl : ∀ j ≤ k, Tendsto (fun n : ℕ => ((Ex a b (wn (s n) (M n)) ((t₀ n).1.take j)).length : ℝ)/M n)
      atTop (𝓝 (β^j))) :
    ∃ x ∈ Circ (gk a b k) E, (∀ e, 0 ≤ x e) ∧ ∀ j ≤ k, ∑ e, x e*el a b j e = β^j := by
  classical
  let c : ℕ → Ed k → ℕ := fun n e => ((range (M n)).filter fun i => (ph a b (s n) (t₀ n) i,s n i) = e).card
  let y : ℕ → Ed k → ℝ := fun n e => (c n e : ℝ)/M n
  have cs : ∀ n (l : Ed k → ℝ), ∑ e, (c n e : ℝ)*l e = ∑ i ∈ range (M n), l (ph a b (s n) (t₀ n) i,s n i) := by
    intro n l
    rw [← sum_fiberwise_of_maps_to (s := range (M n)) (t := univ) (g := fun i => (ph a b (s n) (t₀ n) i,s n i))
      fun _ _ => mem_univ _]
    refine sum_congr rfl fun e _ => ?_
    rw [sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2],sum_const,nsmul_eq_mul]
  have mem : ∀ n, y n ∈ Set.pi Set.univ fun _ : Ed k => Set.Icc (0 : ℝ) 1 := by
    intro n e _
    refine ⟨by positivity,div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)⟩
    have : c n e ≤ M n := (card_filter_le _ _).trans_eq (card_range _)
    exact_mod_cast this
  obtain ⟨x,-,f,mf,hf⟩ := (isCompact_univ_pi fun _ : Ed k => isCompact_Icc).tendsto_subseq mem
  have lim : ∀ e, Tendsto (fun n => y (f n) e) atTop (𝓝 (x e)) := fun e =>
    (tendsto_pi_nhds.mp hf) e
  have ft := mf.tendsto_atTop
  refine ⟨x,⟨fun e he => ?_,fun t => ?_⟩,fun e => ?_,fun j hj => ?_⟩
  · have : ∀ n, y (f n) e = 0 := by
      intro n
      have : c (f n) e = 0 := by
        rw [card_eq_zero,filter_eq_empty_iff]
        intro i hi h
        exact he (h ▸ hE _ i (mem_range.mp hi))
      simp [y,this]
    have h := lim e
    simp only [this] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  · have l1 : Tendsto (fun n => ∑ a', y (f n) (t,a')-∑ e : Ed k,
        if gk a b k e.2 e.1 = t then y (f n) e else 0) atTop (𝓝 (∑ a', x (t,a')-∑ e : Ed k,
        if gk a b k e.2 e.1 = t then x e else 0)) := by
      refine (tendsto_finsetSum _ fun a' _ => lim (t,a')).sub (tendsto_finsetSum _ fun e _ => ?_)
      split_ifs
      · exact lim e
      · exact tendsto_const_nhds
    have bd : ∀ n, |∑ a', y n (t,a')-∑ e : Ed k,
        if gk a b k e.2 e.1 = t then y n e else 0| ≤ 1/M n := by
      intro n
      have e1 : ∑ a', y n (t,a') = (∑ i ∈ range (M n), if ph a b (s n) (t₀ n) i = t then (1 : ℝ) else 0)/M n := by
        rw [← cs n fun e => if e.1 = t then (1 : ℝ) else 0,Fintype.sum_prod_type,sum_div]
        rw [sum_eq_single t (fun u _ hu => by simp [hu]) (by simp)]
        rw [sum_div]
        exact sum_congr rfl fun a' _ => by simp [y]
      have e2 : (∑ e : Ed k, if gk a b k e.2 e.1 = t then y n e else 0) =
          (∑ i ∈ range (M n), if ph a b (s n) (t₀ n) (i+1) = t then (1 : ℝ) else 0)/M n := by
        have := cs n fun e => if gk a b k e.2 e.1 = t then (1 : ℝ) else 0
        simp only [ph_succ]
        rw [← this,sum_div]
        exact sum_congr rfl fun e _ => by split_ifs <;> simp [y]
      rw [e1,e2,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (M n) : (0 : ℝ) ≤ M n)]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      rw [← sum_sub_distrib]
      have := sum_range_sub' (fun i => if ph a b (s n) (t₀ n) i = t then (1 : ℝ) else 0) (M n)
      have e3 : ∑ i ∈ range (M n), ((if ph a b (s n) (t₀ n) i = t then (1 : ℝ) else 0)-
          (if ph a b (s n) (t₀ n) (i+1) = t then (1 : ℝ) else 0)) = _ := this
      rw [e3]
      split_ifs <;> norm_num
    have l2 : Tendsto (fun n => ∑ a', y (f n) (t,a')-∑ e : Ed k,
        if gk a b k e.2 e.1 = t then y (f n) e else 0) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => bd (f n)) ?_
      exact (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (hM.comp ft)
    exact sub_eq_zero.mp (tendsto_nhds_unique l1 l2)
  · exact ge_of_tendsto' (lim e) fun n => (mem (f n) e trivial).1
  · have l1 : Tendsto (fun n => ∑ e, y (f n) e*(el a b j e : ℝ)) atTop (𝓝 (∑ e, x e*el a b j e)) :=
      tendsto_finsetSum _ fun e _ => (lim e).mul_const _
    have e1 : ∀ n, ∑ e, y n e*(el a b j e : ℝ) = ((Ex a b (wn (s n) (M n)) ((t₀ n).1.take j)).length : ℝ)/M n := by
      intro n
      rw [length_sum,Nat.cast_sum,← cs n fun e => (el a b j e : ℝ),sum_div]
      exact sum_congr rfl fun e _ => by simp only [y]; ring
    simp only [e1] at l1
    exact tendsto_nhds_unique l1 ((hl j hj).comp ft)

/-- The same for the beginnings of one sequence of letters. -/
theorem exists_circ (s : ℕ → Bool) (t₀ : List.Vector Bool k) {E : Finset (Ed k)}
    (hE : ∀ n, (ph a b s t₀ n,s n) ∈ E) {β : ℝ}
    (hl : ∀ j ≤ k, Tendsto (fun n : ℕ => ((Ex a b (wn s n) (t₀.1.take j)).length : ℝ)/n) atTop (𝓝 (β^j))) :
    ∃ x ∈ Circ (gk a b k) E, (∀ e, 0 ≤ x e) ∧ ∀ j ≤ k, ∑ e, x e*el a b j e = β^j :=
  circ_win (fun _ => s) (fun _ => t₀) tendsto_id (fun _ i _ => hE i) hl

end Kol.Bc
#print axioms Kol.Bc.prop_three
#print axioms Kol.Bc.prop_four
#print axioms Kol.Bc.circ_win
#print axioms Kol.Bc.exists_circ
