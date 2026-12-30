import AerCross

/-! Types of the rows `Φ(β)` (`results/measures/almost-every-row`, Section 5). -/
namespace Kol.Aer
open Kol.DZ Kol.DZ.Ray List MeasureTheory Filter Topology
open Kol.OM (Lg dv Fr)
open Kol.Ct (measurable_cons)
open scoped ENNReal

variable {β γ : R} {n m : ℕ} {c : Bool} {u v w : List Bool} {y : ℕ → Bool}

/-! ### One row and its expansions -/

/-- With every word its complement occurs. -/
def Cl (y : ℕ → Bool) : Prop := ∀ w, Oy y w → Oy y (cw w)

/-- Every smooth word occurs. -/
def Fu (y : ℕ → Bool) : Prop := ∀ w, DB.Smooth w → Oy y w

/-- Type 0: no marker. -/
def Ty0 (y : ℕ → Bool) : Prop := ¬ Lk al y ∧ ¬ Lk th y ∧ ¬ Lk la y

lemma r_a (h : Row y) (hs : Smy y) (h' : Row (Ex c y)) (hs' : Smy (Ex c y)) :
    Cl (Ex c y) ↔ ¬ Lk la y := by
  have := two_a (directed_So h' hs')
  rw [T_So h hs h' hs', sym_iff] at this
  rw [← hasM_iff h (.inr (.inr rfl))]
  refine Iff.trans ?_ this
  exact forall_congr' fun w => imp_congr (mem_Lg_Os h').symm (mem_Lg_Os h').symm

lemma r_b (h : Row y) (hs : Smy y) (h' : Row (Ex c y)) (hs' : Smy (Ex c y))
    (H : Lk al y ∨ Lk th y) : Lk la (Ex c y) := by
  have := two_b (Y := So h' hs')
  rw [T_So h hs h' hs'] at this
  exact (hasM_iff h' (.inr (.inr rfl))).1 (this (H.imp (hasM_iff h (.inl rfl)).2
    (hasM_iff h (.inr (.inl rfl))).2))

lemma r_c (h : Row y) (hs : Smy y) (h' : Row (Ex c y)) (hs' : Smy (Ex c y))
    (H : Lk la y) (H' : Lk la (Ex c y)) : Lk al y ∧ Lk th y := by
  have := two_c (Y := So h' hs') (directed_So h' hs')
  rw [T_So h hs h' hs'] at this
  exact (this ((hasM_iff h (.inr (.inr rfl))).2 H) ((hasM_iff h' (.inr (.inr rfl))).2 H')).imp
    (hasM_iff h (.inl rfl)).1 (hasM_iff h (.inr (.inl rfl))).1

lemma dv_cw (w : List Bool) : dv (w.map (!·)) = ((dv w).2, (dv w).1) := by
  have a (b : Bool) : (w.map (!·)).count b = w.count (!b) := by
    induction w with
    | nil => rfl
    | cons a w ih => rw [map_cons, count_cons, count_cons, ih]; cases a <;> cases b <;> rfl
  simp only [dv, a, Bool.not_false, Bool.not_true]

lemma lk_co_al : Lk al (co y) ↔ Lk th y := by simp only [Lk, Rt_co, pr_co, dv_cw]; rfl
lemma lk_co_th : Lk th (co y) ↔ Lk al y := by simp only [Lk, Rt_co, pr_co, dv_cw]; rfl
lemma lk_co_la : Lk la (co y) ↔ Lk la y := by
  simp only [Lk, Rt_co, pr_co, dv_cw, la, Bool.xor_comm]

lemma Lk.two {l l' l'' : Bool × Bool → Bool} (h : Lk l y) (h' : Lk l' y)
    (e : ∀ r, l r = false → l' r = false → l'' r = false) : Lk l'' y := by
  obtain ⟨K, h⟩ := h
  obtain ⟨K', h'⟩ := h'
  exact ⟨K + K', fun i hi => e _ (h i (hi.mono (by omega))) (h' i (hi.mono (by omega)))⟩

lemma Lk.la_of (h : Lk al y) (h' : Lk th y) : Lk la y :=
  h.two h' (by simp only [al, th, la]; decide)
lemma Lk.th_of (h : Lk al y) (h' : Lk la y) : Lk th y :=
  h.two h' (by simp only [al, th, la]; decide)
lemma Lk.al_of (h : Lk th y) (h' : Lk la y) : Lk al y :=
  h.two h' (by simp only [al, th, la]; decide)

lemma Rt.add {K i j : ℕ} (hi : Rt K y i) (hj : Rt (K + i) y j) : Rt K y (j + i) := fun k hk => by
  rw [add_assoc, hj _ (by omega)]; exact hi k hk

lemma pr_two {K i j : ℕ} (hj : Rt (K + i) y j) : pr (j + i) y = pr j y ++ pr i y := by
  rw [pr_add, sg_eq.2 (hj.mono (by omega))]

lemma Ap_not (c : Bool) (p : List Bool) :
    (Ap (!c) p ^^ Ap c p) = Np p := by
  induction p generalizing c with
  | nil => cases c <;> rfl
  | cons b p ih =>
    have := ih c
    rw [Ap, Ap, Np, ← this, Bool.not_not]
    cases b <;> cases c <;> simp [Bool.xor_comm]

/-- The complement of a row of type A1 has only expansions of type P (part of Lemma 5). -/
lemma five_a (h1 : Lk al y) (h2 : ¬ Lk la y) : ¬ Lk al (Ex c (co y)) := by
  rintro ⟨K', H⟩
  obtain ⟨K1, h1⟩ := h1
  have lp (i : ℕ) : Lp (pr i y) = i.bodd := by rw [← Lp_eq, la_dv, len_pr]
  have odd (K : ℕ) : ∃ i, Rt K y i ∧ i.bodd = true := by
    by_contra hh
    push Not at hh
    exact h2 ⟨K, fun i hi => by rw [Lp_eq, lp]; simpa using hh i hi⟩
  have even (i : ℕ) (hi : Rt (K1 + K') y i) (b : i.bodd = false) :
      Ap c ((pr i y).map (!·)) = false := by
    have := (Rt_co.2 (hi.mono (show K' ≤ K1 + K' by omega))).down (c := c) b
    have := H _ (this.mono (by have := le_length_E c (pr K' (co y)); rwa [len_pr] at this))
    rwa [pr_Ex, Ap_eq, pr_co] at this
  obtain ⟨i, i1, i2⟩ := odd (K1 + K')
  obtain ⟨j, j1, j2⟩ := odd (K1 + K' + i)
  obtain ⟨k, k1, k2⟩ := odd (K1 + K' + i + j)
  have pair {r s : ℕ} (hr : Rt (K1 + K') y r) (hs : Rt (K1 + K' + r) y s) (br : r.bodd = true)
      (bs : s.bodd = true) :
      (Ap c ((pr s y).map (!·)) ^^ Ap c ((pr r y).map (!·))) = true := by
    have e := even (s + r) (hr.add hs) (by rw [Nat.bodd_add, br, bs]; rfl)
    have n : Np (pr r y) = false := by rw [← Np_eq]; exact h1 r (hr.mono (by omega))
    have t := Ap_not c ((pr r y).map (!·))
    rw [Np_co, lp, br, n] at t
    have l : Lp ((pr s y).map (!·)) = true := by rw [← Lp_eq, la_dv, length_map, len_pr, bs]
    rw [pr_two hs, map_append, Ap_app, l, Bool.xor_true] at e
    revert e t
    generalize Ap c ((pr s y).map (!·)) = a
    generalize Ap c ((pr r y).map (!·)) = b
    generalize Ap (!c) ((pr r y).map (!·)) = b'
    cases a <;> cases b <;> cases b' <;> decide
  have p1 := pair i1 j1 i2 j2
  have p2 := pair (i1.mono le_rfl) (k1.mono (by omega)) i2 k2
  have p3 := pair (j1.mono (by omega)) (k1.mono (by omega)) j2 k2
  revert p1 p2 p3
  generalize Ap c ((pr i y).map (!·)) = a
  generalize Ap c ((pr j y).map (!·)) = b
  generalize Ap c ((pr k y).map (!·)) = d
  cases a <;> cases b <;> cases d <;> decide

/-- **Lemma 5, as it is used**: if all twofold expansions of `y` and of its complement have a
marker and `y` has type A1, then the expansions of `y` have an `α`-marker. -/
lemma five_use (h : Row y) (hs : Smy y) (h' : Row (co y)) (hs' : Smy (co y))
    (r1 : ∀ c, Row (Ex c y) ∧ Smy (Ex c y)) (r1' : ∀ c, Row (Ex c (co y)) ∧ Smy (Ex c (co y)))
    (r2 : ∀ c e, Row (Ex e (Ex c y)) ∧ Smy (Ex e (Ex c y)))
    (r2' : ∀ c e, Row (Ex e (Ex c (co y))) ∧ Smy (Ex e (Ex c (co y))))
    (t : ∀ c e, ¬ Ty0 (Ex e (Ex c y))) (t' : ∀ c e, ¬ Ty0 (Ex e (Ex c (co y))))
    (h1 : Lk al y) (h2 : ¬ Lk la y) (c : Bool) : Lk al (Ex c y) := by
  by_contra h3
  have two {x : ℕ → Bool} (hx : Row x) (hx' : Smy x) (q : ∀ e, Row (Ex e x) ∧ Smy (Ex e x))
      (t : ∀ e, ¬ Ty0 (Ex e x)) (l : Lk la x) (a : ¬ Lk al x) : ∃ e, Lk al (Ex e x) := by
    have n (e) : ¬ Lk la (Ex e x) := fun k => a (r_c hx hx' (q e).1 (q e).2 l k).1
    have := t false
    simp only [Ty0, not_and_or, not_not] at this
    rcases this with k | k | k
    · exact ⟨false, k⟩
    · exact ⟨true, by rw [show true = !false from rfl, Ex_not, lk_co_al]; exact k⟩
    · exact absurd k (n _)
  obtain ⟨e, he⟩ := two (r1 c).1 (r1 c).2 (r2 c) (t c) (r_b h hs (r1 c).1 (r1 c).2 (.inl h1)) h3
  obtain ⟨e', he'⟩ := two (r1' c).1 (r1' c).2 (r2' c) (t' c)
    (r_b h' hs' (r1' c).1 (r1' c).2 (.inr (lk_co_th.2 h1))) (five_a h1 h2)
  exact five h h1 h2 h3 ⟨he, he'⟩

end Kol.Aer
