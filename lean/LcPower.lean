import LcFive

/-! local-comparison, §4.7: Proposition 4.1, a power law for segments. -/
namespace Kol.Lc
open List Kol.FS Tower

/-- The power law: the word of l ≥ 3 letters from the cut a of a row, with first letters y. -/
def Power : Prop := ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ (T : Tower) (i a : ℤ) (l n : ℕ) (y : Ray), 3 ≤ l →
  c*(l : ℝ)^α*Lx n y ≤ ell n (wo (T.R i) a l) y

namespace Tower
variable {T : Tower} {b : ℕ} {A : ℤ}

/-- One growth step: six rows up, the segment from s to the end of the sixth letter after the
ancestor of s gains a share. -/
lemma LC.gain (h : T.LC b A) (n r : ℕ) {j a s : ℤ} {a0 : ℤ}
    (h0 : T.pos r (j+(6 : ℕ)) a0 ≤ s)
    (h1 : T.pos (6+r) j a ≤ s) (h2 : s < T.pos (6+r) j (a+1)) :
    (4*Bc b A 6+1)*T.M n (j+(6+r : ℕ)) s (T.pos r (j+(6 : ℕ)) (a0+7)) ≤
      4*Bc b A 6*T.M n (j+(6+r : ℕ)) s (T.pos (6+r) j (a+7)) := by
  have A0 := h.pos.1
  have B0 : 0 ≤ Bc b A 6 := by unfold Bc; positivity
  obtain ⟨e,t,e1,e2,t1,t2,e3,t3⟩ := T.two_twos j a
  have low := T.two_low 3 e3
  have m := (T.pos_mono (6+r) j).monotone
  have mr := T.pos_mono r (j+(6 : ℕ))
  -- the end of the old segment lies inside the descendants of e
  have k1 : a0 < T.pos 6 j e := by
    have q := m (show a+1 ≤ e by omega)
    rw [T.pos_add 6 r j e] at q
    exact mr.lt_iff_lt.1 (by omega)
  have k2 : T.pos r (j+(6 : ℕ)) (a0+7) ≤ T.pos (6+r) j (e+1) := by
    rw [T.pos_add 6 r j (e+1)]
    unfold M at low
    exact mr.monotone (by change 3+3 ≤ T.pos 6 j (e+1)-T.pos 6 j e at low; omega)
  set E := T.pos r (j+(6 : ℕ)) (a0+7)
  have l6 (u : ℤ) (u1 : a ≤ u) (u2 : u < a+(e+1-a).toNat) :
      T.M (6+r+n) j u (u+1) ≤ Bc b A 6*T.M (6+r+n) j t (t+1) :=
    h.lemma_six (ρ := 6) _ _ (by push_cast; omega) (by push_cast; omega) t3
  have sum := T.M_sum _ _ _ _ l6
  rw [show a+((e+1-a).toNat : ℤ) = e+1 by omega,T.M_anc,T.M_anc] at sum
  have p0 := T.M_nonneg (n := n) (i := j+(6+r : ℕ)) (m (show t ≤ t+1 by omega))
  have bd : ((e+1-a).toNat : ℤ)*(Bc b A 6*T.M n (j+(6+r : ℕ)) (T.pos (6+r) j t)
      (T.pos (6+r) j (t+1))) ≤ 4*(Bc b A 6*T.M n (j+(6+r : ℕ)) (T.pos (6+r) j t)
      (T.pos (6+r) j (t+1))) :=
    mul_le_mul_of_nonneg_right (by omega) (mul_nonneg B0 p0)
  have old := T.M_mono (n := n) (i := j+(6+r : ℕ)) h1 k2
  have m1 := m (show e+1 ≤ t by omega)
  have m2 := m (show t+1 ≤ a+7 by omega)
  have new := T.M_mono (n := n) (i := j+(6+r : ℕ)) (show E ≤ T.pos (6+r) j t by omega) m2
  have add := T.M_add n (j+(6+r : ℕ)) s E (T.pos (6+r) j (a+7))
  rw [add]
  have := mul_le_mul_of_nonneg_left new B0
  linarith

lemma LC.grow (h : T.LC b A) (n : ℕ) (i s : ℤ) (m : ℕ) : ∃ j a, j+(6*m : ℕ) = i ∧
    T.pos (6*m) j a ≤ s ∧ s < T.pos (6*m) j (a+1) ∧
    (4*Bc b A 6+1)^m*T.M n i s (s+7) ≤ (4*Bc b A 6)^m*T.M n i s (T.pos (6*m) j (a+7)) := by
  have A0 := h.pos.1
  have B0 : 0 ≤ Bc b A 6 := by unfold Bc; positivity
  induction m with
  | zero => exact ⟨i,s,by simp,le_rfl,by change s < s+1; omega,by
    rw [pow_zero,pow_zero]; exact le_rfl⟩
  | succ m ih =>
    obtain ⟨j0,a0,rfl,h1,h2,h3⟩ := ih
    obtain ⟨j,rfl⟩ : ∃ j, j0 = j+(6 : ℕ) := ⟨j0-6,by push_cast; ring⟩
    obtain ⟨a,g1,g2⟩ := T.cover_pos (6+6*m) j s
    have g := h.gain n (6*m) h1 g1 g2
    have e : j+((6 : ℕ) : ℤ)+(6*m : ℕ) = j+(6+6*m : ℕ) := by push_cast; ring
    rw [e] at h3
    rw [show 6*(m+1) = 6+6*m by ring]
    refine ⟨j,a,e.symm,g1,g2,?_⟩
    rw [e,pow_succ,pow_succ]
    have x1 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 4*Bc b A 6+1 by omega)
    have x2 := mul_le_mul_of_nonneg_left g (show 0 ≤ (4*Bc b A 6)^m by positivity)
    linarith

/-- The mass of a long segment against the ray at its left end. -/
lemma LC.segment (h : T.LC b A) (n : ℕ) (i a : ℤ) (m l : ℕ) (hl : 9*64^m ≤ l) :
    (4*Bc b A 6+1)^m*(Lx n (T.ray i a) : ℤ) ≤ (4*Bc b A 6)^m*(3*T.M n i a (a+l)) := by
  have A0 := h.pos.1
  have B0 : 0 ≤ Bc b A 6 := by unfold Bc; positivity
  have th := T.three n i a
  obtain ⟨s,s1,s2,hs⟩ : ∃ s, a ≤ s ∧ s ≤ a+2 ∧ (Lx n (T.ray i a) : ℤ) ≤ 3*T.M n i s (s+1) := by
    have e1 := T.M_add n i a (a+1) (a+3)
    have e2 := T.M_add n i (a+1) (a+1+1) (a+3)
    rw [show a+3 = a+2+1 by ring] at *
    rw [show a+1+1 = a+2 by ring] at *
    by_contra! q
    have q1 := q a le_rfl (by omega)
    have q2 := q (a+1) (by omega) (by omega)
    have q3 := q (a+2) (by omega) (by omega)
    rw [show a+1+1 = a+2 by ring] at q2
    linarith
  obtain ⟨j,c,rfl,h1,h2,h3⟩ := h.grow n i s m
  have hi := T.M_high (6*m) j c (c+7) (by omega)
  unfold M at hi
  have p : (2 : ℤ)^(6*m) = 64^m := by rw [pow_mul]; norm_num
  rw [p,show c+7-c = 7 by ring] at hi
  have p1 : (1 : ℤ) ≤ 64^m := one_le_pow₀ (by norm_num)
  have hl' : (9 : ℤ)*64^m ≤ l := by exact_mod_cast hl
  have w1 := T.M_mono (n := n) (i := j+(6*m : ℕ)) s1
    (show T.pos (6*m) j (c+7) ≤ a+l by omega)
  have w0 := T.M_mono (n := n) (i := j+(6*m : ℕ)) (le_refl s) (show s+1 ≤ s+7 by omega)
  have x1 := mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left w0 (by norm_num)))
    (show 0 ≤ (4*Bc b A 6+1)^m by positivity)
  have x2 := mul_le_mul_of_nonneg_left w1 (show 0 ≤ (4*Bc b A 6)^m by positivity)
  linarith

end Tower

lemma power_of_cr (h : CR) : Power := by
  obtain ⟨b,A,h⟩ := local_of_cr h
  have B1 : 0 < Bc b A 6 := by have := (show K.LC b A from h K).pos.1; unfold Bc; positivity
  have B1' : (0 : ℝ) < Bc b A 6 := by exact_mod_cast B1
  set B : ℝ := ((Bc b A 6 : ℤ) : ℝ) with hB
  set q : ℝ := (4*B+1)/(4*B) with hq
  have q1 : 1 < q := by rw [hq,one_lt_div (by positivity)]; linarith
  set α : ℝ := Real.log q/Real.log 64 with hα
  have α0 : 0 < α := div_pos (Real.log_pos q1) (Real.log_pos (by norm_num))
  have p64 : (64 : ℝ)^α = q := by
    rw [Real.rpow_def_of_pos (by norm_num),hα,mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne',
      Real.exp_log (by linarith)]
  have p576 : (0 : ℝ) < 576^α := by positivity
  refine ⟨1/(3*576^α),α,by positivity,α0,fun T i a l n y hl => ?_⟩
  set T' := T.regrow i a y with hT
  have e : (ell n (wo (T.R i) a l) y : ℝ) = (T'.M n i a (a+l) : ℤ) := by
    have := T'.ell_right n i a l
    rw [show T'.ray i a = y from T.regrow_ray i a y,
      show T'.R i = T.R i from T.regrow_R le_rfl y] at this
    exact_mod_cast this
  have ry : T'.ray i a = y := T.regrow_ray i a y
  have L0 : (0 : ℝ) ≤ Lx n y := by positivity
  rw [e]
  -- it is enough to bound l^α by a number X with X L ≤ 576^α · 3M
  suffices ∃ X : ℝ, (l : ℝ)^α ≤ 576^α*X ∧ X*Lx n y ≤ 3*(T'.M n i a (a+l) : ℤ) by
    obtain ⟨X,x1,x2⟩ := this
    have := mul_le_mul_of_nonneg_right x1 L0
    rw [show 1/(3*576^α)*(l : ℝ)^α*(Lx n y : ℝ) = ((l : ℝ)^α*Lx n y)/(3*576^α) by ring,
      div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left x2 p576.le
    linarith
  rcases lt_or_ge l 9 with h9 | h9
  · refine ⟨1,?_,?_⟩
    · rw [mul_one]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show l ≤ 576 by omega)) α0.le
    · have t := T'.three n i a
      rw [ry] at t
      have m := T'.M_mono (n := n) (i := i) (le_refl a) (show a+3 ≤ a+l by omega)
      have z := T'.M_nonneg (n := n) (i := i) (show a ≤ a+l by omega)
      have : (Lx n y : ℤ) ≤ 3*T'.M n i a (a+l) := by linarith
      rw [one_mul]; exact_mod_cast this
  · set m := Nat.log 64 (l/9) with hm
    have lo : 9*64^m ≤ l := by
      have := Nat.pow_log_le_self 64 (show l/9 ≠ 0 by omega)
      rw [← hm] at this; omega
    have up : l ≤ 576*64^m := by
      have := Nat.lt_pow_succ_log_self (b := 64) (by norm_num) (l/9)
      rw [← hm,Nat.succ_eq_add_one,pow_succ] at this; omega
    refine ⟨q^m,?_,?_⟩
    · calc (l : ℝ)^α ≤ (576*64^m : ℝ)^α :=
            Real.rpow_le_rpow (by positivity) (by exact_mod_cast up) α0.le
        _ = 576^α*q^m := by
            rw [Real.mul_rpow (by norm_num) (by positivity),← p64,← Real.rpow_natCast,
              ← Real.rpow_natCast,← Real.rpow_mul (by norm_num),← Real.rpow_mul (by norm_num),
              mul_comm α]
    · have g := (show T'.LC b A from h T').segment n i a m l lo
      rw [ry] at g
      have g' : (4*B+1)^m*(Lx n y : ℝ) ≤ (4*B)^m*(3*(T'.M n i a (a+l) : ℤ)) := by
        rw [hB]; exact_mod_cast g
      rw [hq,div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      linarith

lemma cr_of_power (h : Power) : CR := by
  obtain ⟨c,α,c0,α0,h⟩ := h
  -- b letters after s weigh at least as much as s
  obtain ⟨b,b2,hb⟩ : ∃ b : ℕ, 2 ≤ b ∧ 2 ≤ c*((b+1 : ℕ) : ℝ)^α := by
    have t : Filter.Tendsto (fun b : ℕ => c*((b+1 : ℕ) : ℝ)^α) .atTop .atTop :=
      ((tendsto_rpow_atTop α0).comp (tendsto_natCast_atTop_atTop.comp
        (Filter.tendsto_add_atTop_nat 1))).const_mul_atTop c0
    obtain ⟨b,h1,h2⟩ := ((t.eventually_ge_atTop 2).and (Filter.eventually_ge_atTop 2)).exists
    exact ⟨b,h2,h1⟩
  have right (T : Tower) (n : ℕ) (i s : ℤ) :
      T.M n i s (s+1) ≤ 1*T.M n i (s+1) (s+1+b) := by
    have a := h T i s (b+1) n (T.ray i s) (by omega)
    have e := T.ell_right n i s (b+1)
    have e' : (ell n (wo (T.R i) s (b+1)) (T.ray i s) : ℝ) = (T.M n i s (s+(b+1 : ℕ)) : ℤ) := by
      exact_mod_cast e
    rw [e'] at a
    have l := T.le_right n i s
    have l' : ((T.M n i s (s+1) : ℤ) : ℝ) ≤ Lx n (T.ray i s) := by exact_mod_cast l
    have p := mul_le_mul_of_nonneg_right hb (show (0 : ℝ) ≤ Lx n (T.ray i s) by positivity)
    have ad := T.M_add n i s (s+1) (s+(b+1 : ℕ))
    have ad' : ((T.M n i s (s+(b+1 : ℕ)) : ℤ) : ℝ) =
        (T.M n i s (s+1) : ℤ)+(T.M n i (s+1) (s+(b+1 : ℕ)) : ℤ) := by exact_mod_cast ad
    rw [one_mul,show s+1+(b : ℤ) = s+(b+1 : ℕ) by push_cast; ring]
    have : ((T.M n i s (s+1) : ℤ) : ℝ) ≤ (T.M n i (s+1) (s+(b+1 : ℕ)) : ℤ) := by linarith
    exact_mod_cast this
  refine cr_of_two (two_of_local ⟨b,1,fun T n i s => ⟨right T n i s,?_⟩⟩)
  have := right T.mirror n i (-(s+1))
  rw [M_mirror,M_mirror] at this
  rwa [show -(-(s+1)+1+(b : ℤ)) = s-b by ring,show -(-(s+1)+1) = s by ring,neg_neg] at this

/-- **Proposition 4.1.** -/
theorem power_law : CR ↔ Power := ⟨power_of_cr,cr_of_power⟩

end Kol.Lc
#print axioms Kol.Lc.power_law
