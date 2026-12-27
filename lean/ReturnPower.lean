import ReturnGaps

/-! Power improvement in second-start. The finite part checks padded endpoints directly. -/
namespace Kol.ReturnPower
open Kol.SecondStart Kol.ReturnGaps Kol.PR

def excess (a t : ℕ) := left^[t] (left a) - (right^[t] (a+1) + 8)

theorem early : ∀ i : Fin 29, 1 ≤ excess (12+i.val) 5 := by
  decide +kernel

lemma large_seed {a : ℕ} (ha : 41 ≤ a) : a+3 ≤ 16 * excess a 0 := by
  simp only [excess, Function.iterate_zero, id, left]
  have := P_four a
  omega

lemma step (a t : ℕ) : 4 * excess a t ≤ 3 * excess a (t+1) := by
  unfold excess
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
  by_cases order : right^[t] (a+1) ≤ left^[t] (left a)
  · have := P_growth order
    unfold left right at *
    omega
  · omega

lemma at_five {a : ℕ} (ha : 12 ≤ a) : a+3 ≤ 43 * excess a 5 := by
  by_cases h : a ≤ 40
  · have e := early ⟨a-12,by omega⟩
    simp only [show 12 + (a-12) = a by omega] at e
    omega
  · have := large_seed (show 41 ≤ a by omega)
    have h0 := step a 0; norm_num at h0
    have h1 := step a 1; norm_num at h1
    have h2 := step a 2; norm_num at h2
    have h3 := step a 3; norm_num at h3
    have h4 := step a 4; norm_num at h4
    omega

lemma excess_ge {a : ℕ} (ha : 12 ≤ a) (i : ℕ) :
    (4/3 : ℝ)^i * (a+3) ≤ 43 * (excess a (5+i) : ℝ) := by
  induction i with
  | zero => simp only [pow_zero, one_mul, Nat.add_zero]; exact_mod_cast at_five ha
  | succ i ih =>
    have grow : 4 * (excess a (5+i) : ℝ) ≤ 3 * (excess a (5+i+1) : ℝ) := by
      exact_mod_cast step a (5+i)
    rw [pow_succ, ← Nat.add_assoc]
    linarith

lemma upper (a t : ℕ) : (P^[t] a : ℝ) + 3 ≤ (5/3 : ℝ)^t * (a+3) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := FC.run_sum 0 (P^[t] a)
    rw [zero_add, P_zero, Nat.sub_zero] at h
    have b : 3 * (P (P^[t] a) : ℝ) ≤ 5 * (P^[t] a : ℝ) + 3 := by
      exact_mod_cast (show 3 * P (P^[t] a) ≤ 5 * P^[t] a + 3 by omega)
    rw [iter_succ, pow_succ]
    linarith

noncomputable def alpha := Real.log (4/3) / Real.log (5/3)

lemma alpha_bounds : 0 < alpha ∧ alpha ≤ 1 := by
  have h := Real.log_pos (show (1:ℝ) < 5/3 by norm_num)
  unfold alpha
  exact ⟨div_pos (Real.log_pos (by norm_num)) h,
    (div_le_one h).mpr (Real.log_le_log (by norm_num) (by norm_num))⟩

lemma pow_id (i : ℕ) : ((5/3 : ℝ)^i)^alpha = (4/3 : ℝ)^i := by
  rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num)]
  have : (5/3 : ℝ)^alpha = 4/3 := by
    rw [Real.rpow_def_of_pos (by norm_num), alpha, mul_div_cancel₀ _
      (Real.log_pos (show (1:ℝ) < 5/3 by norm_num)).ne', Real.exp_log (by norm_num)]
  rw [this]

lemma subunit {v : ℝ} (hv : 1 ≤ v) : v^alpha ≤ v := by
  simpa using Real.rpow_le_rpow_of_exponent_le hv alpha_bounds.2

lemma power_gap {a y : ℕ} (ha : 12 ≤ a) (i : ℕ) (hy : y ≤ 2 * P^[5+i] a) :
    (y : ℝ)^alpha ≤ 1118 * (excess a (5+i) : ℝ) := by
  have hr : (y : ℝ) ≤ 2 * (P^[5+i] a : ℝ) := by exact_mod_cast hy
  have h := upper a (5+i)
  rw [pow_add] at h
  have pos : 0 ≤ (5/3 : ℝ)^i * (a+3) := by positivity
  calc
    _ ≤ ((5/3 : ℝ)^i * (26 * (a+3)))^alpha := by
      apply Real.rpow_le_rpow (by positivity) _ alpha_bounds.1.le
      linarith
    _ = (4/3 : ℝ)^i * (26 * (a+3))^alpha := by
      rw [Real.mul_rpow (by positivity) (by positivity), pow_id]
    _ ≤ (4/3 : ℝ)^i * (26 * (a+3)) := by
      apply mul_le_mul_of_nonneg_left (subunit (by linarith [(Nat.cast_nonneg (α := ℝ) a)]))
      positivity
    _ ≤ _ := by linarith [excess_ge ha i]

lemma length_bound {x z : ℕ → ℕ} {t : ℕ} (h : Pads x z t)
    (width : z 0 ≤ x 0 + 1) : z t + 2 ≤ x t + 3*2^t := by
  induction t with
  | zero => norm_num; omega
  | succ t ih =>
    have e := ih (fun i hi => h i (by omega))
    obtain ⟨l,_,_,r⟩ := h t (by omega)
    rw [pow_succ]
    by_cases hz : x t ≤ z t
    · have u := FC.run_sum (x t) (z t - x t)
      rw [Nat.add_sub_of_le hz] at u
      omega
    · have := P_mono (le_of_not_ge hz)
      have : 0 < 2^t := by positivity
      omega

lemma big_gap {x z : ℕ → ℕ} {t : ℕ} (h : Pads x z t)
    (width : z 0 ≤ x 0 + 1) (big : 12 ≤ x 0) (long : x t + 81 ≤ z t) :
    ∃ i, t = 5+i ∧ z t + 1 + excess (x 0) t ≤ P (x t) := by
  have ht : 5 ≤ t := by
    have := length_bound h width
    by_contra! small
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show t ≤ 4 by omega)
    omega
  obtain ⟨l,r⟩ := padded h
  have a := r.trans ((rm.iterate t) width)
  have b := lm l
  rw [← Function.iterate_succ_apply' left, Function.iterate_succ_apply left] at b
  have pos := excess_ge big (t-5)
  rw [show 5+(t-5) = t by omega] at pos
  have hp : 0 < (4/3 : ℝ)^(t-5) * (x 0 + 3) := by positivity
  have he : 0 < excess (x 0) t := by
    exact_mod_cast (show (0:ℝ) < excess (x 0) t by linarith)
  refine ⟨t-5,by omega,?_⟩
  unfold excess at *
  unfold left at *
  omega

lemma small_seeds {x z y w : ℕ → ℕ} {t : ℕ} (hx : Pads x z t) (hy : Pads y w t)
    (width : z 0 ≤ x 0 + 1) (later : 41 ≤ y 0) (small : x 0 ≤ 11) :
    P (P (P (z t))) ≤ y t ∨ (z t ≤ P (P (P (x t))) ∧ P (P (z t)) ≤ y t) := by
  have l := (margins hy).2.2 38 (by omega)
  obtain ⟨_,r,s⟩ := margins hx
  have comm (a : ℕ) : P^[t] (P a) = P (P^[t] a) :=
    (Function.iterate_succ_apply P t a).symm.trans (iter_succ t a)
  by_cases first : x 0 ≤ 7
  · left
    have hz : z t ≤ P^[t] 11 :=
      le_trans (by omega : z t ≤ P^[t] (z 0 + 3)) (iter_mono t (by omega))
    have b := iter_mono t (show P (P (P 11)) ≤ 38 by decide +kernel)
    rw [comm, comm, comm] at b
    exact (P_mono (P_mono (P_mono hz))).trans (b.trans (by omega))
  · right
    have hz : z t ≤ P^[t] 15 :=
      le_trans (by omega : z t ≤ P^[t] (z 0 + 3)) (iter_mono t (by omega))
    have lower : P^[t] 5 ≤ x t := by have := s 5 (by omega); omega
    have b₁ := iter_mono t (show 15 ≤ P (P (P 5)) by decide +kernel)
    have b₂ := iter_mono t (show P (P 15) ≤ 38 by decide +kernel)
    rw [comm, comm, comm] at b₁
    rw [comm, comm] at b₂
    exact ⟨hz.trans (b₁.trans (P_mono (P_mono (P_mono lower)))),
      (P_mono (P_mono hz)).trans (b₂.trans (by omega))⟩

lemma short_rate {x n y B : ℕ}
    (hp : ∀ j, 149*j ≤ 100*P j + B ∧ 100*P j ≤ 151*j + B)
    (large : 1000*B ≤ y)
    (h : P (P (P (x+n))) ≤ y ∨ (x+n ≤ P (P (P x)) ∧ P (P (x+n)) ≤ y)) :
    1000*n ≤ 325*y := by
  have := (hp (x+n)).1
  have := (hp (P (x+n))).1
  have := (hp (P (P (x+n)))).1
  have := (hp x).2
  have := (hp (P x)).2
  have := (hp (P (P x))).2
  rcases h with h | h <;> omega

/-- For every sufficiently late second copy there are at least n plus
y^alpha / 1118 twos through the cut y−n. -/
theorem power_of_prefix {B : ℕ}
    (hp : ∀ j, 149*j ≤ 100*P j + B ∧ 100*P j ≤ 151*j + B)
    {a c n : ℕ} (large : 1000*(B+1) ≤ c) (order : a < c)
    (same : seg a (a+n) = seg c (c+n)) :
    (c : ℝ)^alpha ≤ 1118 * ((P (c-n) : ℝ) - c) := by
  have linear (short : 1000*n ≤ 325*c) :
      (c : ℝ)^alpha ≤ 1118 * ((P (c-n) : ℝ) - c) := by
    have h := (hp (c-n)).1
    have e : 1119*c ≤ 1118*P (c-n) := by omega
    have er : 1119*(c : ℝ) ≤ 1118*P (c-n) := by exact_mod_cast e
    have h1 : (1 : ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
    linarith [subunit h1]
  by_cases long : 81 ≤ n
  · have apart := nonoverlap order long same
    obtain ⟨t,x,z,y,w,hx,hy,_,later,width,_,_,ex,ez,ey,_⟩ :=
      descent41 order (by omega) same
    by_cases small : x 0 ≤ 11
    · have cases := small_seeds hx hy width later small
      rw [ex,ez,ey] at cases
      exact linear (short_rate hp (by omega) cases)
    obtain ⟨i,ht,hg⟩ := big_gap hx width (by omega) (by omega)
    rw [ex,ez,ht] at hg
    by_cases far : 2*a < c
    · have := (hp a).2
      apply linear
      omega
    have bound := (margins hx).1
    rw [ex,ht] at bound
    have g := power_gap (a := x 0) (y := c) (by omega) i (by omega)
    have add := SQ.P_add_ge (show a ≤ c-n by omega)
    have e : excess (x 0) (5+i) + c ≤ P (c-n) := by omega
    have er : (excess (x 0) (5+i) : ℝ) + c ≤ P (c-n) := by exact_mod_cast e
    linarith
  exact linear (by omega)

theorem power {B₁ B₂ : ℤ} (h₁ : DB.ThmA 1 B₁) (h₂ : DB.ThmA (-1) B₂) :
    ∃ Y : ℕ, ∀ x y n : ℕ, Y ≤ y → x < y → seg x (x+n) = seg y (y+n) →
      (y : ℝ)^alpha ≤ 1118 * ((P (y-n) : ℝ) - y) := by
  obtain ⟨B,hB⟩ := prefix_estimate h₁ h₂
  exact ⟨1000*(B+1), fun _ _ _ large ord eq => power_of_prefix hB large ord eq⟩

/-- The position p of the nth two satisfies P p = p+n. The estimate
holds for every second occurrence, hence in particular the first one. -/
theorem position {B₁ B₂ : ℤ} (h₁ : DB.ThmA 1 B₁) (h₂ : DB.ThmA (-1) B₂) :
    ∃ N : ℕ, ∀ x y n p : ℕ, N ≤ n → x < y → seg x (x+n) = seg y (y+n) →
      P p = p+n → (n : ℝ)^alpha ≤ 1118 * ((y : ℝ) - n - p) := by
  obtain ⟨Y,hY⟩ := power h₁ h₂
  refine ⟨Y+81, fun x y n p large ord same pt => ?_⟩
  have apart := nonoverlap ord (by omega) same
  have hp := hY x y n (by omega) ord same
  have pos := Real.rpow_pos_of_pos (show (0:ℝ) < y by
    exact_mod_cast (show 0 < y by omega)) alpha
  have lt : y < P (y-n) := by
    exact_mod_cast (show (y:ℝ) < P (y-n) by linarith)
  have early : p ≤ y-n := by
    by_contra! h
    have := SQ.P_add_ge h.le
    omega
  have h := FC.run_sum p (y-n-p)
  rw [Nat.add_sub_of_le early] at h
  have e : P (y-n) + n + p ≤ y+y := by omega
  have er : (P (y-n) : ℝ) + n + p ≤ (y:ℝ)+y := by exact_mod_cast e
  have le : (n : ℝ) ≤ y := by exact_mod_cast (show n ≤ y by omega)
  have := Real.rpow_le_rpow (by positivity) le alpha_bounds.1.le
  linarith

#print axioms power
#print axioms position
end Kol.ReturnPower
