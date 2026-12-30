import CrProf

/-! critical-order, Theorem 4: convergence to the profile. -/
namespace Kol.Cr
open Kol.Dk hiding Y
open Kol.CX Filter Topology Finset MeasureTheory
open Kol.DZ.Ray hiding EX

/-- The profile Φ(θ) = 4^(−D)·Σ_j 2^(j−θ)·E(1−q^(j−θ)·X_∞)₊. -/
noncomputable def Ph4 (t : ℝ) : ℝ := 4^(-DD)*∑' j : ℤ, AA Xi (j-t)

/-- The inner mean as a function of c. -/
noncomputable def hh (c : ℝ) : ℝ := ∫ v, max (1-c*Xi v) 0 ∂fm
lemma hh_lim {f : ℕ → ℝ} {c : ℝ} (h0 : ∀ n, 0 ≤ f n) (hf : Tendsto f atTop (𝓝 c)) :
    Tendsto (fun n => hh (f n)) atTop (𝓝 (hh c)) := by
  refine tendsto_integral_of_dominated_convergence (F := fun n v => max (1-f n*Xi v) 0) (fun _ => (1:ℝ))
    (fun n => (cut_int (c := f n) Xi_meas Xi_nonneg (h0 n)).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun v => cut_abs (c := f n) (h0 n) (Xi_nonneg v)) (ae_of_all _ fun v => ?_)
  exact ((hf.mul_const (Xi v)).const_sub 1).max tendsto_const_nhds
lemma AA_hh (w : ℝ) : AA Xi w = 2^w*hh ((3/2)^w) := rfl
lemma AA_cont : Continuous (AA Xi) := by
  have c : Continuous fun w : ℝ => (3/2:ℝ)^w := Real.continuous_const_rpow (by norm_num)
  have d : Continuous fun w : ℝ => (2:ℝ)^w := Real.continuous_const_rpow (by norm_num)
  have e : Continuous fun w : ℝ => hh ((3/2)^w) := by
    refine continuous_iff_seqContinuous.2 fun u s hu => ?_
    exact hh_lim (f := fun n => (3/2:ℝ)^(u n)) (c := (3/2:ℝ)^s)
      (fun n => Real.rpow_nonneg (by norm_num) _) ((c.tendsto s).comp hu)
  exact (d.mul e).congr fun w => (AA_hh w).symm

theorem Ph4_per (t : ℝ) : Ph4 (t+1) = Ph4 t := by
  unfold Ph4
  rw [← (Equiv.addRight (1:ℤ)).tsum_eq fun j : ℤ => AA Xi (j-(t+1))]
  refine congrArg _ (tsum_congr fun j => congrArg (AA Xi) ?_)
  simp
theorem Ph4_int (t : ℝ) (m : ℤ) : Ph4 (t-m) = Ph4 t := by
  have h : Function.Periodic Ph4 1 := Ph4_per
  simpa using h.sub_int_mul_eq m (x := t)

lemma AA_sum (h : MFin) {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 1) : Summable fun j : ℤ => AA Xi (j-t) :=
  Summable.of_nonneg_of_le (fun _ => AA_nonneg _ _) (fun _ => AA_bd h1 h2) (bd_sum h)

theorem Ph4_cont (h : MFin) : Continuous Ph4 := by
  have c : ContinuousOn Ph4 (Set.Ioo (-1) 1) :=
    continuousOn_const.mul (continuousOn_tsum (fun j => (AA_cont.comp (by fun_prop)).continuousOn) (bd_sum h)
      fun j t ht => by
        rw [Real.norm_of_nonneg (AA_nonneg _ _)]; exact AA_bd ht.1.le ht.2.le)
  refine continuous_iff_continuousAt.2 fun s => ?_
  have e : Ph4 = Ph4 ∘ fun t => t-(⌊s⌋:ℤ) := by funext t; exact (Ph4_int t _).symm
  rw [e]
  refine ContinuousAt.comp (c.continuousAt (Ioo_mem_nhds ?_ ?_)) (by fun_prop)
  · linarith [Int.floor_le s]
  · linarith [Int.lt_floor_add_one s]

lemma AA_low : ∃ w : ℝ, 0 < AA Xi w := by
  have a : Tendsto (fun j : ℕ => (3/2:ℝ)^(-(j:ℝ))) atTop (𝓝 0) := by
    refine (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2/3:ℝ)) (by norm_num) (by norm_num)).congr fun j => ?_
    rw [Real.rpow_neg (by norm_num),Real.rpow_natCast,← inv_pow]; norm_num
  have T := hh_lim (fun n => Real.rpow_nonneg (by norm_num) _) a
  have e : hh 0 = 1 := by simp [hh]
  rw [e] at T
  obtain ⟨j,hj⟩ := (T.eventually (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))).exists
  exact ⟨-(j:ℝ),mul_pos (by positivity) hj⟩

theorem Ph4_pos (h : MFin) (t : ℝ) : 0 < Ph4 t := by
  rw [← Ph4_int t ⌊t⌋]
  set s := t-(⌊t⌋:ℤ)
  have s0 : 0 ≤ s := by simp only [s]; linarith [Int.floor_le t]
  have s1 : s ≤ 1 := by simp only [s]; linarith [Int.lt_floor_add_one t]
  refine mul_pos (by positivity) ?_
  obtain ⟨w,hw⟩ := AA_low
  refine (AA_sum h (by linarith) s1).tsum_pos (fun _ => AA_nonneg _ _) ⌊w⌋ ?_
  have hp : 0 < ∫ v, max (1-(3/2:ℝ)^w*Xi v) 0 ∂fm := pos_of_mul_pos_right hw (by positivity)
  refine mul_pos (by positivity) (hp.trans_le (integral_mono (cut_int Xi_meas Xi_nonneg (by positivity))
    (cut_int Xi_meas Xi_nonneg (by positivity)) fun v => max_le_max ?_ le_rfl))
  have := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (x := (3/2:ℝ)) (by norm_num)
    (show ((⌊w⌋:ℤ):ℝ)-s ≤ w by linarith [Int.floor_le w])) (Xi_nonneg v)
  linarith

/-! ### The sum (6.3) -/

/-- log_q((n+3)/4). -/
noncomputable def tt (n : ℕ) : ℝ := Real.logb (3/2) (((n:ℝ)+3)/4)
lemma q_tt (n : ℕ) : (3/2:ℝ)^(tt n) = ((n:ℝ)+3)/4 :=
  Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
lemma two_tt (n : ℕ) : (2:ℝ)^(tt n) = (((n:ℝ)+3)/4)^DD := by rw [two_q,q_tt]

lemma mean_k (n k : ℕ) : Ew Pd k (fun u => max ((n:ℝ)+3-yy u) 0) [] =
    ∫ v, max ((n:ℝ)+3-4*(3/2)^k*Xe (k-1) v) 0 ∂fm := by
  cases k with
  | zero => simp only [Ew,Nat.zero_sub,Xe_zero]; simp [yy]
  | succ k =>
    rw [← int_ch]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [Nat.add_sub_cancel]
    rw [Xe_eq,pow_succ]
    congr 2; field_simp; ring

lemma term_k (n k : ℕ) : (2:ℝ)^k*Ew Pd k (fun u => max ((n:ℝ)+3-yy u) 0) [] =
    ((n:ℝ)+3)^rh*(4^(-DD)*AA (Xe (k-1)) (k-tt n)) := by
  have x0 : (0:ℝ) < (n:ℝ)+3 := by positivity
  rw [mean_k,AA,Real.rpow_sub (by norm_num),Real.rpow_sub (by norm_num),q_tt,two_tt,Real.rpow_natCast,
    Real.rpow_natCast,rh,Real.rpow_add x0,Real.rpow_one,Real.div_rpow x0.le (by norm_num),
    Real.rpow_neg (by norm_num)]
  have e : ∫ v, max ((n:ℝ)+3-4*(3/2)^k*Xe (k-1) v) 0 ∂fm =
      ((n:ℝ)+3)*∫ v, max (1-(3/2)^k/(((n:ℝ)+3)/4)*Xe (k-1) v) 0 ∂fm := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only []
    rw [mul_max_of_nonneg _ _ x0.le,mul_zero]
    congr 1; field_simp
  rw [e]; field_simp

/-- Equation (6.3). -/
theorem formula_63 (n : ℕ) : HasSum (fun k : ℕ => 4^(-DD)*AA (Xe (k-1)) (k-tt n))
    ((ps n-(1+n))/((n:ℝ)+3)^rh) := by
  have x0 : (0:ℝ) < ((n:ℝ)+3)^rh := by positivity
  refine ((formula_61 n).div_const (((n:ℝ)+3)^rh)).congr_fun fun k => ?_
  rw [term_k]; field_simp

/-- The terms of (6.3), with the index shifted by the integer part of log_q((n+3)/4). -/
noncomputable def bb (n : ℕ) (j : ℤ) : ℝ :=
  if 0 ≤ j+⌊tt n⌋ then AA (Xe ((j+⌊tt n⌋).toNat-1)) (j-Int.fract (tt n)) else 0
lemma bb_sum (n : ℕ) : HasSum (fun j => 4^(-DD)*bb n j) ((ps n-(1+n))/((n:ℝ)+3)^rh) := by
  have hi : Function.Injective fun k : ℕ => (k:ℤ)-⌊tt n⌋ := fun a b h => by simpa using h
  refine (hi.hasSum_iff fun j hj => ?_).1 ((formula_63 n).congr_fun fun k => ?_)
  · rw [bb,ite_eq_right,mul_zero]
    intro h
    exact hj ⟨(j+⌊tt n⌋).toNat,by simp only []; omega⟩
  · simp only [Function.comp,bb,sub_add_cancel]
    rw [ite_eq_left (by omega),Int.toNat_natCast]
    congr 2
    push_cast; rw [Int.fract]; ring

lemma bb_nonneg (n : ℕ) (j : ℤ) : 0 ≤ bb n j := by unfold bb; split_ifs; exacts [AA_nonneg _ _,le_rfl]
lemma bb_le (n : ℕ) (j : ℤ) : bb n j ≤ AA Xi (j-Int.fract (tt n)) := by
  unfold bb; split_ifs; exacts [AA_le _ _,AA_nonneg _ _]

lemma tt_lim : Tendsto tt atTop atTop :=
  (Real.tendsto_logb_atTop (by norm_num)).comp
    ((tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num))

lemma term_lim (j : ℤ) : Tendsto (fun n => AA Xi (j-Int.fract (tt n))-bb n j) atTop (𝓝 0) := by
  have F : Tendsto (fun n => (j+⌊tt n⌋).toNat-1) atTop atTop := by
    refine tendsto_atTop.2 fun N => ?_
    filter_upwards [(tendsto_floor_atTop.comp tt_lim).eventually_ge_atTop ((N:ℤ)+1-j)] with n hn
    simp only [Function.comp] at hn; omega
  have G := ((gp_lim.comp F).const_mul ((3/2:ℝ)^(|(j:ℝ)|))).const_mul ((2:ℝ)^(|(j:ℝ)|))
  simp only [mul_zero] at G
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds G
    (Eventually.of_forall fun n => sub_nonneg.2 (bb_le n j)) ?_
  filter_upwards [(tendsto_floor_atTop.comp tt_lim).eventually_ge_atTop (-j)] with n hn
  simp only [Function.comp] at hn
  rw [bb,ite_eq_left (by omega)]
  exact AA_diff _ (by linarith [Int.fract_nonneg (tt n),le_abs_self (j:ℝ)]) (abs_nonneg _)

lemma x_lim : Tendsto (fun n : ℕ => (1+(n:ℝ))/((n:ℝ)+3)^rh) atTop (𝓝 0) := by
  have a : Tendsto (fun n : ℕ => ((n:ℝ)+3)^(-DD)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop DD_pos).comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) a
  have x0 : (0:ℝ) < (n:ℝ)+3 := by positivity
  rw [rh,Real.rpow_add x0,Real.rpow_one,Real.rpow_neg x0.le,div_le_iff₀ (by positivity)]
  have : (0:ℝ) < ((n:ℝ)+3)^DD := by positivity
  field_simp; linarith

/-- **Theorem 4**: p(n)/(n+3)^ρ − Φ(θ_n) → 0, where θ_n is the fractional part of log_q((n+3)/4). -/
theorem four_limit (h : MFin) :
    Tendsto (fun n => ps n/((n:ℝ)+3)^rh-Ph4 (Int.fract (tt n))) atTop (𝓝 0) := by
  have T := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (bd_sum h) term_lim
    (Eventually.of_forall fun n j => by
      rw [Real.norm_of_nonneg (sub_nonneg.2 (bb_le n j))]
      exact (sub_le_self _ (bb_nonneg n j)).trans
        (AA_bd (by linarith [Int.fract_nonneg (tt n)]) (Int.fract_lt_one _).le))
  rw [tsum_zero] at T
  have := x_lim.sub (T.const_mul (4^(-DD)))
  rw [mul_zero,sub_zero] at this
  refine this.congr fun n => ?_
  have s1 := AA_sum h (t := Int.fract (tt n)) (by linarith [Int.fract_nonneg (tt n)]) (Int.fract_lt_one _).le
  have s2 : Summable (bb n) := (summable_mul_left_iff (by positivity : (4:ℝ)^(-DD) ≠ 0)).1 (bb_sum n).summable
  have e := (bb_sum n).tsum_eq
  rw [tsum_mul_left,sub_div] at e
  rw [Summable.tsum_sub s1 s2,mul_sub,Ph4,e]; ring

end Kol.Cr
