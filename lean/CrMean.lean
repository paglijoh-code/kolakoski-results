import CrFour

/-! critical-order, Theorem 4: limit points and the mean of the profile. -/
namespace Kol.Cr
open Kol.Dk hiding Y
open Kol.CX Filter Topology Finset MeasureTheory
open Kol.DZ.Ray hiding EX

lemma ratio_lim : Tendsto (fun n : ℕ => ((n:ℝ)/((n:ℝ)+3))^rh) atTop (𝓝 1) := by
  have a : Tendsto (fun n : ℕ => (n:ℝ)/((n:ℝ)+3)) atTop (𝓝 1) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (3:ℝ)).const_add 1 |>.inv₀ (by norm_num)
    rw [add_zero,inv_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (0:ℝ) < n := by exact_mod_cast hn
    field_simp
  have := a.rpow_const (p := rh) (Or.inl one_ne_zero)
  rwa [Real.one_rpow] at this

/-- Theorem 4 with n^ρ in place of (n+3)^ρ. -/
theorem four_u (h : MFin) : Tendsto (fun n => ps n/(n:ℝ)^rh-Ph4 (tt n)) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := order_iff.2 h
  have T : Tendsto (fun n : ℕ => ps n/(n:ℝ)^rh*(1-((n:ℝ)/((n:ℝ)+3))^rh)) atTop (𝓝 0) := by
    have r := ratio_lim.const_sub 1
    rw [sub_self] at r
    refine bdd_le_mul_tendsto_zero' B ?_ r
    filter_upwards [hB] with n hn
    rw [abs_of_nonneg (by positivity)]; exact hn
  have U := T.add (four_limit h)
  rw [add_zero] at U
  refine U.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have : Ph4 (Int.fract (tt n)) = Ph4 (tt n) := Ph4_int _ _
  rw [this,Real.div_rpow n0.le (by positivity)]
  have : (0:ℝ) < (n:ℝ)^rh := by positivity
  field_simp; ring

lemma tt_near (s : ℝ) : ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
    Tendsto (fun K => tt (f K)-(s+K)) atTop (𝓝 0) := by
  have G : Tendsto (fun K : ℕ => (3/2:ℝ)^(s+K)) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one (3/2) (by norm_num)).comp
      (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  set y : ℕ → ℝ := fun K => 4*(3/2:ℝ)^(s+K)
  have Gy : Tendsto y atTop atTop := G.const_mul_atTop (by norm_num)
  have L0 : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  refine ⟨fun K => ⌈y K⌉₊,tendsto_nat_ceil_atTop.comp Gy,?_⟩
  have Z : Tendsto (fun K => 4/y K/Real.log (3/2)) atTop (𝓝 0) := by
    have := (Gy.const_div_atTop 4).div_const (Real.log (3/2)); rwa [zero_div] at this
  refine squeeze_zero (fun K => ?_) (fun K => ?_) Z
  all_goals
    have y0 : 0 < y K := by positivity
    have e : tt ⌈y K⌉₊-(s+K) = Real.log (((⌈y K⌉₊:ℝ)+3)/y K)/Real.log (3/2) := by
      have : s+K = Real.logb (3/2) (y K/4) := by
        simp only [y]; rw [mul_div_cancel_left₀ _ (by norm_num),Real.logb_rpow (by norm_num) (by norm_num)]
      rw [this,tt,← Real.logb_div (by positivity) (by positivity),Real.logb]
      congr 2; field_simp
    rw [e]
    have c1 := Nat.le_ceil (y K)
    have c2 := (Nat.ceil_lt_add_one y0.le).le
  · exact div_nonneg (Real.log_nonneg ((one_le_div y0).2 (by linarith))) L0.le
  · refine div_le_div_of_nonneg_right ((Real.log_le_sub_one_of_pos (by positivity)).trans ?_) L0.le
    rw [sub_le_iff_le_add,div_add_one y0.ne']
    exact div_le_div_of_nonneg_right (by linarith) y0.le

lemma range_eq : Set.range Ph4 = Ph4 '' Set.Icc 0 1 := by
  refine Set.Subset.antisymm ?_ (Set.image_subset_range _ _)
  rintro _ ⟨t,rfl⟩
  exact ⟨Int.fract t,⟨Int.fract_nonneg t,(Int.fract_lt_one t).le⟩,Ph4_int t ⌊t⌋⟩

/-- **Theorem 4**: the limit points of p(n)/n^ρ are exactly the values of Φ. -/
theorem four_points (h : MFin) (y : ℝ) :
    MapClusterPt y atTop (fun n : ℕ => ps n/(n:ℝ)^rh) ↔ y ∈ Set.range Ph4 := by
  have U := four_u h
  constructor
  · intro hy
    have K : IsClosed (Set.range Ph4) := by
      rw [range_eq]; exact (isCompact_Icc.image (Ph4_cont h)).isClosed
    rw [← K.closure_eq,Metric.mem_closure_iff]
    intro e he
    have a := hy.frequently (Metric.ball_mem_nhds y (half_pos he))
    obtain ⟨n,hn,hm⟩ := (a.and_eventually (U.eventually (Metric.ball_mem_nhds 0 (half_pos he)))).exists
    refine ⟨_,⟨tt n,rfl⟩,?_⟩
    rw [dist_zero_right,Real.norm_eq_abs] at hm
    rw [Real.dist_eq] at hn
    rw [Real.dist_eq]
    have := abs_sub_le y (ps n/(n:ℝ)^rh) (Ph4 (tt n))
    rw [abs_sub_comm y (ps n/(n:ℝ)^rh)] at this
    linarith
  · rintro ⟨s,rfl⟩
    obtain ⟨f,hf,hs⟩ := tt_near s
    refine MapClusterPt.of_comp hf (Tendsto.mapClusterPt ?_)
    have a : Tendsto (fun K : ℕ => Ph4 (s+(tt (f K)-(s+K)))) atTop (𝓝 (Ph4 s)) := by
      have := hs.const_add s; rw [add_zero] at this
      exact ((Ph4_cont h).tendsto s).comp this
    have b := (U.comp hf).add a
    rw [zero_add] at b
    refine b.congr fun K => ?_
    have : Ph4 (s+(tt (f K)-(s+K))) = Ph4 (tt (f K)) := by
      rw [← Ph4_int (tt (f K)) K]; congr 1; push_cast; ring
    simp only [Function.comp]
    rw [this]; ring

/-! ### The mean -/

/-- 2^w(1−q^w)₊. -/
noncomputable def H1 (w : ℝ) : ℝ := 2^w*max (1-(3/2)^w) 0
lemma H1_eq : H1 = (Set.Iic 0).indicator fun w => Real.exp (Real.log 2*w)-Real.exp (Real.log 3*w) := by
  funext w
  have e2 : Real.exp (Real.log 2*w) = (2:ℝ)^w := (Real.rpow_def_of_pos (by norm_num) _).symm
  have e3 : Real.exp (Real.log 3*w) = (2:ℝ)^w*(3/2)^w := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num),show (2:ℝ)*(3/2) = 3 by norm_num]
    exact (Real.rpow_def_of_pos (by norm_num) _).symm
  by_cases c : w ≤ 0
  · rw [Set.indicator_of_mem (by exact c),e2,e3,H1,
      max_eq_left (sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) c))]; ring
  · rw [Set.indicator_of_notMem (by exact c),H1,
      max_eq_right (sub_nonpos.2 (Real.one_le_rpow (by norm_num) (not_le.1 c).le)),mul_zero]
lemma H1_int : Integrable H1 := by
  rw [H1_eq,integrable_indicator_iff measurableSet_Iic]
  exact (integrableOn_exp_mul_Iic (Real.log_pos (by norm_num)) 0).sub
    (integrableOn_exp_mul_Iic (Real.log_pos (by norm_num)) 0)
lemma H1_val : ∫ w, H1 w = 1/(rh*Real.log 2) := by
  have l2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have l3 := Real.log_pos (show (1:ℝ) < 3 by norm_num)
  have L0 : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  have e : Real.log (3/2) = Real.log 3-Real.log 2 := Real.log_div (by norm_num) (by norm_num)
  rw [H1_eq,integral_indicator measurableSet_Iic,integral_sub
    (integrableOn_exp_mul_Iic l2 0) (integrableOn_exp_mul_Iic l3 0),
    integral_exp_mul_Iic l2,integral_exp_mul_Iic l3,rh_eq,mul_zero,mul_zero,Real.exp_zero]
  field_simp; exact e.symm

lemma H1_shift {x : ℝ} (hx : 0 < x) (w : ℝ) :
    2^w*max (1-(3/2)^w*x) 0 = x^(-DD)*H1 (w+Real.logb (3/2) x) := by
  have e : (3/2:ℝ)^Real.logb (3/2) x = x := Real.rpow_logb (by norm_num) (by norm_num) hx
  rw [H1,Real.rpow_add (by norm_num),Real.rpow_add (by norm_num),e,two_q (Real.logb _ _),e,Real.rpow_neg hx.le]
  field_simp

lemma AA_fub (h : MFin) : Integrable (AA Xi) ∧ ∫ w, AA Xi w = 1/(rh*Real.log 2)*∫ v, Xi v^(-DD) ∂fm := by
  set F : R → ℝ → ℝ := fun v w => 2^w*max (1-(3/2)^w*Xi v) 0
  have mF : Measurable (Function.uncurry F) := by
    have a : Measurable fun z : R × ℝ => (2:ℝ)^z.2 := (measurable_const.pow measurable_snd)
    have b : Measurable fun z : R × ℝ => (3/2:ℝ)^z.2 := (measurable_const.pow measurable_snd)
    exact a.mul ((measurable_const.sub (b.mul (Xi_meas.comp measurable_fst))).max measurable_const)
  have F0 (v : R) (w : ℝ) : 0 ≤ F v w := mul_nonneg (by positivity) (le_max_right _ _)
  have s1 : ∀ᵐ v ∂fm, Integrable (F v) ∧ ∫ w, F v w = 1/(rh*Real.log 2)*Xi v^(-DD) := by
    filter_upwards [Xi_pos h] with v hv
    have e : F v = fun w => Xi v^(-DD)*H1 (w+Real.logb (3/2) (Xi v)) := funext fun w => H1_shift hv w
    rw [e]
    refine ⟨(H1_int.comp_add_right _).const_mul _,?_⟩
    rw [integral_const_mul,integral_add_right_eq_self H1,H1_val,mul_comm]
  have iF : Integrable (Function.uncurry F) (fm.prod volume) := by
    refine (integrable_prod_iff mF.aestronglyMeasurable).2 ⟨s1.mono fun v hv => hv.1,?_⟩
    refine ((Xi_int h).const_mul (1/(rh*Real.log 2))).congr ?_
    filter_upwards [s1] with v hv
    rw [← hv.2]
    exact integral_congr_ae (ae_of_all _ fun w => (Real.norm_of_nonneg (F0 v w)).symm)
  have e (w : ℝ) : ∫ v, F v w ∂fm = AA Xi w := integral_const_mul _ _
  constructor
  · exact iF.integral_prod_right.congr (ae_of_all _ e)
  · rw [← integral_const_mul]
    rw [← integral_congr_ae (s1.mono fun v hv => hv.2),integral_integral_swap iF]
    exact integral_congr_ae (ae_of_all _ fun w => (e w).symm)

/-- For m < ∞, m = sup E X_k^(−D) is E X_∞^(−D). -/
theorem m_eq (h : MFin) : ∫ v, Xi v^(-DD) ∂fm = ⨆ k, EX k := by
  have nn : 0 ≤ᵐ[fm] fun v => Xi v^(-DD) := ae_of_all _ fun v => Real.rpow_nonneg (Xi_nonneg v) _
  have e : ENNReal.ofReal (∫ v, Xi v^(-DD) ∂fm) = ⨆ k, ENNReal.ofReal (EX k) := by
    rw [← moment_lim,ofReal_integral_eq_lintegral_ofReal (Xi_int h) nn]
    refine lintegral_congr_ae ?_
    filter_upwards [Xi_pos h] with v hv
    exact (pD_pos hv).symm
  refine le_antisymm ?_ (ciSup_le fun k => ?_)
  · refine (ENNReal.ofReal_le_ofReal_iff ((EX_nonneg 0).trans (le_ciSup h 0))).1 ?_
    rw [e]
    exact iSup_le fun k => ENNReal.ofReal_le_ofReal (le_ciSup h k)
  · refine (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae nn)).1 ?_
    rw [e]; exact le_iSup (fun k => ENNReal.ofReal (EX k)) k

/-- **Theorem 4**: the mean of Φ over a period is 4^(−D)·m/(ρ log 2). -/
theorem four_mean (h : MFin) : ∫ t in (0:ℝ)..1, Ph4 t = 4^(-DD)*(⨆ k, EX k)/(rh*Real.log 2) := by
  obtain ⟨iA,vA⟩ := AA_fub h
  have a := iA.comp_neg.hasSum_intervalIntegral_comp_add_int
  rw [integral_neg_eq_self (AA Xi) volume,vA,m_eq h] at a
  have b : HasSum (fun j : ℤ => ∫ t in (0:ℝ)..1, AA Xi (j-t)) (∫ t in (0:ℝ)..1, ∑' j : ℤ, AA Xi (j-t)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun j _ => bd j)
      (fun j => (AA_cont.comp (by fun_prop)).aestronglyMeasurable) (fun j => ae_of_all _ fun t ht => ?_)
      (ae_of_all _ fun _ _ => bd_sum h) intervalIntegrable_const (ae_of_all _ fun t ht => ?_)
    all_goals rw [Set.uIoc_of_le zero_le_one] at ht
    · rw [Real.norm_of_nonneg (AA_nonneg _ _)]; exact AA_bd (by linarith [ht.1]) ht.2
    · exact (AA_sum h (by linarith [ht.1]) ht.2).hasSum
  have c := (Equiv.neg ℤ).hasSum_iff.2 b
  have d := a.unique (c.congr_fun fun j => by
    simp only [Function.comp,Equiv.neg_apply]
    refine intervalIntegral.integral_congr fun t _ => ?_
    congr 1; push_cast; ring)
  unfold Ph4
  rw [intervalIntegral.integral_const_mul,← d]; ring

end Kol.Cr
