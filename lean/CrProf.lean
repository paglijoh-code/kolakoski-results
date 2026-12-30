import CrLim

/-! critical-order, Theorem 4: the profile Φ. -/
namespace Kol.Cr
open Kol.Dk hiding Y
open Kol.CX Filter Topology Finset MeasureTheory
open Kol.DZ.Ray hiding EX

/-- The hypothesis m < ∞ of Theorem 4. -/
def MFin : Prop := BddAbove (Set.range EX)

lemma moment_fin (h : MFin) : ∫⁻ v, pD (Xi v) ∂fm < ⊤ := by
  obtain ⟨M,hM⟩ := h
  rw [moment_lim]
  exact lt_of_le_of_lt (iSup_le fun k => ENNReal.ofReal_le_ofReal (hM ⟨k,rfl⟩)) (ENNReal.ofReal_lt_top (r := M))

lemma Xi_pos (h : MFin) : ∀ᵐ v ∂fm, 0 < Xi v := by
  filter_upwards [ae_lt_top (pD_cont.measurable.comp Xi_meas) (moment_fin h).ne] with v hv
  refine (Xi_nonneg v).lt_of_ne fun e => ?_
  simp only [Function.comp,pD,← e,ENNReal.ofReal_zero] at hv
  rw [ENNReal.zero_rpow_of_neg (by linarith [DD_pos])] at hv
  exact lt_irrefl _ hv

lemma Xi_int (h : MFin) : Integrable (fun v => Xi v^(-DD)) fm := by
  refine ⟨(Xi_meas.pow_const _).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun v => Real.rpow_nonneg (Xi_nonneg v) _)]
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr_ae ?_)) (moment_fin h)
  filter_upwards [Xi_pos h] with v hv
  exact (pD_pos hv).symm

/-- 2^w·E(1−q^w·X)₊. -/
noncomputable def AA (X : R → ℝ) (w : ℝ) : ℝ := (2:ℝ)^w*∫ v, max (1-(3/2)^w*X v) 0 ∂fm

lemma cut_abs {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) : |max (1-c*x) 0| ≤ 1 := by
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith [mul_nonneg hc hx]) zero_le_one
lemma cut_conv (c : ℝ) : ConvexOn ℝ (Set.Ici 0) fun x : ℝ => max (1-c*x) 0 := by
  refine ConvexOn.sup ⟨convex_Ici 0,fun x _ y _ a b _ _ hab => ?_⟩ (convexOn_const 0 (convex_Ici 0))
  change 1-c*(a*x+b*y) ≤ a*(1-c*x)+b*(1-c*y)
  exact le_of_eq (by linear_combination -hab)
lemma cut_cont (c : ℝ) : Continuous fun x : ℝ => max (1-c*x) 0 := by fun_prop
lemma cut_int {X : R → ℝ} (hX : Measurable X) (h0 : ∀ v, 0 ≤ X v) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun v => max (1-c*X v) 0) fm :=
  (integrable_const (1:ℝ)).mono' ((cut_cont c).measurable.comp hX).aestronglyMeasurable
    (ae_of_all _ fun v => cut_abs hc (h0 v))

lemma AA_nonneg (X : R → ℝ) (w : ℝ) : 0 ≤ AA X w :=
  mul_nonneg (by positivity) (integral_nonneg fun _ => le_max_right _ _)
lemma AA_le (n : ℕ) (w : ℝ) : AA (Xe n) w ≤ AA Xi w :=
  mul_le_mul_of_nonneg_left (conv_le (cut_conv _) (cut_cont _).continuousOn
    (fun _ hx => cut_abs (by positivity) hx) n) (by positivity)

/-- The mean gap E min(|X_{n+1} − X_∞|, 1). -/
noncomputable def gp (n : ℕ) : ℝ := ∫ v, min |Xe n v-Xi v| 1 ∂fm
lemma gp_int (n : ℕ) : Integrable (fun v => min |Xe n v-Xi v| 1) fm :=
  (integrable_const (1:ℝ)).mono' ((((dep_meas (Xe_dep n)).sub Xi_meas).abs.min measurable_const)).aestronglyMeasurable
    (ae_of_all _ fun v => by rw [Real.norm_of_nonneg (le_min (abs_nonneg _) zero_le_one)]; exact min_le_right _ _)
lemma gp_lim : Tendsto gp atTop (𝓝 0) := by
  have : ∫ _, (0:ℝ) ∂fm = 0 := by simp
  rw [← this]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => (gp_int n).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun v => ?_) ?_
  · rw [Real.norm_of_nonneg (le_min (abs_nonneg _) zero_le_one)]; exact min_le_right _ _
  · filter_upwards [Xi_lim] with v hv
    have := ((hv.sub_const (Xi v)).abs).min (tendsto_const_nhds (x := (1:ℝ)))
    simpa using this

lemma cut_diff {c x y C : ℝ} (hc : 0 ≤ c) (hC : c ≤ C) (h1 : 1 ≤ C) (hy : 0 ≤ y) :
    max (1-c*y) 0-max (1-c*x) 0 ≤ C*min |x-y| 1 := by
  rcases le_total |x-y| 1 with h | h
  · rw [min_eq_left h]
    have a : c*(x-y) ≤ C*|x-y| := (mul_le_mul_of_nonneg_left (le_abs_self _) hc).trans
      (mul_le_mul_of_nonneg_right hC (abs_nonneg _))
    have b : 0 ≤ C*|x-y| := by positivity
    rw [sub_le_iff_le_add]
    exact max_le (by linarith [le_max_left (1-c*x) 0]) (by linarith [le_max_right (1-c*x) 0])
  · rw [min_eq_right h]
    linarith [(abs_le.1 (cut_abs hc hy)).2,le_max_right (1-c*x) 0]

lemma AA_diff (n : ℕ) {w B : ℝ} (hB : w ≤ B) (h0 : 0 ≤ B) :
    AA Xi w-AA (Xe n) w ≤ 2^B*((3/2)^B*gp n) := by
  have q1 : ((3/2:ℝ))^w ≤ (3/2)^B := Real.rpow_le_rpow_of_exponent_le (by norm_num) hB
  have o : (1:ℝ) ≤ (3/2)^B := Real.one_le_rpow (by norm_num) h0
  have g0 : 0 ≤ gp n := integral_nonneg fun _ => le_min (abs_nonneg _) zero_le_one
  unfold AA
  rw [← mul_sub,← integral_sub (cut_int Xi_meas Xi_nonneg (by positivity))
    (cut_int (dep_meas (Xe_dep n)) (fun v => (Xe_pos n v).le) (by positivity))]
  refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) hB) (by positivity))
  rw [gp,← integral_const_mul]
  exact integral_mono ((cut_int Xi_meas Xi_nonneg (by positivity)).sub
    (cut_int (dep_meas (Xe_dep n)) (fun v => (Xe_pos n v).le) (by positivity))) ((gp_int n).const_mul _)
    fun v => cut_diff (by positivity) q1 o (Xi_nonneg v)

/-! ### The dominating series -/

/-- The bound for the term with index j. -/
noncomputable def bd (j : ℤ) : ℝ := (2:ℝ)^((j:ℝ)+1)*fm.real {v | (3/2:ℝ)^((j:ℝ)-1)*Xi v < 1}
lemma bd_nonneg (j : ℤ) : 0 ≤ bd j := mul_nonneg (by positivity) measureReal_nonneg

lemma AA_bd {j : ℤ} {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 1) : AA Xi (j-t) ≤ bd j := by
  have mS : MeasurableSet {v | (3/2:ℝ)^((j:ℝ)-1)*Xi v < 1} :=
    measurableSet_lt (Xi_meas.const_mul _) measurable_const
  refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) ?_
    (integral_nonneg fun _ => le_max_right _ _) (by positivity)
  rw [← integral_indicator_one mS]
  refine integral_mono (cut_int Xi_meas Xi_nonneg (by positivity)) ((integrable_const (1:ℝ)).indicator mS) fun v => ?_
  by_cases c : (3/2:ℝ)^((j:ℝ)-1)*Xi v < 1
  · rw [Set.indicator_of_mem (by exact c)]
    exact (abs_le.1 (cut_abs (by positivity) (Xi_nonneg v))).2
  · rw [Set.indicator_of_notMem (by exact c)]
    have := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (x := (3/2:ℝ)) (by norm_num)
      (show (j:ℝ)-1 ≤ j-t by linarith)) (Xi_nonneg v)
    exact max_le (by linarith [not_lt.1 c]) le_rfl

lemma geo_cut {y : ℝ} (hy : 0 ≤ y) (p : ℕ → Prop) [DecidablePred p] (hp : ∀ j, p j → (2:ℝ)^j ≤ y) (N : ℕ) :
    ∑ j ∈ range N, (if p j then (2:ℝ)^j else 0) ≤ 2*y := by
  have a : ∀ N : ℕ, ∑ j ∈ range N, (if p j then (2:ℝ)^j else 0) ≤ 2^N := fun N => by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ,pow_succ]
      split_ifs <;> linarith [show (0:ℝ) < 2^N by positivity]
  induction N with
  | zero => simpa using hy
  | succ N ih =>
    rw [sum_range_succ]
    split_ifs with c
    · linarith [a N,hp N c]
    · linarith

lemma two_q (w : ℝ) : (2:ℝ)^w = ((3/2:ℝ)^w)^DD := by
  rw [← Real.rpow_mul (by norm_num),mul_comm,Real.rpow_mul (by norm_num),q_DD]

lemma ite_int {p : R → Prop} [DecidablePred p] (h : MeasurableSet {v | p v}) (c : ℝ) :
    Integrable (fun v => if p v then c else 0) fm :=
  (integrable_const |c|).mono' (Measurable.ite h measurable_const measurable_const).aestronglyMeasurable
    (ae_of_all _ fun v => by split_ifs <;> simp)

lemma bd_sum (h : MFin) : Summable bd := by
  classical
  refine Summable.of_nat_of_neg ?_ ?_
  · refine summable_of_sum_range_le (c := 8*∫ v, Xi v^(-DD) ∂fm) (fun j => bd_nonneg _) fun N => ?_
    have mS (j : ℕ) : MeasurableSet {v | (3/2:ℝ)^(((j:ℤ):ℝ)-1)*Xi v < 1} :=
      measurableSet_lt (Xi_meas.const_mul _) measurable_const
    have e (j : ℕ) : bd (j:ℤ) = ∫ v, 2*(if (3/2:ℝ)^(((j:ℤ):ℝ)-1)*Xi v < 1 then (2:ℝ)^j else 0) ∂fm := by
      have : (fun v => 2*(if (3/2:ℝ)^(((j:ℤ):ℝ)-1)*Xi v < 1 then (2:ℝ)^j else 0)) =
          fun v => (2:ℝ)^((((j:ℤ):ℝ))+1)*{v | (3/2:ℝ)^(((j:ℤ):ℝ)-1)*Xi v < 1}.indicator 1 v := by
        funext v
        have r : (2:ℝ)^((((j:ℤ):ℝ))+1) = 2^j*2 := by
          rw [Real.rpow_add_one (by norm_num),Int.cast_natCast,Real.rpow_natCast]
        rw [r,Set.indicator_apply]
        split_ifs with a b b
        · simp; ring
        · exact absurd a b
        · exact absurd b a
        · simp
      rw [this,integral_const_mul,integral_indicator_one (mS j)]; rfl
    simp only [e]
    rw [← integral_finsetSum,← integral_const_mul]
    · refine integral_mono_ae ?_ ((Xi_int h).const_mul 8) ?_
      · refine integrable_finsetSum _ fun j _ => (ite_int (mS j) _).const_mul 2
      · filter_upwards [Xi_pos h] with v hv
        rw [← mul_sum]
        have := geo_cut (y := 2*Xi v^(-DD)) (by positivity) (fun j : ℕ => (3/2:ℝ)^(((j:ℤ):ℝ)-1)*Xi v < 1) ?_ N
        · linarith
        · intro j hj
          have a : (3/2:ℝ)^(((j:ℤ):ℝ)-1) ≤ (Xi v)⁻¹ := by
            rw [← one_div,le_div_iff₀ hv]; exact hj.le
          have b := Real.rpow_le_rpow (by positivity) a DD_pos.le
          rw [← two_q,Real.inv_rpow hv.le,← Real.rpow_neg hv.le,Real.rpow_sub_one (by norm_num),
            Int.cast_natCast,Real.rpow_natCast] at b
          linarith
    · exact fun j _ => (ite_int (mS j) _).const_mul 2
  · refine Summable.of_nonneg_of_le (fun j => bd_nonneg _) (fun j => ?_)
      ((summable_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left 2)
    refine (mul_le_mul_of_nonneg_left (measureReal_le_one) (by positivity)).trans (le_of_eq ?_)
    rw [Int.cast_neg,Int.cast_natCast,Real.rpow_add_one (by norm_num),Real.rpow_neg (by norm_num),
      Real.rpow_natCast,one_div,inv_pow]; ring

end Kol.Cr
