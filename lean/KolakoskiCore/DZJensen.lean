import KolakoskiCore.DZPress
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# dekking-zero-one, §10: Theorem 14, the Jensen–Shannon form (10.8)

* `JS μ ν`: the Jensen–Shannon divergence with equal weights and natural logarithms.
* `JS_rho`: `JS(β, ρ_* β) = log 2 - H_β(w₁ | [w])`.
* `theorem14_js`: `λ₊ = 3/2` iff every admissible `β` satisfies (10.8).
* `theorem14_test`: only `β` with `E_β(k - 1) < log(4/3)/log(3/2)` need testing.
-/

namespace Kol
namespace DZ
namespace Ray

open List TT TZ OM Set FG MeasureTheory Filter Topology InformationTheory
open scoped ENNReal

/-- The even mixture. -/
noncomputable def mix (μ ν : Measure R) : Measure R := (2⁻¹ : ℝ≥0∞) • (μ + ν)

/-- The **Jensen–Shannon divergence** with equal weights. -/
noncomputable def JS (μ ν : Measure R) : ℝ :=
  ((klDiv μ (mix μ ν)).toReal + (klDiv ν (mix μ ν)).toReal) / 2

lemma JS_nonneg (μ ν : Measure R) : 0 ≤ JS μ ν := by rw [JS]; positivity

variable {β : Measure R} [IsProbabilityMeasure β]

lemma mix_prob {γ : Measure R} [IsProbabilityMeasure γ] : IsProbabilityMeasure (mix β γ) := ⟨by
  rw [mix, smul_apply, add_apply, measure_univ, measure_univ, one_add_one_eq_two, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)⟩

lemma integral_mix {g : R → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ᵐ w ∂β, |g w| ≤ C)
    (hC' : ∀ᵐ w ∂β, |g (rho w)| ≤ C) :
    ∫ w, g w ∂(mix β (β.map rho)) = (∫ w, (g w + g (rho w)) ∂β) / 2 := by
  have i1 : Integrable g β := Integrable.of_bound hg.aestronglyMeasurable C hC
  have i2 : Integrable (fun w => g (rho w)) β :=
    Integrable.of_bound (hg.comp measurable_rho).aestronglyMeasurable C hC'
  rw [mix, integral_smul_measure, integral_add_measure i1
    ((integrable_map_measure hg.aestronglyMeasurable measurable_rho.aemeasurable).2 i2),
    integral_map measurable_rho.aemeasurable hg.aestronglyMeasurable, integral_add i1 i2]
  simp; ring

omit [IsProbabilityMeasure β] in
lemma pr_st : IsSt (pr β) := by
  obtain ⟨P, -, h⟩ := (pr_sm (β := β)).measurable.exists_eq_measurable_comp
  intro w; rw [h]; simp only [Function.comp_apply, can_rho]

/-- The conditional probability of the chosen member of the class. -/
noncomputable def qq (β : Measure R) (w : R) : ℝ := if w 1 then pr β w else 1 - pr β w

omit [IsProbabilityMeasure β] in
lemma qq_meas : Measurable (qq β) := measurable_sel pr_meas (measurable_const.sub pr_meas) 1

omit [IsProbabilityMeasure β] in
lemma qq_rho (w : R) : qq β (rho w) = 1 - qq β w := by
  rw [qq, qq, rho_one, pr_st w]; cases w 1 <;> simp

lemma qq_bd : ∀ᵐ w ∂β, 0 ≤ qq β w ∧ qq β w ≤ 1 := by
  filter_upwards [pr_bd (β := β)] with w hw
  rw [qq]; split_ifs
  exacts [hw, ⟨by linarith [hw.2], by linarith [hw.1]⟩]

lemma qq_bd_rho : ∀ᵐ w ∂β, 0 ≤ qq β (rho w) ∧ qq β (rho w) ≤ 1 := by
  filter_upwards [qq_bd (β := β)] with w hw
  rw [qq_rho]; exact ⟨by linarith [hw.2], by linarith [hw.1]⟩

omit [IsProbabilityMeasure β] in
lemma ae_mix {P : R → Prop} (hP : MeasurableSet {w | P w}) (h1 : ∀ᵐ w ∂β, P w)
    (h2 : ∀ᵐ w ∂β, P (rho w)) : ∀ᵐ w ∂(mix β (β.map rho)), P w := by
  refine Measure.ae_smul_measure ?_ _
  rw [ae_add_measure_iff]
  exact ⟨h1, (ae_map_iff measurable_rho.aemeasurable hP).2 h2⟩

lemma dens_mix : β = (mix β (β.map rho)).withDensity fun w => ENNReal.ofReal (2 * qq β w) := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := β) measurable_rho.aemeasurable).2 inferInstance
  have := mix_prob (β := β) (γ := β.map rho)
  have hqm : ∀ᵐ w ∂(mix β (β.map rho)), 0 ≤ qq β w ∧ qq β w ≤ 1 :=
    ae_mix ((measurableSet_le measurable_const qq_meas).inter
      (measurableSet_le qq_meas measurable_const)) qq_bd qq_bd_rho
  refine Measure.ext fun S hS => ?_
  let φ : R → ℝ := S.indicator fun _ => 1
  have hφ : Measurable φ := measurable_const.indicator hS
  have hφ1 : ∀ w, |φ w| ≤ 1 := fun w => by
    by_cases h : w ∈ S
    · simp [φ, h]
    · simp [φ, h]
  have hgm : Measurable fun w => φ w * (2 * qq β w) := hφ.mul (qq_meas.const_mul 2)
  have hgb : ∀ {w}, 0 ≤ qq β w ∧ qq β w ≤ 1 → |φ w * (2 * qq β w)| ≤ 2 := fun {w} hw => by
    rw [abs_mul, abs_of_nonneg (a := 2 * qq β w) (by linarith [hw.1])]
    nlinarith [hφ1 w, abs_nonneg (φ w), hw.1, hw.2]
  have e1 : ∫⁻ w in S, ENNReal.ofReal (2 * qq β w) ∂(mix β (β.map rho))
      = ENNReal.ofReal (∫ w, φ w * (2 * qq β w) ∂(mix β (β.map rho))) := by
    rw [ofReal_integral_eq_lintegral_ofReal
      (Integrable.of_bound hgm.aestronglyMeasurable 2 (hqm.mono fun w hw => hgb hw))
      (hqm.mono fun w hw => mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
        (by linarith [hw.1])), ← lintegral_indicator hS]
    refine lintegral_congr fun w => ?_
    by_cases h : w ∈ S <;> simp [φ, h]
  rw [withDensity_apply _ hS, e1, integral_mix hgm (qq_bd.mono fun w hw => hgb hw)
    (qq_bd_rho.mono fun w hw => hgb hw)]
  have e2 : β.real S = ∫ w, φ w ∂β := (integral_indicator_one hS).symm
  have e3 : ∫ w, φ w ∂β = ∫ w, (if w 1 then φ (ci true w) else φ (ci false w)) ∂β := by
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    have := ci_self w
    cases hw : w 1 <;> rw [hw] at this
    · simp only [hw, Bool.false_eq_true, ite_false, this]
    · simp only [hw, ite_true, this]
  rw [integral_sel (a := fun w => φ (ci true w)) (b := fun w => φ (ci false w)) (hφ.comp (measurable_ci true)) (hφ.comp (measurable_ci false))
    (fun w => by simp only [ci_st]) (fun w => by simp only [ci_st]) (fun w => hφ1 _)
    (fun w => hφ1 _)] at e3
  rw [← ofReal_measureReal (μ := β) (s := S), e2, e3, ← integral_div]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp only
  have hs := ci_self w
  have hr : rho w = ci (!w 1) w := by
    have := ci_self (rho w); rw [rho_one, ci_st] at this; exact this.symm
  rw [qq_rho, hr, qq]
  cases hw : w 1 <;> rw [hw] at hs <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true, hs] <;> ring

lemma mul_log_two {x : ℝ} : 2 * x * Real.log (2 * x) = 2 * (x * Real.log 2 - x * Real.log x⁻¹) := by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  · rw [Real.log_mul two_ne_zero h, Real.log_inv]; ring

lemma kl_mix : klDiv β (mix β (β.map rho)) ≠ ∞ ∧
    (klDiv β (mix β (β.map rho))).toReal = Real.log 2 - Hc β := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := β) measurable_rho.aemeasurable).2 inferInstance
  have := mix_prob (β := β) (γ := β.map rho)
  have hm : Measurable fun w => ENNReal.ofReal (2 * qq β w) :=
    (qq_meas.const_mul 2).ennreal_ofReal
  have hac : β ≪ mix β (β.map rho) := by
    have h := withDensity_absolutelyContinuous (mix β (β.map rho))
      fun w => ENNReal.ofReal (2 * qq β w)
    rwa [← dens_mix] at h
  have hrn : β.rnDeriv (mix β (β.map rho)) =ᵐ[mix β (β.map rho)]
      fun w => ENNReal.ofReal (2 * qq β w) := by
    have h := Measure.rnDeriv_withDensity (mix β (β.map rho)) hm
    rwa [← dens_mix] at h
  have hqm : ∀ᵐ w ∂(mix β (β.map rho)), 0 ≤ qq β w ∧ qq β w ≤ 1 :=
    ae_mix ((measurableSet_le measurable_const qq_meas).inter
      (measurableSet_le qq_meas measurable_const)) qq_bd qq_bd_rho
  have hgm : Measurable fun w => 2 * qq β w * Real.log (2 * qq β w) :=
    (qq_meas.const_mul 2).mul (Real.measurable_log.comp (qq_meas.const_mul 2))
  obtain ⟨C, hC⟩ : ∃ C, ∀ x ∈ Icc (0:ℝ) 1, |2 * x * Real.log (2 * x)| ≤ C := by
    have hc : Continuous fun x : ℝ => 2 * x * Real.log (2 * x) :=
      Real.continuous_mul_log.comp (continuous_const.mul continuous_id)
    exact isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
  constructor
  · refine klDiv_ne_top hac ((integrable_rnDeriv_smul_iff hac).1 ?_)
    refine (Integrable.of_bound (hgm.aestronglyMeasurable (μ := mix β (β.map rho))) C
      (hqm.mono fun w hw => hC _ hw)).congr ?_
    filter_upwards [hrn, hqm] with w h1 h2
    rw [llr, h1, ENNReal.toReal_ofReal (by linarith [h2.1]), smul_eq_mul]
  rw [toReal_klDiv_of_measure_eq hac (by simp), ← integral_rnDeriv_mul_log hac]
  have e1 : ∫ w, (β.rnDeriv (mix β (β.map rho)) w).toReal
        * Real.log (β.rnDeriv (mix β (β.map rho)) w).toReal ∂(mix β (β.map rho))
      = ∫ w, 2 * qq β w * Real.log (2 * qq β w) ∂(mix β (β.map rho)) := by
    refine integral_congr_ae ?_
    filter_upwards [hrn, hqm] with w h1 h2
    rw [h1, ENNReal.toReal_ofReal (by linarith [h2.1])]
  rw [e1, integral_mix hgm (qq_bd.mono fun w hw => hC _ hw) (qq_bd_rho.mono fun w hw => hC _ hw),
    ← integral_div]
  have e2 : ∀ w, (2 * qq β w * Real.log (2 * qq β w)
      + 2 * qq β (rho w) * Real.log (2 * qq β (rho w))) / 2
      = Real.log 2 - Real.binEntropy (pr β w) := fun w => by
    rw [mul_log_two, mul_log_two, qq_rho, Real.binEntropy, qq]
    split_ifs <;> [skip; rw [sub_sub_cancel]] <;> ring
  rw [integral_congr_ae (ae_of_all _ e2), integral_sub (integrable_const _) binEntropy_int]
  simp [Hc]

omit [IsProbabilityMeasure β] in
lemma mix_rho : (mix β (β.map rho)).map rho = mix β (β.map rho) := by
  have h : (β.map rho).map rho = β := by
    rw [Measure.map_map measurable_rho measurable_rho]
    have : rho ∘ rho = id := funext rho_rho
    rw [this, Measure.map_id]
  rw [mix, Measure.map_smul _ measurable_rho.aemeasurable, Measure.map_add _ _ measurable_rho, h,
    add_comm]

/-- `JS(β, ρ_* β) = log 2 - H_β(w₁ | [w])`. -/
theorem JS_rho : JS β (β.map rho) = Real.log 2 - Hc β := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := β) measurable_rho.aemeasurable).2 inferInstance
  have := mix_prob (β := β) (γ := β.map rho)
  have h : klDiv (β.map rho) (mix β (β.map rho)) = klDiv β (mix β (β.map rho)) := by
    refine le_antisymm ?_ ?_
    · have := klDiv_map_le (μ := β) (ν := mix β (β.map rho)) measurable_rho
      rwa [mix_rho] at this
    · have := klDiv_map_le (μ := β.map rho) (ν := mix β (β.map rho)) measurable_rho
      rw [mix_rho, Measure.map_map measurable_rho measurable_rho,
        show rho ∘ rho = id from funext rho_rho, Measure.map_id] at this
      exact this
  rw [JS, h, kl_mix.2]; ring

/-- Inequality **(10.8)** for `β`. -/
def JSineq (β : Measure R) : Prop :=
  Real.log (4 / 3) ≤ JS β (β.map rho) + Real.log (3 / 2) * (Ek β - 1)

omit [IsProbabilityMeasure β] in
lemma JSineq_iff (h : Adm β) : JSineq β ↔ Hc β ≤ Real.log (3 / 2) * Ek β := by
  have := h.prob
  have e : Real.log (4 / 3) = Real.log 2 - Real.log (3 / 2) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  rw [JSineq, JS_rho, e]
  constructor <;> intro h <;> linarith

/-- **Theorem 14**, second part: `λ₊ = 3/2` iff every admissible law satisfies (10.8). -/
theorem theorem14_js : lamP = 3 / 2 ↔ ∀ β, Adm β → JSineq β := by
  have h32 : (3:ℝ) / 2 ≤ lamP := rate_bounds.2.2.1
  constructor
  · intro h β hβ
    rw [JSineq_iff hβ, ← h]; exact Hc_le_log hβ
  · intro h
    obtain ⟨β, hβ, hle⟩ := exists_adm
    have h1 := hle.trans ((JSineq_iff hβ).1 (h β hβ))
    have h2 := le_of_mul_le_mul_right h1 (by linarith [hβ.one_le])
    exact le_antisymm ((Real.log_le_log_iff (by linarith) (by norm_num)).1 h2) h32

omit [IsProbabilityMeasure β] in
/-- **Theorem 14**: laws with `E_β(k - 1) ≥ log(4/3)/log(3/2)` satisfy (10.8). -/
theorem theorem14_test (h : Real.log (4 / 3) / Real.log (3 / 2) ≤ Ek β - 1) : JSineq β := by
  have h0 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  rw [div_le_iff₀ h0] at h
  rw [JSineq]; linarith [JS_nonneg β (β.map rho)]

end Ray
end DZ
end Kol
