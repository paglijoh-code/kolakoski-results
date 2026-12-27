import FLMain
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! free-levels: Lemma 4 for every law on X, the chain with parameter r, and the parts of the
corollaries that do not use other notes. Statements that quote another note take its result as a
hypothesis. -/
namespace Kol.FL
open Kol.TT Kol.TZ Kol.FG Set MeasureTheory Filter Topology ProbabilityTheory
open Kol.OM (cpl)

/-- **Lemma 4** for every law on X: each letter has a frequency between 0.4766 and 0.5234. -/
theorem band_all {μ : Law} (h : μ ∈ MX) : 4766/10000 ≤ freq μ ∧ freq μ ≤ 5234/10000 := by
  have := MX.prob h
  let A : Set (ℤ → Bool) := {x | x 0 = true}
  have mA : MeasurableSet A := measurableSet_letter true
  have g : ∀ᵐ ω ∂μ, 4766/10000 ≤ freq (cK μ ω) ∧ freq (cK μ ω) ≤ 5234/10000 := by
    filter_upwards [cK_mem h,cK_ergodic h] with ω a b using band_freq ⟨a,b⟩
  have m : Measurable fun ω => freq (cK μ ω) := ((cK μ).measurable_coe mA).ennreal_toReal
  have i : Integrable (fun ω => freq (cK μ ω)) μ := .of_bound m.aestronglyMeasurable 1
    (.of_forall fun ω => by
      have := MX.prob h
      have k : 0 ≤ freq (cK μ ω) := measureReal_nonneg
      rw [Real.norm_of_nonneg k]; exact measureReal_le_one)
  have e : freq μ = ∫ ω, freq (cK μ ω) ∂μ := by
    have a : (μ.bind (cK μ)) A = μ A := congrArg (fun q : Law => q A) bind_cK
    rw [Measure.bind_apply mA (cK μ).aemeasurable] at a
    change (μ A).toReal = ∫ ω, ((cK μ ω) A).toReal ∂μ
    rw [← a,integral_toReal ((cK μ).measurable_coe mA).aemeasurable
      (.of_forall fun ω => measure_lt_top _ _)]
  rw [e]
  constructor
  · have := integral_mono_ae (integrable_const _) i (g.mono fun _ a => a.1)
    simpa using this
  · have := integral_mono_ae i (integrable_const _) (g.mono fun _ a => a.2)
    simpa using this

/-- The chain of the introduction: a stationary law with masses a, b, p, t on A1, A2, P, T gives
the free types the mass 1/(2+1/(2(1-r))). -/
theorem chain_mass {r a b p t : ℝ} (hr : r < 1) (h1 : a = p/2) (h2 : b = p/2) (h3 : p = b+(1-r)*t)
    (_h4 : t = a+r*t) (h : a+b+p+t = 1) : a+b = 1/(2+1/(2*(1-r))) := by
  have q : 1-r ≠ 0 := by linarith
  have s : t = p/(2*(1-r)) := by field_simp; linarith
  have c : 0 < 2+1/(2*(1-r)) := by have : 0 < 1-r := by linarith
                                   positivity
  rw [eq_div_iff c.ne']
  rw [show (a+b)*(2+1/(2*(1-r))) = 2*(a+b)+(a+b)/(2*(1-r)) by ring,h1,h2]
  rw [show p/2+p/2 = p by ring,← s]
  linarith

/-- Remark 4: a third and second term of at least 1/405 in (6b) would give 2/5. -/
theorem remark_four (hn : ¬ Ergodic (zsh 1) nu) (h : 1/405 ≤
    1/3*Ex (fun η => fA false η*(Bd η+(2*mb η-3)))+(Ex fU-Wc/6)) : bal ≤ 2/5 := by
  have := six_b hn; linarith

/-- The conclusion of Corollary 2 from a balanced mass above 81/202. -/
theorem corollary_two (h : 81/202 < bal) : Ergodic (zsh 1) nu ∧
    ∀ᵐ x ∂nu, Tendsto (fun n : ℕ => ((TT.wd x 0 n).count true : ℝ)/n) atTop (𝓝 (1/2)) := by
  have e := ergodic_of h
  have f : freq nu = 1/2 := by have := mb_nu; unfold mb at this; linarith
  refine ⟨e,?_⟩
  filter_upwards [typ_ae ⟨nu_mem,e⟩] with x a
  rw [← f]; exact a.2

/-- The number in Corollary 1(b). -/
theorem entropy_number : 0.5989 < 121/202*(Real.binEntropy 0.4922/Real.log 2) := by
  have a := abs_le.1 (Real.abs_log_sub_add_sum_range_le (x := 0.0156) (by norm_num [abs_of_pos]) 3)
  have b := abs_le.1 (Real.abs_log_sub_add_sum_range_le (x := -0.0156) (by norm_num [abs_of_pos]) 3)
  have l := Real.log_two_gt_d9
  have p : 0 < Real.log 2 := by linarith
  norm_num [Finset.sum_range_succ,abs_of_pos] at a b
  have c : Real.binEntropy 0.4922 = Real.log 2-
      (0.4922*Real.log (2461/2500)+0.5078*Real.log (2539/2500)) := by
    have L {t : ℝ} (ht : t ≠ 0) : Real.log (t/2) = Real.log t-Real.log 2 :=
      Real.log_div ht (by norm_num)
    rw [Real.binEntropy,Real.log_inv,Real.log_inv,
      show (0.4922:ℝ) = 2461/2500/2 by norm_num,show (1:ℝ)-2461/2500/2 = 2539/2500/2 by norm_num,
      L (t := 2461/2500) (by norm_num),L (t := 2539/2500) (by norm_num)]
    ring
  rw [c,← mul_div_assoc,lt_div_iff₀ p]
  linarith [a.2,b.2]

/-- The number in Corollary 1(c), from the formula for κ quoted from the note on Dekking's law. -/
theorem return_number (hn : ¬ Ergodic (zsh 1) nu) {κ γ : ℝ} (hγ : Real.log (3/2) ≤ γ)
    (h : κ = 1+bal*Real.log 2/γ) : κ < 1.6855 := by
  have b := theorem_b hn
  have l := Real.log_two_gt_d9
  have m := Real.log_two_lt_d9
  have t := abs_le.1 (Real.abs_log_sub_add_sum_range_le (x := 1/3) (by norm_num [abs_of_pos]) 12)
  norm_num [Finset.sum_range_succ,abs_of_pos] at t
  have u : Real.log (3/2) = -Real.log (2/3) := by rw [← Real.log_inv]; norm_num
  have g : 0 < γ := by rw [u] at hγ; linarith [t.2]
  have c : bal*Real.log 2/γ < 0.6855 := by
    rw [div_lt_iff₀ g]
    have : bal*Real.log 2 ≤ 81/202*Real.log 2 := mul_le_mul_of_nonneg_right b (by linarith)
    rw [u] at hγ
    linarith [t.2]
  rw [h]; linarith

#print axioms band_all
#print axioms chain_mass
#print axioms corollary_two
#print axioms entropy_number
#print axioms return_number
end Kol.FL
