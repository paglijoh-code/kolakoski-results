/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import Foundations.Probability.Kakutani
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# The Hellinger affinity of infinite products

Let `P = ⨂ l i`, `Q₁ = ⨂ μ i`, `Q₂ = ⨂ ν i` on `ℕ → α`, `α` finite, every `l i` charging every
point, and `Q₁, Q₂ ≪ P`. Then

`∫ √(dQ₁/dP) √(dQ₂/dP) dP = lim_n ∏_{i < n} ρ(μ i, ν i)`

(`tendsto_prod_affinity`), the limit being decreasing (`integral_le_prod`). In words: the Hellinger
affinity of two products is the product of the factor affinities.

Proof: the conditional expectation of `dQ/dP` on the first `n` coordinates is the finite likelihood
ratio, and it converges to `dQ/dP` in `L¹` by Lévy's upward theorem; hence the square roots converge
in `L²`.

Consequences: two-sided bounds for the squared Hellinger distance by the factor losses `1 - ρ`
(`integral_sq_sub_le`, `le_integral_sq_sub`), total variation at most twice the Hellinger distance
(`abs_real_sub_le`), and a bound for the common mass (`integral_min_le_prod`).
-/

@[expose] public section

open Finset MeasureTheory Filter
open scoped Topology ENNReal

namespace Kakutani

section L2
variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}

/-- Cauchy–Schwarz for square integrable functions. -/
theorem sq_integral_mul_le {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    (∫ ω, f ω * g ω ∂P) ^ 2 ≤ (∫ ω, f ω ^ 2 ∂P) * ∫ ω, g ω ^ 2 ∂P := by
  have i1 := hf.integrable_sq
  have i2 := hg.integrable_sq
  have i3 : Integrable (fun ω => f ω * g ω) P := hf.integrable_mul hg
  have h : ∀ t : ℝ, 0 ≤ (∫ ω, f ω ^ 2 ∂P) * (t * t) + (2 * ∫ ω, f ω * g ω ∂P) * t +
      ∫ ω, g ω ^ 2 ∂P := by
    intro t
    have e : ∫ ω, (t * f ω + g ω) ^ 2 ∂P = (∫ ω, f ω ^ 2 ∂P) * (t * t) +
        (2 * ∫ ω, f ω * g ω ∂P) * t + ∫ ω, g ω ^ 2 ∂P := by
      have : ∀ ω, (t * f ω + g ω) ^ 2 = (t * t) * f ω ^ 2 + (2 * t) * (f ω * g ω) + g ω ^ 2 :=
        fun ω => by ring
      simp_rw [this]
      rw [integral_add (f := fun ω => (t * t) * f ω ^ 2 + (2 * t) * (f ω * g ω))
        ((i1.const_mul _).add (i3.const_mul _)) i2,
        integral_add (i1.const_mul _) (i3.const_mul _), integral_const_mul, integral_const_mul]
      ring
    rw [← e]; exact integral_nonneg fun ω => sq_nonneg _
  have := discrim_le_zero h
  rw [discrim] at this
  nlinarith

/-- `∫ a_n b_n → ∫ a b` when `a_n → a` and `b_n → b` in `L²`. -/
theorem tendsto_integral_mul {a b : Ω → ℝ} {A B : ℕ → Ω → ℝ} (ha : MemLp a 2 P)
    (hb : MemLp b 2 P) (hA : ∀ n, MemLp (A n) 2 P) (hB : ∀ n, MemLp (B n) 2 P) {C : ℝ}
    (hC : ∀ n, ∫ ω, B n ω ^ 2 ∂P ≤ C)
    (h1 : Tendsto (fun n => ∫ ω, (A n ω - a ω) ^ 2 ∂P) atTop (𝓝 0))
    (h2 : Tendsto (fun n => ∫ ω, (B n ω - b ω) ^ 2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, A n ω * B n ω ∂P) atTop (𝓝 (∫ ω, a ω * b ω ∂P)) := by
  have dA := fun n => (hA n).sub ha
  have dB := fun n => (hB n).sub hb
  have e : ∀ n, ∫ ω, A n ω * B n ω ∂P - ∫ ω, a ω * b ω ∂P =
      ∫ ω, (A n ω - a ω) * B n ω ∂P + ∫ ω, a ω * (B n ω - b ω) ∂P := fun n => by
    have i1 : Integrable (fun ω => A n ω * B n ω) P := (hA n).integrable_mul (hB n)
    have i2 : Integrable (fun ω => a ω * b ω) P := ha.integrable_mul hb
    have i3 : Integrable (fun ω => (A n ω - a ω) * B n ω) P := (dA n).integrable_mul (hB n)
    have i4 : Integrable (fun ω => a ω * (B n ω - b ω)) P := ha.integrable_mul (dB n)
    rw [← integral_sub i1 i2, ← integral_add i3 i4]
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)
  have b1 : ∀ n, |∫ ω, (A n ω - a ω) * B n ω ∂P| ≤ √((∫ ω, (A n ω - a ω) ^ 2 ∂P) * C) :=
    fun n => Real.abs_le_sqrt ((sq_integral_mul_le (dA n) (hB n)).trans
      (mul_le_mul_of_nonneg_left (hC n) (integral_nonneg fun _ => sq_nonneg _)))
  have b2 : ∀ n, |∫ ω, a ω * (B n ω - b ω) ∂P| ≤
      √((∫ ω, a ω ^ 2 ∂P) * ∫ ω, (B n ω - b ω) ^ 2 ∂P) :=
    fun n => Real.abs_le_sqrt (sq_integral_mul_le ha (dB n))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have l1 := (h1.mul_const C).sqrt
  have l2 := (h2.const_mul (∫ ω, a ω ^ 2 ∂P)).sqrt
  have l := l1.add l2
  simp only [zero_mul, mul_zero, Real.sqrt_zero, add_zero] at l
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) l
  rw [e, Real.norm_eq_abs]
  exact (abs_add_le _ _).trans (add_le_add (b1 n) (b2 n))

end L2

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

omit [Fintype α] [MeasurableSingletonClass α] in
theorem comap_restrict_mono {m n : ℕ} (h : m ≤ n) :
    MeasurableSpace.comap ((range m).restrict (π := fun _ => α)) MeasurableSpace.pi ≤
      MeasurableSpace.comap ((range n).restrict (π := fun _ => α)) MeasurableSpace.pi := by
  have : (range m).restrict (π := fun _ => α) =
      Finset.restrict₂ (π := fun _ => α) (range_mono h) ∘ (range n).restrict := rfl
  rw [this, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (Finset.measurable_restrict₂ _).comap_le

/-- The filtration of the first `n` coordinates. -/
def coordFiltration (α : Type*) [MeasurableSpace α] :
    Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → α)) where
  seq n := MeasurableSpace.comap ((range n).restrict (π := fun _ => α)) MeasurableSpace.pi
  mono' _ _ h := comap_restrict_mono h
  le' n := (Finset.measurable_restrict (range n)).comap_le

omit [Fintype α] [MeasurableSingletonClass α] in
theorem iSup_coordFiltration : ⨆ n, coordFiltration α n = MeasurableSpace.pi := by
  refine le_antisymm (iSup_le fun n => (coordFiltration α).le n) ?_
  refine iSup_le fun i => ?_
  refine le_trans ?_ (le_iSup _ (i + 1))
  have : (fun x : ℕ → α => x i) = (fun y : range (i + 1) → α => y ⟨i, by simp⟩) ∘
      (range (i + 1)).restrict := rfl
  rw [this, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le

section product
variable (l μ ν : ℕ → Measure α) [∀ i, IsProbabilityMeasure (l i)]
  [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]

/-- Integrals of functions of the first `n` coordinates are finite sums. -/
theorem integral_restrict (n : ℕ) (φ : (range n → α) → ℝ) :
    ∫ x, φ ((range n).restrict x) ∂(Measure.infinitePi l) =
      ∑ y, (∏ j : range n, mass (l j) (y j)) * φ y := by
  have h1 := integral_map (μ := Measure.infinitePi l)
    (Finset.measurable_restrict (X := fun _ => α) (range n)).aemeasurable
    (f := φ) (measurable_of_finite φ).aestronglyMeasurable
  rw [← h1, Measure.infinitePi_map_restrict, integral_fintype .of_finite]
  refine sum_congr rfl fun y _ => ?_
  rw [smul_eq_mul, Measure.real, ← Set.univ_pi_singleton, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

/-- The square root of the likelihood ratio on the first `n` coordinates. -/
noncomputable def rootRatio (n : ℕ) (x : ℕ → α) : ℝ :=
  wordRatio (fun j : range n => mass (l j)) (fun j => mass (μ j)) ((range n).restrict x)

/-- The density `dQ/dP` as a real function. -/
noncomputable def pdens (x : ℕ → α) : ℝ :=
  ((Measure.infinitePi μ).rnDeriv (Measure.infinitePi l) x).toReal

omit [∀ i, IsProbabilityMeasure (l i)] [∀ i, IsProbabilityMeasure (μ i)] in
theorem measurable_rootRatio (n : ℕ) : Measurable[coordFiltration α n] (rootRatio l μ n) :=
  (measurable_of_finite (wordRatio (fun j : range n => mass (l j)) fun j => mass (μ j))).comp
    (comap_measurable _)

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem memLp_rootRatio (n : ℕ) : MemLp (rootRatio l μ n) 2 (Measure.infinitePi l) := by
  have h : MemLp (wordRatio (fun j : range n => mass (l j)) fun j => mass (μ j)) 2
      ((Measure.infinitePi l).map (range n).restrict) := by
    rw [Measure.infinitePi_map_restrict]; exact .of_discrete
  exact h.comp_of_map (Finset.measurable_restrict _).aemeasurable

variable (hl : ∀ i a, l i {a} ≠ 0)
include hl

omit [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] in
/-- The affinity on the first `n` coordinates. -/
theorem integral_rootRatio_mul (n : ℕ) :
    ∫ x, rootRatio l μ n x * rootRatio l ν n x ∂(Measure.infinitePi l) =
      ∏ i ∈ range n, hellinger (μ i) (ν i) := by
  unfold rootRatio
  rw [integral_restrict l n (fun y => wordRatio (fun j : range n => mass (l j))
    (fun j => mass (μ j)) y * wordRatio (fun j : range n => mass (l j)) (fun j => mass (ν j)) y),
    ← prod_coe_sort (range n) (fun i => hellinger (μ i) (ν i))]
  unfold hellinger affinity wordRatio
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  have h0 := mass_pos (l j) (hl j (y j))
  unfold ratio
  rw [← Real.sqrt_mul (div_nonneg (mass_nonneg _ _) h0.le),
    show mass (μ j) (y j) / mass (l j) (y j) * (mass (ν j) (y j) / mass (l j) (y j)) =
      mass (μ j) (y j) * mass (ν j) (y j) / mass (l j) (y j) ^ 2 by field_simp,
    Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq h0.le, mul_div_cancel₀ _ h0.ne']

/-- The finite likelihood ratio is the conditional expectation of the density. -/
theorem condExp_pdens (hac : Measure.infinitePi μ ≪ Measure.infinitePi l) (n : ℕ) :
    (Measure.infinitePi l)[pdens l μ | coordFiltration α n] =ᵐ[Measure.infinitePi l]
      fun x => rootRatio l μ n x ^ 2 := by
  classical
  have iR := (memLp_rootRatio l μ n).integrable_sq
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((coordFiltration α).le n)
    Measure.integrable_toReal_rnDeriv (fun _ _ _ => iR.integrableOn) (fun A hA _ => ?_)
    ((measurable_rootRatio l μ n).pow_const 2).stronglyMeasurable.aestronglyMeasurable).symm
  obtain ⟨T, hT, rfl⟩ := hA
  have mT : MeasurableSet ((range n).restrict (π := fun _ => α) ⁻¹' T) :=
    Finset.measurable_restrict _ hT
  rw [Measure.setIntegral_toReal_rnDeriv hac, ← integral_indicator mT]
  have e : ∀ x : ℕ → α, ((range n).restrict (π := fun _ => α) ⁻¹' T).indicator
      (fun x => rootRatio l μ n x ^ 2) x = (fun y => if y ∈ T then
        wordRatio (fun j : range n => mass (l j)) (fun j => mass (μ j)) y ^ 2 else 0)
        ((range n).restrict x) := fun x => by
    simp only [Set.indicator_apply, Set.mem_preimage, rootRatio]
  simp only [e]
  rw [integral_restrict l n (fun y => if y ∈ T then
        wordRatio (fun j : range n => mass (l j)) (fun j => mass (μ j)) y ^ 2 else 0)]
  have h2 := infinitePi_cylinder_toReal μ (range n) (univ.filter (· ∈ T))
  have h3 : cylinder (range n) ((univ.filter (· ∈ T) : Finset (range n → α)) : Set (range n → α)) =
      (range n).restrict (π := fun _ => α) ⁻¹' T := by ext; simp [cylinder]
  rw [h3] at h2
  rw [Measure.real, h2, sum_filter]
  refine sum_congr rfl fun y _ => ?_
  split_ifs
  · exact (prod_v_eq (m := fun j : range n => mass (l j)) (v := fun j : range n => mass (μ j))
      (fun j a => mass_pos (l j) (hl j a)) (fun j a => mass_nonneg _ _) y).symm
  · rw [mul_zero]

/-- The square roots of the finite likelihood ratios converge in `L²`. -/
theorem tendsto_rootRatio (hac : Measure.infinitePi μ ≪ Measure.infinitePi l) :
    Tendsto (fun n => ∫ x, (rootRatio l μ n x - √(pdens l μ x)) ^ 2 ∂(Measure.infinitePi l))
      atTop (𝓝 0) := by
  have mp : Measurable (pdens l μ) := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have ip : Integrable (pdens l μ) (Measure.infinitePi l) := Measure.integrable_toReal_rnDeriv
  have h1 := tendsto_eLpNorm_condExp (μ := Measure.infinitePi l) (ℱ := coordFiltration α)
    (pdens l μ)
  rw [iSup_coordFiltration, condExp_of_stronglyMeasurable le_rfl mp.stronglyMeasurable ip] at h1
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  have iR := fun n => (memLp_rootRatio l μ n).integrable_sq
  have h3 : ∀ n, (eLpNorm ((Measure.infinitePi l)[pdens l μ | coordFiltration α n] - pdens l μ) 1
      (Measure.infinitePi l)).toReal =
      ∫ x, |rootRatio l μ n x ^ 2 - pdens l μ x| ∂(Measure.infinitePi l) := fun n => by
    rw [eLpNorm_one_eq_lintegral_eNorm, ← integral_norm_eq_lintegral_eNorm
      (integrable_condExp.sub ip).aestronglyMeasurable]
    · refine integral_congr_ae ?_
      filter_upwards [condExp_pdens l μ hl hac n] with x hx
      rw [Pi.sub_apply, hx, Real.norm_eq_abs]
    · exact (integrable_condExp.sub ip).aestronglyMeasurable
  refine squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_)
    (h2.congr h3)
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) ((iR n).sub ip).abs
    (ae_of_all _ fun x => ?_)
  have a0 : 0 ≤ rootRatio l μ n x := wordRatio_nonneg _
  have b0 := Real.sqrt_nonneg (pdens l μ x)
  have b1 : √(pdens l μ x) ^ 2 = pdens l μ x := Real.sq_sqrt ENNReal.toReal_nonneg
  simp only
  have e : |rootRatio l μ n x ^ 2 - pdens l μ x| =
      (rootRatio l μ n x + √(pdens l μ x)) * |rootRatio l μ n x - √(pdens l μ x)| := by
    conv_lhs => rw [← b1]
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg a0 b0)]
  rw [e, ← sq_abs, sq]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_le]; constructor <;> linarith

omit hl [Fintype α] [MeasurableSingletonClass α] [∀ i, IsProbabilityMeasure (l i)]
  [∀ i, IsProbabilityMeasure (μ i)] in
theorem memLp_sqrt_pdens [IsFiniteMeasure (Measure.infinitePi μ)] :
    MemLp (fun x => √(pdens l μ x)) 2 (Measure.infinitePi l) := by
  have mp : Measurable (pdens l μ) := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  refine (memLp_two_iff_integrable_sq mp.sqrt.aestronglyMeasurable).2 ?_
  have : ∀ x, √(pdens l μ x) ^ 2 = pdens l μ x := fun x => Real.sq_sqrt ENNReal.toReal_nonneg
  simp only [this]
  exact Measure.integrable_toReal_rnDeriv

/-- **The affinity of two infinite products is the product of the factor affinities.** -/
theorem tendsto_prod_affinity (h1 : Measure.infinitePi μ ≪ Measure.infinitePi l)
    (h2 : Measure.infinitePi ν ≪ Measure.infinitePi l) :
    Tendsto (fun n => ∏ i ∈ range n, hellinger (μ i) (ν i)) atTop
      (𝓝 (∫ x, √(pdens l μ x) * √(pdens l ν x) ∂(Measure.infinitePi l))) := by
  refine (tendsto_integral_mul (memLp_sqrt_pdens l μ) (memLp_sqrt_pdens l ν)
    (memLp_rootRatio l μ) (memLp_rootRatio l ν) (C := 1) (fun n => ?_)
    (tendsto_rootRatio l μ hl h1) (tendsto_rootRatio l ν hl h2)).congr
    (integral_rootRatio_mul l μ ν hl)
  simp only [sq]
  rw [integral_rootRatio_mul l ν ν hl]
  exact prod_le_one₀ (fun i _ => hellinger_nonneg _ _) fun i _ => hellinger_le_one _ _

theorem integral_le_prod (h1 : Measure.infinitePi μ ≪ Measure.infinitePi l)
    (h2 : Measure.infinitePi ν ≪ Measure.infinitePi l) (n : ℕ) :
    ∫ x, √(pdens l μ x) * √(pdens l ν x) ∂(Measure.infinitePi l) ≤
      ∏ i ∈ range n, hellinger (μ i) (ν i) := by
  refine Antitone.le_of_tendsto (antitone_nat_of_succ_le fun k => ?_)
    (tendsto_prod_affinity l μ ν hl h1 h2) n
  rw [prod_range_succ]
  exact mul_le_of_le_one_right (prod_nonneg fun i _ => hellinger_nonneg _ _)
    (hellinger_le_one _ _)

omit hl [Fintype α] [MeasurableSingletonClass α] in
/-- `∫ (√(dQ₁/dP) − √(dQ₂/dP))² dP = 2 − 2 ∫ √(dQ₁/dP) √(dQ₂/dP) dP`. -/
theorem integral_sq_sub (h1 : Measure.infinitePi μ ≪ Measure.infinitePi l)
    (h2 : Measure.infinitePi ν ≪ Measure.infinitePi l) :
    ∫ x, (√(pdens l μ x) - √(pdens l ν x)) ^ 2 ∂(Measure.infinitePi l) =
      2 - 2 * ∫ x, √(pdens l μ x) * √(pdens l ν x) ∂(Measure.infinitePi l) := by
  have M1 := memLp_sqrt_pdens l μ
  have M2 := memLp_sqrt_pdens l ν
  have i3 : Integrable (fun x => √(pdens l μ x) * √(pdens l ν x)) (Measure.infinitePi l) :=
    M1.integrable_mul M2
  have one : ∀ (κ : ℕ → Measure α) [∀ i, IsProbabilityMeasure (κ i)],
      Measure.infinitePi κ ≪ Measure.infinitePi l →
      ∫ x, √(pdens l κ x) ^ 2 ∂(Measure.infinitePi l) = 1 := by
    intro κ _ h
    have : ∀ x, √(pdens l κ x) ^ 2 = pdens l κ x := fun x => Real.sq_sqrt ENNReal.toReal_nonneg
    simp only [this]
    unfold pdens
    rw [Measure.integral_toReal_rnDeriv h]; simp
  have e : ∀ x, (√(pdens l μ x) - √(pdens l ν x)) ^ 2 =
      √(pdens l μ x) ^ 2 + √(pdens l ν x) ^ 2 - 2 * (√(pdens l μ x) * √(pdens l ν x)) :=
    fun x => by ring
  simp only [e]
  rw [integral_sub (f := fun x => √(pdens l μ x) ^ 2 + √(pdens l ν x) ^ 2)
    (M1.integrable_sq.add M2.integrable_sq) (i3.const_mul 2),
    integral_add M1.integrable_sq M2.integrable_sq, one μ h1, one ν h2, integral_const_mul]
  norm_num

/-- Upper bound for the squared Hellinger distance of two products by the factor losses. -/
theorem integral_sq_sub_le (h1 : Measure.infinitePi μ ≪ Measure.infinitePi l)
    (h2 : Measure.infinitePi ν ≪ Measure.infinitePi l) {B : ℝ}
    (hB : ∀ n, ∑ i ∈ range n, (1 - hellinger (μ i) (ν i)) ≤ B) :
    ∫ x, (√(pdens l μ x) - √(pdens l ν x)) ^ 2 ∂(Measure.infinitePi l) ≤ 2 * B := by
  rw [integral_sq_sub l μ ν h1 h2]
  have h : 1 - B ≤ ∫ x, √(pdens l μ x) * √(pdens l ν x) ∂(Measure.infinitePi l) := by
    refine ge_of_tendsto' (tendsto_prod_affinity l μ ν hl h1 h2) fun n => ?_
    have := one_sub_prod_le_sum (range n) (fun i => 1 - hellinger (μ i) (ν i))
      (fun i _ => sub_nonneg.2 (hellinger_le_one _ _))
      (fun i _ => by linarith [hellinger_nonneg (μ i) (ν i)])
    simp only [sub_sub_cancel] at this
    linarith [hB n]
  linarith

/-- Lower bound for the squared Hellinger distance of two products by the factor losses. -/
theorem le_integral_sq_sub (h1 : Measure.infinitePi μ ≪ Measure.infinitePi l)
    (h2 : Measure.infinitePi ν ≪ Measure.infinitePi l) (n : ℕ) :
    2 * (1 - Real.exp (-∑ i ∈ range n, (1 - hellinger (μ i) (ν i)))) ≤
      ∫ x, (√(pdens l μ x) - √(pdens l ν x)) ^ 2 ∂(Measure.infinitePi l) := by
  rw [integral_sq_sub l μ ν h1 h2]
  have h := integral_le_prod l μ ν hl h1 h2 n
  have h3 : ∏ i ∈ range n, hellinger (μ i) (ν i) ≤
      Real.exp (-∑ i ∈ range n, (1 - hellinger (μ i) (ν i))) := by
    rw [← sum_neg_distrib, Real.exp_sum]
    refine prod_le_prod₀ (fun i _ => hellinger_nonneg _ _) fun i _ => ?_
    have := Real.add_one_le_exp (-(1 - hellinger (μ i) (ν i)))
    linarith
  linarith

omit hl [Fintype α] [MeasurableSingletonClass α] in
/-- Total variation is at most twice the Hellinger distance. -/
theorem abs_real_sub_le (h1 : Measure.infinitePi μ ≪ Measure.infinitePi l)
    (h2 : Measure.infinitePi ν ≪ Measure.infinitePi l) (A : Set (ℕ → α)) :
    |(Measure.infinitePi μ).real A - (Measure.infinitePi ν).real A| ≤
      2 * √(∫ x, (√(pdens l μ x) - √(pdens l ν x)) ^ 2 ∂(Measure.infinitePi l)) := by
  have M1 := memLp_sqrt_pdens l μ
  have M2 := memLp_sqrt_pdens l ν
  have q1 : ∀ x, √(pdens l μ x) ^ 2 = pdens l μ x := fun x => Real.sq_sqrt ENNReal.toReal_nonneg
  have q2 : ∀ x, √(pdens l ν x) ^ 2 = pdens l ν x := fun x => Real.sq_sqrt ENNReal.toReal_nonneg
  have i1 : Integrable (pdens l μ) (Measure.infinitePi l) := Measure.integrable_toReal_rnDeriv
  have i2 : Integrable (pdens l ν) (Measure.infinitePi l) := Measure.integrable_toReal_rnDeriv
  have o1 : ∫ x, pdens l μ x ∂(Measure.infinitePi l) = 1 :=
    (Measure.integral_toReal_rnDeriv h1).trans (by simp)
  have o2 : ∫ x, pdens l ν x ∂(Measure.infinitePi l) = 1 :=
    (Measure.integral_toReal_rnDeriv h2).trans (by simp)
  have e1 : (Measure.infinitePi μ).real A = ∫ x in A, pdens l μ x ∂(Measure.infinitePi l) :=
    (Measure.setIntegral_toReal_rnDeriv h1 A).symm
  have e2 : (Measure.infinitePi ν).real A = ∫ x in A, pdens l ν x ∂(Measure.infinitePi l) :=
    (Measure.setIntegral_toReal_rnDeriv h2 A).symm
  rw [e1, e2, ← integral_sub i1.integrableOn i2.integrableOn]
  have b1 : |∫ x in A, (pdens l μ x - pdens l ν x) ∂(Measure.infinitePi l)| ≤
      ∫ x, |pdens l μ x - pdens l ν x| ∂(Measure.infinitePi l) :=
    abs_integral_le_integral_abs.trans
      (setIntegral_le_integral (i1.sub i2).abs (ae_of_all _ fun _ => abs_nonneg _))
  refine b1.trans ?_
  have e3 : ∀ x, |pdens l μ x - pdens l ν x| =
      |√(pdens l μ x) - √(pdens l ν x)| * (√(pdens l μ x) + √(pdens l ν x)) := fun x => by
    conv_lhs => rw [← q1 x, ← q2 x]
    rw [sq_sub_sq, abs_mul, mul_comm,
      abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  simp only [e3]
  have cs := sq_integral_mul_le (M1.sub M2).abs (M1.add M2)
  simp only [Pi.abs_apply, Pi.sub_apply, Pi.add_apply, sq_abs] at cs
  have S : ∫ x, (√(pdens l μ x) + √(pdens l ν x)) ^ 2 ∂(Measure.infinitePi l) ≤ 4 := by
    have : ∫ x, (√(pdens l μ x) + √(pdens l ν x)) ^ 2 ∂(Measure.infinitePi l) ≤
        ∫ x, (2 * pdens l μ x + 2 * pdens l ν x) ∂(Measure.infinitePi l) := by
      refine integral_mono (M1.add M2).integrable_sq ((i1.const_mul 2).add (i2.const_mul 2))
        fun x => ?_
      have := q1 x; have := q2 x
      simp only
      nlinarith [sq_nonneg (√(pdens l μ x) - √(pdens l ν x))]
    rw [integral_add (i1.const_mul 2) (i2.const_mul 2), integral_const_mul, integral_const_mul,
      o1, o2] at this
    linarith
  have H0 : 0 ≤ ∫ x, (√(pdens l μ x) - √(pdens l ν x)) ^ 2 ∂(Measure.infinitePi l) :=
    integral_nonneg fun _ => sq_nonneg _
  refine Real.le_sqrt_of_sq_le (cs.trans (mul_le_mul_of_nonneg_left S H0)) |>.trans ?_
  rw [Real.sqrt_mul H0, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le, mul_comm]

/-- The common mass of `P` and `Q ≪ P` is at most every finite product of affinities. -/
theorem integral_min_le_prod (h1 : Measure.infinitePi μ ≪ Measure.infinitePi l) (n : ℕ) :
    ∫ x, min (pdens l μ x) 1 ∂(Measure.infinitePi l) ≤
      ∏ i ∈ range n, hellinger (μ i) (l i) := by
  refine le_trans ?_ (integral_le_prod l μ l hl h1 Measure.AbsolutelyContinuous.rfl n)
  have M1 := memLp_sqrt_pdens l μ
  have M2 := memLp_sqrt_pdens l l
  refine integral_mono_of_nonneg
    (ae_of_all _ fun _ => le_min ENNReal.toReal_nonneg zero_le_one) (M1.integrable_mul M2) ?_
  filter_upwards [Measure.rnDeriv_self (Measure.infinitePi l)] with x hx
  have e : pdens l l x = 1 := by unfold pdens; rw [hx]; simp
  have h0 : 0 ≤ pdens l μ x := ENNReal.toReal_nonneg
  simp only [e, Real.sqrt_one, mul_one]
  rcases le_total (pdens l μ x) 1 with h | h
  · rw [min_eq_left h]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  · rw [min_eq_right h]; exact Real.one_le_sqrt.2 h

end product

end Kakutani

end
