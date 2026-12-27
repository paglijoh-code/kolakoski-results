/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import Mathlib.Analysis.InnerProductSpace.MeanErgodic
public import Mathlib.Dynamics.Ergodic.Function
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The mean ergodic theorem for an ergodic map

For an ergodic map `f` of a probability space and `g ∈ L²`, the Birkhoff averages of `g` converge
in `L¹` to the constant `∫ g`: `Ergodic.tendsto_integral_abs_birkhoffAverage_sub`.
This is von Neumann's theorem (`ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection`)
for the Koopman operator, whose fixed vectors are the constants.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

public section

namespace Ergodic

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X}

/-- The Birkhoff averages of the Koopman operator on `L²` are the Birkhoff averages of the
function. -/
theorem _root_.MeasureTheory.MeasurePreserving.coeFn_birkhoffAverage_toLp
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → X} (hmp : MeasurePreserving f μ μ)
    {g : X → ℝ} (hg : MemLp g 2 μ) (N : ℕ) :
    ((birkhoffAverage ℝ (Lp.compMeasurePreservingₗᵢ ℝ f hmp).toContinuousLinearMap _root_.id N
      (hg.toLp g) : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ] birkhoffAverage ℝ f g N := by
  let U : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := (Lp.compMeasurePreservingₗᵢ ℝ f hmp).toContinuousLinearMap
  have hit : ∀ n : ℕ, (U^[n] (hg.toLp g) : X → ℝ) =ᵐ[μ] g ∘ f^[n] := by
    intro n
    induction n with
    | zero => simpa using hg.coeFn_toLp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ]
      have h1 := Lp.coeFn_compMeasurePreserving (U^[n] (hg.toLp g)) hmp
      exact h1.trans (hmp.quasiMeasurePreserving.ae_eq_comp ih)
  have hs : ∀ N : ℕ, ((∑ n ∈ Finset.range N, U^[n] (hg.toLp g) : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ]
      fun x => ∑ n ∈ Finset.range N, g (f^[n] x) := by
    intro N
    induction N with
    | zero => simpa using! Lp.coeFn_zero ℝ 2 μ
    | succ N ih =>
      rw [Finset.sum_range_succ]
      filter_upwards [Lp.coeFn_add (∑ n ∈ Finset.range N, U^[n] (hg.toLp g))
        (U^[N] (hg.toLp g)), ih, hit N] with x h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3, Finset.sum_range_succ]; rfl
  have : birkhoffAverage ℝ U _root_.id N (hg.toLp g) =
      (N : ℝ)⁻¹ • ∑ n ∈ Finset.range N, U^[n] (hg.toLp g) := rfl
  change ((birkhoffAverage ℝ U _root_.id N (hg.toLp g) : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ] _
  rw [this]
  filter_upwards [Lp.coeFn_smul (N : ℝ)⁻¹ (∑ n ∈ Finset.range N, U^[n] (hg.toLp g)), hs N]
    with x h1 h2
  rw [h1, Pi.smul_apply, h2]; rfl

/-- **Mean ergodic theorem**, `L¹` form for an ergodic map. -/
theorem tendsto_integral_abs_birkhoffAverage_sub (hf : Ergodic f μ) {g : X → ℝ}
    (hg : MemLp g 2 μ) :
    Tendsto (fun N : ℕ => ∫ x, |birkhoffAverage ℝ f g N x - ∫ y, g y ∂μ| ∂μ) atTop (𝓝 0) := by
  have hmp := hf.toMeasurePreserving
  let U : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := (Lp.compMeasurePreservingₗᵢ ℝ f hmp).toContinuousLinearMap
  have hU : ‖U‖ ≤ 1 := LinearIsometry.norm_toContinuousLinearMap_le _
  have hlim := U.tendsto_birkhoffAverage_orthogonalProjection hU (hg.toLp g)
  set h : Lp ℝ 2 μ := ((U.eqLocus (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)).orthogonalProjectionOnto
    (hg.toLp g) : Lp ℝ 2 μ) with hh
  -- the limit is a constant
  have hfix : U h = h := by
    exact ((U.eqLocus (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)).orthogonalProjectionOnto (hg.toLp g)).2
  obtain ⟨c, hc⟩ : ∃ c, h =ᵐ[μ] Function.const X c := by
    refine hf.ae_eq_const_of_ae_eq_comp_ae (Lp.aestronglyMeasurable h) ?_
    have := Lp.coeFn_compMeasurePreserving h hmp
    have h2 : Lp.compMeasurePreserving f hmp h = h := hfix
    rw [h2] at this
    exact this.symm
  have hav := fun N => hmp.coeFn_birkhoffAverage_toLp hg N
  have hgi : Integrable g μ := hg.integrable one_le_two
  have hAi : ∀ N, Integrable (birkhoffAverage ℝ f g N) μ := fun N =>
    ((Lp.memLp _).integrable one_le_two).congr (hav N)
  -- `L¹` convergence to `c`
  have h1 : Tendsto (fun N : ℕ => ∫ x, |birkhoffAverage ℝ f g N x - c| ∂μ) atTop (𝓝 0) := by
    have h0 : Tendsto (fun N => ‖birkhoffAverage ℝ U _root_.id N (hg.toLp g) - h‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hlim
    refine squeeze_zero (fun N => integral_nonneg fun x => abs_nonneg _) (fun N => ?_) h0
    set u := birkhoffAverage ℝ U _root_.id N (hg.toLp g) - h with hu
    have hae : (fun x => |birkhoffAverage ℝ f g N x - c|) =ᵐ[μ] fun x => ‖u x‖ := by
      filter_upwards [Lp.coeFn_sub (birkhoffAverage ℝ U _root_.id N (hg.toLp g)) h, hav N, hc]
        with x a1 a2 a3
      rw [a1, Pi.sub_apply, a2, a3]; rfl
    rw [integral_congr_ae hae, Lp.norm_def,
      integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable u), ← eLpNorm_one_eq_lintegral_eNorm]
    · exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u)
        (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)
    · exact Lp.aestronglyMeasurable u
  -- the constant is the integral
  have hint : ∀ N : ℕ, N ≠ 0 → ∫ x, birkhoffAverage ℝ f g N x ∂μ = ∫ x, g x ∂μ := by
    intro N hN
    have : ∀ n, ∫ x, g (f^[n] x) ∂μ = ∫ x, g x ∂μ := fun n => by
      have hm := hmp.iterate n
      rw [← integral_map hm.measurable.aemeasurable (by rw [hm.map_eq]; exact hgi.aestronglyMeasurable), hm.map_eq]
    have hi : ∀ n, Integrable (fun x => g (f^[n] x)) μ := fun n =>
      (hmp.iterate n).integrable_comp_of_integrable hgi
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
    rw [integral_const_mul, integral_finsetSum _ fun n _ => hi n]
    simp only [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have hcg : c = ∫ x, g x ∂μ := by
    have : |∫ x, g x ∂μ - c| ≤ 0 := by
      refine ge_of_tendsto h1 (eventually_ne_atTop 0 |>.mono fun N hN => ?_)
      rw [← hint N hN]
      have e : ∫ x, birkhoffAverage ℝ f g N x ∂μ - c =
          ∫ x, (birkhoffAverage ℝ f g N x - c) ∂μ := by
        rw [integral_sub (hAi N) (integrable_const c)]; simp
      rw [e]; exact abs_integral_le_integral_abs
    have := abs_nonpos_iff.mp this
    linarith
  rw [← hcg]; exact h1

end Ergodic
