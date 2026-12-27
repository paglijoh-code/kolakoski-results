/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Limits of empirical measures of orbit segments

Mathlib's Krylov–Bogolyubov theorem takes weak limits of the empirical measures along one orbit.
Here the orbit segments may start at varying points.

* `MeasureTheory.exists_weakLimit`: a sequence of probability measures on a compact metrizable
  space converges weakly along an ultrafilter.
* `MeasureTheory.exists_invariant_limit`: for a continuous self-map `F` of a compact metrizable
  space, points `x k` and lengths `n k → ∞`, there are an invariant probability measure `μ` and an
  ultrafilter along which the Birkhoff averages of every continuous `g` over the segments
  `x k, …, F^[n k - 1] (x k)` converge to `∫ g ∂μ`.
* `MeasureTheory.tendsto_birkhoffAverage_indicator`: the same for the indicator of a clopen set.
-/

public section

open Filter Topology Set
open scoped BoundedContinuousFunction

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- A sequence of probability measures on a compact metrizable space converges weakly along an
ultrafilter finer than `atTop`. -/
theorem exists_weakLimit (ν : ℕ → ProbabilityMeasure X) :
    ∃ (μ : ProbabilityMeasure X) (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ atTop ∧
      ∀ g : X → ℝ, Continuous g →
        Tendsto (fun k => ∫ x, g x ∂(ν k : Measure X)) U (𝓝 (∫ x, g x ∂(μ : Measure X))) := by
  obtain ⟨μ, hμ⟩ := exists_clusterPt_of_compactSpace (Filter.map ν atTop)
  obtain ⟨U, hU, hUμ⟩ := mapClusterPt_iff_ultrafilter.mp (show MapClusterPt μ atTop ν from hμ)
  exact ⟨μ, U, hU, fun g hg => ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hUμ
    (BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩)⟩

/-- **Krylov–Bogolyubov with moving base points.** -/
theorem exists_invariant_limit {F : X → X} (hF : Continuous F) (x : ℕ → X) {n : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) :
    ∃ (μ : ProbabilityMeasure X) (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ atTop ∧
      MeasurePreserving F (μ : Measure X) μ ∧ ∀ g : X → ℝ, Continuous g →
        Tendsto (fun k => birkhoffAverage ℝ F g (n k) (x k)) U (𝓝 (∫ x, g x ∂(μ : Measure X))) := by
  obtain ⟨μ, U, hU, h⟩ := exists_weakLimit
    fun k => ⟨empiricalMeasure F (x k) (n k - 1), inferInstance⟩
  have h' : ∀ g : X → ℝ, Continuous g →
      Tendsto (fun k => birkhoffAverage ℝ F g (n k) (x k)) U (𝓝 (∫ x, g x ∂(μ : Measure X))) := by
    intro g hg
    refine (h g hg).congr' ?_
    filter_upwards [hU (hn.eventually_ge_atTop 1)] with k hk
    rw [ProbabilityMeasure.coe_mk, integral_empiricalMeasure_eq_birkhoffaverage,
      Nat.sub_add_cancel hk, birkhoffAverage_apply_congr_ring (R := NNReal) (S := ℝ)]
  refine ⟨μ, U, hU, ⟨hF.measurable, ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_⟩, h'⟩
  rw [integral_map hF.aemeasurable g.continuous.aestronglyMeasurable]
  have h1 := h' (g ∘ F) (g.continuous.comp hF)
  have h2 : Tendsto (fun k => birkhoffAverage ℝ F (g ∘ F) (n k) (x k) -
      birkhoffAverage ℝ F g (n k) (x k)) U (𝓝 0) := by
    have h3 : Tendsto (fun k => (2 * ‖g‖) / (n k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
    refine squeeze_zero_norm (fun k => ?_) (h3.mono_left hU)
    have e : birkhoffAverage ℝ F (g ∘ F) (n k) (x k) - birkhoffAverage ℝ F g (n k) (x k) =
        (n k : ℝ)⁻¹ * (g (F^[n k] (x k)) - g (x k)) := by
      have e1 : birkhoffSum F (g ∘ F) (n k) (x k) = birkhoffSum F g (n k) (F (x k)) := by
        simp [birkhoffSum, ← Function.iterate_succ_apply, Function.iterate_succ_apply']
      rw [birkhoffAverage, birkhoffAverage, ← smul_sub, e1, birkhoffSum_apply_sub_birkhoffSum,
        smul_eq_mul]
    rw [e, norm_mul, norm_inv, Real.norm_natCast, inv_mul_eq_div]
    gcongr
    calc _ ≤ ‖g (F^[n k] (x k))‖ + ‖g (x k)‖ := norm_sub_le _ _
      _ ≤ 2 * ‖g‖ := by linarith [g.norm_coe_le_norm (F^[n k] (x k)), g.norm_coe_le_norm (x k)]
  have := h1.sub (h' g g.continuous)
  have := tendsto_nhds_unique this h2
  simpa [sub_eq_zero] using this

omit [CompactSpace X] [TopologicalSpace.MetrizableSpace X] in
/-- Frequencies of a clopen set along the segments converge to its measure. -/
theorem tendsto_birkhoffAverage_indicator {F : X → X} {x : ℕ → X} {n : ℕ → ℕ}
    {μ : ProbabilityMeasure X} {U : Ultrafilter ℕ}
    (h : ∀ g : X → ℝ, Continuous g →
      Tendsto (fun k => birkhoffAverage ℝ F g (n k) (x k)) U (𝓝 (∫ x, g x ∂(μ : Measure X))))
    {A : Set X} (hA : IsClopen A) :
    Tendsto (fun k => birkhoffAverage ℝ F (A.indicator 1) (n k) (x k)) U
      (𝓝 ((μ : Measure X).real A)) := by
  have := h (A.indicator 1) (hA.continuous_indicator continuous_one)
  rwa [integral_indicator_one hA.isOpen.measurableSet] at this

end MeasureTheory
