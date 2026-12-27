/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Limits of Birkhoff averages through empirical measures

If every weak limit point of the empirical measures along an orbit gives a bounded continuous
observable the same integral `c`, the Birkhoff averages of that observable along the orbit
converge to `c`. Combined with invariance of the limit points
(`MeasureTheory.measurePreserving_of_mapClusterPt_empiricalMeasure`), this is the usual way to
turn a statement about all invariant measures into a statement about one orbit.

## Main results

* `MeasureTheory.tendsto_integral_empiricalMeasure_of_forall_mapClusterPt`
* `MeasureTheory.tendsto_birkhoffAverage_of_forall_mapClusterPt`
-/

@[expose] public section

open Filter Topology
open scoped BoundedContinuousFunction

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [T2Space X] [BorelSpace X]
  [CompactSpace X]

/-- If every weak limit point of the empirical measures along the orbit of `x` gives `g` the
integral `c`, then the integrals of `g` against the empirical measures tend to `c`. -/
theorem tendsto_integral_empiricalMeasure_of_forall_mapClusterPt (f : X → X) (x : X)
    (g : X →ᵇ ℝ) (c : ℝ)
    (h : ∀ μ : ProbabilityMeasure X,
      MapClusterPt μ atTop (fun n => (empiricalMeasure f x n).toProbabilityMeasure) →
        ∫ y, g y ∂(μ : Measure X) = c) :
    Tendsto (fun n => ∫ y, g y ∂(empiricalMeasure f x n)) atTop (𝓝 c) := by
  set u : ℕ → ProbabilityMeasure X := fun n => (empiricalMeasure f x n).toProbabilityMeasure
  have hu : ∀ n, ∫ y, g y ∂(empiricalMeasure f x n) = ∫ y, g y ∂(u n : Measure X) := by
    intro n; simp [u]
  simp_rw [hu]
  refine (ProperSpace.isCompact_closedBall (0 : ℝ) ‖g‖).tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun n => ?_) fun y _ hy => ?_
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact BoundedContinuousFunction.norm_integral_le_norm (u n : Measure X) g
  · obtain ⟨U, hU, hUy⟩ := mapClusterPt_iff_ultrafilter.mp hy
    obtain ⟨μ, -, hμ⟩ := isCompact_univ.ultrafilter_le_nhds (U.map u) (by simp)
    have hμU : Tendsto u U (𝓝 μ) := hμ
    have hcl : MapClusterPt μ atTop u := mapClusterPt_iff_ultrafilter.mpr ⟨U, hU, hμU⟩
    have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμU g
    rw [← h μ hcl]
    exact tendsto_nhds_unique hUy h1

/-- If every weak limit point of the empirical measures along the orbit of `x` gives `g` the
integral `c`, then the Birkhoff averages of `g` along the orbit of `x` tend to `c`. -/
theorem tendsto_birkhoffAverage_of_forall_mapClusterPt [MeasurableSingletonClass X] (f : X → X)
    (x : X) (g : X →ᵇ ℝ) (c : ℝ)
    (h : ∀ μ : ProbabilityMeasure X,
      MapClusterPt μ atTop (fun n => (empiricalMeasure f x n).toProbabilityMeasure) →
        ∫ y, g y ∂(μ : Measure X) = c) :
    Tendsto (fun n => birkhoffAverage ℝ f g n x) atTop (𝓝 c) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have := tendsto_integral_empiricalMeasure_of_forall_mapClusterPt f x g c h
  simp_rw [integral_empiricalMeasure_eq_birkhoffaverage,
    birkhoffAverage_apply_congr_ring (R := NNReal) (S := ℝ)] at this
  exact this

end MeasureTheory
