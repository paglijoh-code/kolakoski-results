/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Weak limits of Cesàro averages of a sequence of probability measures

For probability measures `ν 0, ν 1, …` on a compact metrizable space there is a probability
measure `μ` (a weak limit point of the averages `(ν 0 + ⋯ + ν N) / (N + 1)`) which inherits every
inequality `∫ f dν n ≤ ∫ g dν n` between continuous functions that holds up to a bounded error
after summing over `n ≤ N`: `exists_cesaro_limit`.

This is the Krylov–Bogolyubov argument without a fixed transformation. The bounded error absorbs
both summable errors and a shift of the index `n`, so it also gives invariance of `μ` under
operators that carry `ν (n + 1)` to `ν n` (`IsCesaroLimit.of_le_succ`, `.of_succ_le`).
-/

open MeasureTheory Filter Topology BoundedContinuousFunction
open scoped ENNReal NNReal

public section

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- `μ` inherits the inequalities that hold for the averages of `ν` up to `O(1 / N)`. -/
def IsCesaroLimit (ν : ℕ → Measure X) (μ : Measure X) : Prop :=
  ∀ (f g : X →ᵇ ℝ≥0) (C : ℝ≥0∞), C ≠ ∞ →
    (∀ N, ∑ n ∈ Finset.range (N + 1), ∫⁻ x, f x ∂ν n ≤
      ∑ n ∈ Finset.range (N + 1), ∫⁻ x, g x ∂ν n + C) →
    ∫⁻ x, f x ∂μ ≤ ∫⁻ x, g x ∂μ

/-- **Existence of Cesàro limits.** -/
theorem exists_cesaro_limit (ν : ℕ → Measure X) [∀ n, IsProbabilityMeasure (ν n)] :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ IsCesaroLimit ν μ := by
  let av : ℕ → Measure X := fun N =>
    ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ n ∈ Finset.range (N + 1), ν n
  have hN0 : ∀ N : ℕ, ((N + 1 : ℕ) : ℝ≥0∞) ≠ 0 := fun N => by simp
  have hNt : ∀ N : ℕ, ((N + 1 : ℕ) : ℝ≥0∞) ≠ ∞ := fun N => ENNReal.natCast_ne_top _
  have hp : ∀ N, IsProbabilityMeasure (av N) := fun N => ⟨by
    simp only [av, smul_apply, FunLike.coe_sum, Finset.sum_apply, measure_univ,
      Finset.sum_const, Finset.card_range, smul_eq_mul, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (hN0 N) (hNt N)⟩
  have hav : ∀ (N : ℕ) (f : X → ℝ≥0∞), ∫⁻ x, f x ∂av N =
      ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ n ∈ Finset.range (N + 1), ∫⁻ x, f x ∂ν n := fun N f => by
    simp only [av]
    rw [lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
  let P : ℕ → ProbabilityMeasure X := fun N => ⟨av N, hp N⟩
  obtain ⟨μ, hμ⟩ := exists_clusterPt_of_compactSpace (Filter.map P atTop)
  obtain ⟨U, hU, hUμ⟩ := mapClusterPt_iff_ultrafilter.mp (show MapClusterPt μ atTop P from hμ)
  refine ⟨μ, inferInstance, fun f g C hC h => ?_⟩
  have key := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hUμ
  have hC0 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ * C) (U : Filter ℕ) (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    have h2 := ENNReal.Tendsto.mul_const h1 (Or.inr hC : (0 : ℝ≥0∞) ≠ 0 ∨ C ≠ ∞)
    rw [zero_mul] at h2
    exact h2.mono_left hU
  have h3 := (key g).add hC0
  rw [add_zero] at h3
  refine le_of_tendsto_of_tendsto' (key f) h3 fun N => ?_
  change ∫⁻ x, f x ∂av N ≤ ∫⁻ x, g x ∂av N + _
  rw [hav, hav, ← mul_add]
  exact mul_le_mul_right (h N) _

namespace IsCesaroLimit

variable {ν : ℕ → Measure X} {μ : Measure X} {f g : X →ᵇ ℝ≥0} {ε : ℕ → ℝ≥0∞}

omit [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [BorelSpace X] in
/-- Inequalities up to a summable error pass to the limit. -/
theorem of_le (h : IsCesaroLimit ν μ) (hε : ∑' n, ε n ≠ ∞)
    (hfg : ∀ n, ∫⁻ x, f x ∂ν n ≤ ∫⁻ x, g x ∂ν n + ε n) :
    ∫⁻ x, f x ∂μ ≤ ∫⁻ x, g x ∂μ :=
  h f g _ hε fun N => (Finset.sum_le_sum fun n _ => hfg n).trans <| by
    rw [Finset.sum_add_distrib]; gcongr; exact _root_.sum_le_tsum _

variable [∀ n, IsProbabilityMeasure (ν n)]

omit [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [BorelSpace X] in
private lemma lintegral_ne_top (f : X →ᵇ ℝ≥0) (n : ℕ) : ∫⁻ x, f x ∂ν n ≠ ∞ := by
  refine ne_top_of_le_ne_top (b := (nndist f 0 : ℝ≥0∞)) ENNReal.coe_ne_top ?_
  calc ∫⁻ x, f x ∂ν n ≤ ∫⁻ _, (nndist f 0 : ℝ≥0∞) ∂ν n :=
        lintegral_mono fun x => ENNReal.coe_le_coe.mpr (by simpa using BoundedContinuousFunction.nndist_coe_le_nndist (f := f) (g := 0) x)
    _ = _ := by simp

omit [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [BorelSpace X] in
/-- An inequality from `ν (n + 1)` to `ν n` passes to the limit. -/
theorem of_succ_le (h : IsCesaroLimit ν μ)
    (hfg : ∀ n, ∫⁻ x, f x ∂ν (n + 1) ≤ ∫⁻ x, g x ∂ν n) :
    ∫⁻ x, f x ∂μ ≤ ∫⁻ x, g x ∂μ :=
  h f g _ (lintegral_ne_top f 0) fun N => by
    rw [Finset.sum_range_succ']
    gcongr
    exact (Finset.sum_le_sum fun n _ => hfg n).trans
      (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ N)))

omit [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [BorelSpace X] in
/-- An inequality from `ν n` to `ν (n + 1)` passes to the limit. -/
theorem of_le_succ (h : IsCesaroLimit ν μ)
    (hfg : ∀ n, ∫⁻ x, f x ∂ν n ≤ ∫⁻ x, g x ∂ν (n + 1)) :
    ∫⁻ x, f x ∂μ ≤ ∫⁻ x, g x ∂μ := by
  refine h f g (nndist g 0 : ℝ≥0∞) ENNReal.coe_ne_top fun N => ?_
  calc _ ≤ ∑ n ∈ Finset.range (N + 1), ∫⁻ x, g x ∂ν (n + 1) := Finset.sum_le_sum fun n _ => hfg n
    _ = ∑ n ∈ Finset.range N, ∫⁻ x, g x ∂ν (n + 1) + ∫⁻ x, g x ∂ν (N + 1) :=
        Finset.sum_range_succ _ _
    _ ≤ _ := by
        rw [Finset.sum_range_succ' _ N]
        gcongr
        · exact le_self_add
        · calc ∫⁻ x, g x ∂ν (N + 1) ≤ ∫⁻ _, (nndist g 0 : ℝ≥0∞) ∂ν (N + 1) := lintegral_mono fun x =>
                ENNReal.coe_le_coe.mpr (by simpa using BoundedContinuousFunction.nndist_coe_le_nndist (f := g) (g := 0) x)
            _ = _ := by simp

end IsCesaroLimit

end MeasureTheory
