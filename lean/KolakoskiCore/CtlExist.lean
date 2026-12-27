/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.CtlMeas
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# The self-reader over `{5, 10, 15}`: limit laws exist

By compactness every sequence of nonempty intervals has a subsequence with a limit law, so prefix
limits and row limits exist.
-/

namespace Kol
namespace CT
open Finset MeasureTheory Filter Topology BoundedContinuousFunction
open SR (P P_succ P_zero)

/-- `view t` over a finite alphabet. -/
def viewF (t : ℕ) : ℤ → Fin 16 := fun z => ⟨X (t + z).toNat, by have := X_le (t + z).toNat; omega⟩

/-- The uniform law of `viewF t`, `t ∈ s`. -/
noncomputable def emp (s : Finset ℕ) : Measure (ℤ → Fin 16) :=
  (s.card : ENNReal)⁻¹ • ∑ t ∈ s, Measure.dirac (viewF t)

lemma emp_prob {s : Finset ℕ} (hs : s.Nonempty) : IsProbabilityMeasure (emp s) := by
  refine ⟨?_⟩
  have : (s.card : ENNReal) ≠ 0 := by simpa using hs.ne_empty
  simp [emp, ENNReal.inv_mul_cancel this (ENNReal.natCast_ne_top _)]

lemma emp_int (s : Finset ℕ) (f : (ℤ → Fin 16) →ᵇ ℝ) :
    ∫ x, f x ∂(emp s) = (∑ t ∈ s, f (viewF t)) / s.card := by
  rw [emp, integral_smul_measure, integral_finsetSum_measure fun t _ => f.integrable _]
  simp [integral_dirac, div_eq_inv_mul]

theorem exists_lim (a b : ℕ → ℕ) (hab : ∀ k, a k < b k) :
    ∃ e : ℕ → ℕ, StrictMono e ∧ ∃ μ : Measure (ℤ → ℕ), IsProbabilityMeasure μ ∧
      IsLim (a ∘ e) (b ∘ e) μ := by
  let ν : ℕ → ProbabilityMeasure (ℤ → Fin 16) := fun k =>
    ⟨emp (Finset.Ico (a k) (b k)), emp_prob (by simpa using hab k)⟩
  obtain ⟨m, -, e, he, hm⟩ :=
    (isCompact_univ (X := ProbabilityMeasure (ℤ → Fin 16))).isSeqCompact (x := ν) (fun _ => trivial)
  let v : (ℤ → Fin 16) → (ℤ → ℕ) := fun x z => (x z : ℕ)
  have hv : Continuous v := continuous_pi fun z => continuous_of_discreteTopology.comp (continuous_apply z)
  refine ⟨e, he, (m : Measure _).map v,
    (Measure.isProbabilityMeasure_map_iff hv.measurable.aemeasurable).2 inferInstance, fun f => ?_⟩
  rw [integral_map hv.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  have := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hm) (f.compContinuous ⟨v, hv⟩)
  refine this.congr fun k => ?_
  have h2 := emp_int (Finset.Ico (a (e k)) (b (e k))) (f.compContinuous ⟨v, hv⟩)
  refine h2.trans ?_
  rw [Nat.card_Ico, Nat.cast_sub (hab _).le]
  rfl

/-- Prefix limits exist. -/
theorem exists_prefixLimit : ∃ μ : Measure (ℤ → ℕ), IsProbabilityMeasure μ ∧ PrefixLimit μ := by
  obtain ⟨e, he, μ, h1, h2⟩ := exists_lim (fun _ => 0) (fun k => k + 1) (fun k => by omega)
  exact ⟨μ, h1, _, (tendsto_add_atTop_nat 1).comp he.tendsto_atTop, h2⟩

/-- Row limits exist. -/
theorem exists_rowLimit : ∃ μ : Measure (ℤ → ℕ), IsProbabilityMeasure μ ∧ RowLimit μ := by
  obtain ⟨e, he, μ, h1, h2⟩ := exists_lim (fun j => (P X)^[j] 2) (fun j => (P X)^[j + 1] 2) (fun j => by
    rw [Function.iterate_succ_apply']
    have := five_le_P ((P X)^[j] 2)
    have : (P X)^[j] 0 < (P X)^[j] 2 := P_iter_mono j (by norm_num)
    omega)
  exact ⟨μ, h1, e, he.tendsto_atTop, h2⟩

end CT
end Kol
