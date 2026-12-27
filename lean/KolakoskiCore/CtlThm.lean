/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.CtlExist
import KolakoskiCore.CtlComp
import KolakoskiCore.CtlPow
import KolakoskiCore.CtlCplx
import Foundations.Dynamics.Ergodic.Decomposition

/-!
# A literal self-reader over `{5, 10, 15}` with a measurable, nowhere continuous parity lock

Theorem D of the note *self-reader-control*, for the word `Kol.CT.X`.
-/

namespace Kol
namespace CT
open MeasureTheory Filter Topology

lemma log_complexity : ∃ A : ℝ, 0 ≤ A ∧ ∀ l : ℕ,
    Real.log (SR.Fac X l).ncard ≤ A + 3 * Real.log (l + 1) := by
  obtain ⟨A, hA, h⟩ := complexity
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  refine ⟨Real.log A, Real.log_nonneg hA', fun l => ?_⟩
  have hl : (0 : ℝ) < l + 1 := by positivity
  rcases Nat.eq_zero_or_pos (SR.Fac X l).ncard with e | e
  · rw [e, Nat.cast_zero, Real.log_zero]
    have := Real.log_nonneg hA'; have := Real.log_nonneg (show (1 : ℝ) ≤ l + 1 by simp); linarith
  · have h1 : ((SR.Fac X l).ncard : ℝ) ≤ A * (l + 1 : ℝ) ^ 3 := by exact_mod_cast h l
    refine (Real.log_le_log (by exact_mod_cast e) h1).trans (le_of_eq ?_)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num

/-- `log p(l) = O(log² (l + 1))`. -/
theorem log_sq : ∃ C : ℝ, ∀ l : ℕ,
    Real.log (SR.Fac X l).ncard ≤ C * Real.log (l + 1) ^ 2 := by
  obtain ⟨A, hA, h⟩ := log_complexity
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨A / Real.log 2 ^ 2 + 3 / Real.log 2, fun l => ?_⟩
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have : (SR.Fac X 0).ncard ≤ 1 := Set.ncard_le_one_of_subsingleton _
    have : ((SR.Fac X 0).ncard : ℝ) ≤ 1 := by exact_mod_cast this
    simpa using Real.log_nonpos (Nat.cast_nonneg _) this
  · have h3 : Real.log 2 ≤ Real.log (l + 1) := Real.log_le_log (by norm_num) (by
      have : (1 : ℝ) ≤ l := by exact_mod_cast hl
      linarith)
    set L := Real.log (l + 1) with hL
    have e1 : A ≤ A / Real.log 2 ^ 2 * L ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h2.le h3 2) hA
    have e2 : 3 * L ≤ 3 / Real.log 2 * L ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h2]; nlinarith
    have := h l
    rw [add_mul]; linarith

/-- Zero topological entropy. -/
theorem zero_entropy :
    Tendsto (fun l : ℕ => Real.log (SR.Fac X l).ncard / l) atTop (𝓝 0) := by
  obtain ⟨A, hA, h⟩ := log_complexity
  have h1 : Tendsto (fun l : ℕ => (A + 3 * Real.log 2) / (l : ℝ) + 3 * (Real.log l / l)) atTop
      (𝓝 (0 + 3 * 0)) := by
    refine (tendsto_natCast_atTop_atTop.const_div_atTop _).add (Tendsto.const_mul _ ?_)
    exact (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  rw [mul_zero, add_zero] at h1
  refine squeeze_zero' (.of_forall fun l => div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)) ?_ h1
  filter_upwards [eventually_ge_atTop 1] with l hl
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have h2 : Real.log (l + 1) ≤ Real.log 2 + Real.log l := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) (by linarith)
  rw [mul_div_assoc', ← add_div]
  gcongr
  linarith [h l]

/-- **Theorem D.** A word `X` over `{5, 10, 15}`, all three letters occurring, that is

1. computable;
2. a literal self-reader: with `P 0 = 0`, `P (i+1) = P i + X i`, the word is constant on each
   `[P i, P (i+1))` and changes at every `P (i+1)`, so its `i`-th maximal run has length `X i`;
3. free of twentieth powers (no period `p ≥ 1` on a window of length `20 p`);
4. of polynomial factor complexity, hence `log p(l) = O(log² (l+1))` and zero entropy;
5. such that prefix limits and row limits exist, and every one of them is shift-invariant and has a
   measurable parity lock, but no lock continuous on its support; in every
   decomposition into ergodic laws almost every component has no lock continuous on its support, and
   every word of positive probability stands at an even and at an odd place of almost every point. -/
theorem thmD :
    -- 1, 2
    Computable X ∧ (∀ i, X i = 5 ∨ X i = 10 ∨ X i = 15) ∧
    (∀ c, c = 5 ∨ c = 10 ∨ c = 15 → ∃ i, X i = c) ∧
    ((∀ i d, d < X i → X (SR.P X i + d) = X (SR.P X i)) ∧
      (∀ i, X (SR.P X (i + 1)) ≠ X (SR.P X i)) ∧
      (∀ i, SR.P X (i + 1) = SR.P X i + X i) ∧ SR.P X 0 = 0) ∧
    -- 3
    (∀ p s, 0 < p → ¬ ∀ u < 19 * p, X (s + u) = X (s + u + p)) ∧
    -- 4
    (∃ A : ℕ, ∀ l, (SR.Fac X l).ncard ≤ A * (l + 1) ^ 3) ∧
    (∃ C : ℝ, ∀ l : ℕ, Real.log (SR.Fac X l).ncard ≤ C * Real.log (l + 1) ^ 2) ∧
    Tendsto (fun l : ℕ => Real.log (SR.Fac X l).ncard / l) atTop (𝓝 0) ∧
    -- 5
    (∃ μ : Measure (ℤ → ℕ), IsProbabilityMeasure μ ∧ PrefixLimit μ) ∧
    (∃ μ : Measure (ℤ → ℕ), IsProbabilityMeasure μ ∧ RowLimit μ) ∧
    ∀ (μ : Measure (ℤ → ℕ)) [IsProbabilityMeasure μ], PrefixLimit μ ∨ RowLimit μ →
      MeasurePreserving sh μ μ ∧
      (∃ f : (ℤ → ℕ) → ℝ, Measurable f ∧ (∀ x, f x = 1 ∨ f x = -1) ∧
        ∀ᵐ x ∂μ, f (sh x) = - f x) ∧
      ¬ ContLock μ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (π : Measure Ω) [IsProbabilityMeasure π]
        (κ : ProbabilityTheory.Kernel Ω (ℤ → ℕ)) [ProbabilityTheory.IsMarkovKernel κ],
        μ = π.bind κ → (∀ᵐ ω ∂π, Ergodic sh (κ ω)) →
        ∀ᵐ ω ∂π, (∀ w, 0 < κ ω {x | Occ w x 0} → ∀ᵐ x ∂κ ω,
          (∃ z : ℤ, z % 2 = 0 ∧ Occ w x z) ∧ ∃ z : ℤ, z % 2 = 1 ∧ Occ w x z) ∧
          ¬ ContLock (κ ω) := by
  refine ⟨X_computable, X_val, ?_, self_reading, fun p s hp => no_twentieth hp, ?_, log_sq,
    zero_entropy, exists_prefixLimit, exists_rowLimit, fun μ _ h => limits h⟩
  · rintro c (rfl | rfl | rfl)
    · exact ⟨0, X_zero⟩
    · exact ⟨5, by decide +kernel⟩
    · exact ⟨15, by decide +kernel⟩
  · obtain ⟨A, -, h⟩ := complexity; exact ⟨A, h⟩

/-- **Theorem D, components.** Every prefix or row limit has an ergodic decomposition, and almost
every component has the properties in `thmD`: a word of positive probability stands at an even and
at an odd place of almost every point, and there is no lock continuous on the support. -/
theorem thmD_components (μ : Measure (ℤ → ℕ)) [IsProbabilityMeasure μ]
    (h : PrefixLimit μ ∨ RowLimit μ) :
    ∃ κ : ProbabilityTheory.Kernel (ℤ → ℕ) (ℤ → ℕ), ProbabilityTheory.IsMarkovKernel κ ∧
      μ.bind κ = μ ∧ (∀ᵐ ω ∂μ, Ergodic sh (κ ω)) ∧
      ∀ᵐ ω ∂μ, (∀ w, 0 < κ ω {x | Occ w x 0} → ∀ᵐ x ∂κ ω,
        (∃ z : ℤ, z % 2 = 0 ∧ Occ w x z) ∧ ∃ z : ℤ, z % 2 = 1 ∧ Occ w x z) ∧
        ¬ ContLock (κ ω) := by
  obtain ⟨h1, -, -, h4⟩ := limits h
  obtain ⟨κ, hκ, e, he⟩ := h1.exists_ergodic_decomposition
  exact ⟨κ, hκ, e, he, h4 μ κ e.symm he⟩

end CT
end Kol
