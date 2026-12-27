/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Young's inequality for a one-sided summable kernel on `ℕ`

For a nonnegative kernel `w` and any real sequence `a`,

  `∑_{k<K} (∑_{l<L} w_l a_{k+l})² ≤ (∑_{l<L} w_l)² ∑_{m<K+L} a_m²`.

This is the `ℓ¹ * ℓ² → ℓ²` case of Young's convolution inequality, in finite form, so it applies to
every truncation of an infinite sum of nonnegative terms.

## Main results

* `DiscreteYoung.sum_sq_conv_le`: the inequality above.
* `DiscreteYoung.sum_sq_conv_geom_le`: the case `w_l = r^l` with `0 ≤ r < 1`, with constant
  `(1 − r)^{−2}`.
-/

@[expose] public section

open Finset

namespace DiscreteYoung

/-- Weighted Cauchy–Schwarz: `(∑ w a)² ≤ (∑ w)(∑ w a²)` for `w ≥ 0`. -/
lemma sq_sum_mul_le {ι : Type*} (s : Finset ι) (w a : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * a i) ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * a i ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun i => √(w i)) (fun i => √(w i) * a i)
  have e1 : ∀ i ∈ s, √(w i) * (√(w i) * a i) = w i * a i := fun i hi => by
    rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)]
  have e2 : ∀ i ∈ s, √(w i) ^ 2 = w i := fun i hi => Real.sq_sqrt (hw i hi)
  have e3 : ∀ i ∈ s, (√(w i) * a i) ^ 2 = w i * a i ^ 2 := fun i hi => by
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rwa [sum_congr rfl e1, sum_congr rfl e2, sum_congr rfl e3] at h

/-- **Young's inequality, finite form.** For `w ≥ 0`:
`∑_{k<K} (∑_{l<L} w_l a_{k+l})² ≤ (∑_{l<L} w_l)² ∑_{m<K+L} a_m²`. -/
theorem sum_sq_conv_le (w a : ℕ → ℝ) (hw : ∀ l, 0 ≤ w l) (K L : ℕ) :
    ∑ k ∈ range K, (∑ l ∈ range L, w l * a (k + l)) ^ 2 ≤
      (∑ l ∈ range L, w l) ^ 2 * ∑ m ∈ range (K + L), a m ^ 2 := by
  have hW : 0 ≤ ∑ l ∈ range L, w l := sum_nonneg fun l _ => hw l
  have hA : 0 ≤ ∑ m ∈ range (K + L), a m ^ 2 := sum_nonneg fun m _ => sq_nonneg _
  calc ∑ k ∈ range K, (∑ l ∈ range L, w l * a (k + l)) ^ 2
      ≤ ∑ k ∈ range K, (∑ l ∈ range L, w l) * ∑ l ∈ range L, w l * a (k + l) ^ 2 :=
        sum_le_sum fun k _ => sq_sum_mul_le _ _ _ fun l _ => hw l
    _ = (∑ l ∈ range L, w l) * ∑ l ∈ range L, w l * ∑ k ∈ range K, a (k + l) ^ 2 := by
        rw [← mul_sum, sum_comm]
        simp only [mul_sum]
    _ ≤ (∑ l ∈ range L, w l) * ∑ l ∈ range L, w l * ∑ m ∈ range (K + L), a m ^ 2 := by
        gcongr with l hl
        · exact hw l
        rw [← sum_image (g := fun k => k + l) (f := fun m => a m ^ 2)
          (fun x _ y _ h => Nat.add_right_cancel h)]
        refine sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun m _ _ => sq_nonneg _
        obtain ⟨k, hk, rfl⟩ := mem_image.1 hm
        exact mem_range.2 (by have := mem_range.1 hl; have := mem_range.1 hk; omega)
    _ = (∑ l ∈ range L, w l) ^ 2 * ∑ m ∈ range (K + L), a m ^ 2 := by
        rw [← sum_mul, sq, mul_assoc]

/-- **Young's inequality for a geometric kernel.** For `0 ≤ r < 1`:
`∑_{k<K} (∑_{l<L} r^l a_{k+l})² ≤ (1 − r)^{−2} ∑_{m<K+L} a_m²`. -/
theorem sum_sq_conv_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (a : ℕ → ℝ) (K L : ℕ) :
    ∑ k ∈ range K, (∑ l ∈ range L, r ^ l * a (k + l)) ^ 2 ≤
      ((1 - r)⁻¹) ^ 2 * ∑ m ∈ range (K + L), a m ^ 2 := by
  refine (sum_sq_conv_le (fun l => r ^ l) a (fun l => pow_nonneg hr0 l) K L).trans ?_
  have hA : 0 ≤ ∑ m ∈ range (K + L), a m ^ 2 := sum_nonneg fun m _ => sq_nonneg _
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg fun l _ => pow_nonneg hr0 l)
    ?_ 2) hA
  have := geom_sum_Ico_le_of_lt_one (m := 0) (n := L) hr0 hr1
  rwa [← range_eq_Ico, pow_zero, one_div] at this

