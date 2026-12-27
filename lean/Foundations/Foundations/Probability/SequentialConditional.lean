/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic

/-!
# Sequential conditional laws of a finite law on strings

Let `R` be a probability law on strings `Fin n → β` over a finite alphabet, given by its mass
function. The *prefix mass* `prefixMass R k y` is the total mass of the strings that agree with `y`
in the first `k` letters, and the *sequential conditional law* of letter `j` is
`seqCond R j y = prefixMass R (j + 1) y / prefixMass R j y`.

## Main results

* `SequentialConditional.prod_seqCond`: the chain rule. The product of the sequential conditional
  laws along a string is its mass, `∏ j < n, seqCond R j y = R y`, for every `y` (strings of mass
  zero included, with Lean's convention `x / 0 = 0`).
* `SequentialConditional.sum_seqCond_le_one`: each sequential conditional law is a
  sub-probability law in the next letter, given the earlier ones.
* `SequentialConditional.sum_seqCond_eq_one`: it is a probability law whenever the prefix has
  positive mass.
-/

@[expose] public section

open Finset

namespace SequentialConditional

variable {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}

/-- The mass of the strings that agree with `y` in the first `k` letters. -/
def prefixMass (R : (Fin n → β) → ℝ) (k : ℕ) (y : Fin n → β) : ℝ :=
  ∑ z ∈ univ.filter (fun z : Fin n → β => ∀ i : Fin n, (i : ℕ) < k → z i = y i), R z

/-- The sequential conditional law of letter `j` given the letters before it. -/
noncomputable def seqCond (R : (Fin n → β) → ℝ) (j : ℕ) (y : Fin n → β) : ℝ :=
  prefixMass R (j + 1) y / prefixMass R j y

lemma prefixMass_zero (R : (Fin n → β) → ℝ) (y : Fin n → β) :
    prefixMass R 0 y = ∑ z, R z := by
  simp [prefixMass]

lemma prefixMass_self (R : (Fin n → β) → ℝ) (y : Fin n → β) : prefixMass R n y = R y := by
  have : univ.filter (fun z : Fin n → β => ∀ i : Fin n, (i : ℕ) < n → z i = y i) = {y} := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.is_lt, forall_const]
    exact ⟨funext, fun h i => h ▸ rfl⟩
  rw [prefixMass, this, sum_singleton]

lemma prefixMass_nonneg {R : (Fin n → β) → ℝ} (hR : ∀ z, 0 ≤ R z) (k : ℕ) (y : Fin n → β) :
    0 ≤ prefixMass R k y :=
  sum_nonneg fun z _ => hR z

lemma prefixMass_succ_le {R : (Fin n → β) → ℝ} (hR : ∀ z, 0 ≤ R z) (k : ℕ) (y : Fin n → β) :
    prefixMass R (k + 1) y ≤ prefixMass R k y := by
  refine sum_le_sum_of_subset_of_nonneg (fun z => ?_) fun z _ _ => hR z
  simp only [mem_filter, mem_univ, true_and]
  exact fun h i hi => h i (Nat.lt_succ_of_lt hi)

/-- The chain rule up to letter `k`: the product of the first `k` sequential conditional laws is
the prefix mass. -/
lemma prod_range_seqCond {R : (Fin n → β) → ℝ} (hR : ∀ z, 0 ≤ R z) (h1 : ∑ z, R z = 1)
    (y : Fin n → β) (k : ℕ) :
    ∏ j ∈ range k, seqCond R j y = prefixMass R k y := by
  induction k with
  | zero => rw [prod_range_zero, prefixMass_zero, h1]
  | succ k ih =>
    rw [prod_range_succ, ih, seqCond]
    rcases (prefixMass_nonneg hR k y).eq_or_lt with h | h
    · have h' : prefixMass R (k + 1) y = 0 :=
        le_antisymm (h ▸ prefixMass_succ_le hR k y) (prefixMass_nonneg hR _ y)
      rw [← h, h', zero_mul]
    · exact mul_div_cancel₀ _ h.ne'

/-- **The chain rule.** The product of the sequential conditional laws along a string is its
mass. -/
theorem prod_seqCond {R : (Fin n → β) → ℝ} (hR : ∀ z, 0 ≤ R z) (h1 : ∑ z, R z = 1)
    (y : Fin n → β) :
    ∏ j ∈ range n, seqCond R j y = R y := by
  rw [prod_range_seqCond hR h1, prefixMass_self]

lemma seqCond_nonneg {R : (Fin n → β) → ℝ} (hR : ∀ z, 0 ≤ R z) (j : ℕ) (y : Fin n → β) :
    0 ≤ seqCond R j y :=
  div_nonneg (prefixMass_nonneg hR _ y) (prefixMass_nonneg hR _ y)

/-- Changing letter `j` does not change the mass of the first `j` letters. -/
lemma prefixMass_update (R : (Fin n → β) → ℝ) (y : Fin n → β) {j : ℕ} (hj : j < n) (b : β) :
    prefixMass R j (Function.update y ⟨j, hj⟩ b) = prefixMass R j y := by
  refine sum_congr ?_ fun _ _ => rfl
  ext z
  simp only [mem_filter, mem_univ, true_and]
  refine forall_congr' fun i => imp_congr_right fun hi => ?_
  rw [Function.update_of_ne (fun h => hi.ne (congrArg Fin.val h))]

/-- Splitting the strings with a given prefix of length `j` by their letter `j`. -/
lemma sum_prefixMass_succ (R : (Fin n → β) → ℝ) (y : Fin n → β) {j : ℕ} (hj : j < n) :
    ∑ b, prefixMass R (j + 1) (Function.update y ⟨j, hj⟩ b) = prefixMass R j y := by
  rw [prefixMass, ← sum_fiberwise _ (fun z : Fin n → β => z ⟨j, hj⟩)]
  refine sum_congr rfl fun b _ => sum_congr ?_ fun _ _ => rfl
  ext z
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [h i (Nat.lt_succ_of_lt hi),
        Function.update_of_ne (fun e => hi.ne (congrArg Fin.val e))]
    · rw [h ⟨j, hj⟩ (Nat.lt_succ_self j), Function.update_self]
  · rintro ⟨h, rfl⟩ i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
    · rw [Function.update_of_ne (fun e => hi.ne (congrArg Fin.val e)), h i hi]
    · obtain rfl : i = ⟨j, hj⟩ := Fin.ext hi
      rw [Function.update_self]

/-- Given the letters before `j`, the sequential conditional law of letter `j` has total mass at
most one. -/
theorem sum_seqCond_le_one (R : (Fin n → β) → ℝ) (y : Fin n → β) {j : ℕ}
    (hj : j < n) :
    ∑ b, seqCond R j (Function.update y ⟨j, hj⟩ b) ≤ 1 := by
  simp only [seqCond, prefixMass_update R y hj, ← sum_div, sum_prefixMass_succ R y hj]
  exact div_self_le_one _

/-- Given the letters before `j`, if that prefix has positive mass, the sequential conditional law
of letter `j` is a probability law. -/
theorem sum_seqCond_eq_one (R : (Fin n → β) → ℝ) (y : Fin n → β) {j : ℕ} (hj : j < n)
    (hpos : prefixMass R j y ≠ 0) :
    ∑ b, seqCond R j (Function.update y ⟨j, hj⟩ b) = 1 := by
  simp only [seqCond, prefixMass_update R y hj, ← sum_div, sum_prefixMass_succ R y hj]
  exact div_self hpos

end SequentialConditional
