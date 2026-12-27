/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators

/-!
# Type classes of strings (the method of types)

For a string `y : Fin n → A` over a finite alphabet, `count y a` is the number of positions carrying
`a`, `empirical y` is its empirical law (the histogram divided by `n`) and `empEntropy y` is the
Shannon entropy of that law in bits.

## Main results

* `TypeClass.prod_empirical`: `∏ᵢ p(yᵢ) = 2^{−n·H(p)}` for the empirical law `p` of `y`.
* `TypeClass.card_typeClass_le`: a type class (the strings with the same histogram as `y`) has at
  most `2^{n·H}` elements.
* `TypeClass.card_histograms_le`: there are at most `(n + 1)^{|A|}` histograms.
* `TypeClass.card_lowEntropy_le`: at most `(n + 1)^{|A|} · 2^{u n}` strings have empirical entropy
  at most `u`.
-/

@[expose] public section

open Finset Real

namespace TypeClass

variable {A : Type*} [Fintype A] [DecidableEq A] {n : ℕ}

/-- The number of positions of `y` carrying the letter `a`. -/
def count (y : Fin n → A) (a : A) : ℕ := #(univ.filter fun i => y i = a)

/-- The empirical law (normalised histogram) of `y`. -/
noncomputable def empirical (y : Fin n → A) (a : A) : ℝ := count y a / n

/-- The Shannon entropy, in bits, of the empirical law of `y`. -/
noncomputable def empEntropy (y : Fin n → A) : ℝ :=
  -∑ a, empirical y a * logb 2 (empirical y a)

lemma sum_count (y : Fin n → A) : ∑ a, count y a = n := by
  simp only [count]
  rw [← card_eq_sum_card_fiberwise (fun i _ => mem_univ (y i)), card_univ, Fintype.card_fin]

omit [Fintype A] in
lemma empirical_nonneg (y : Fin n → A) (a : A) : 0 ≤ empirical y a := by
  unfold empirical; positivity

lemma sum_empirical (hn : 0 < n) (y : Fin n → A) : ∑ a, empirical y a = 1 := by
  simp only [empirical, ← sum_div]
  rw [← Nat.cast_sum, sum_count, div_self (by exact_mod_cast hn.ne')]

lemma prod_comp_eq_prod_pow_count (f : A → ℝ) (y : Fin n → A) :
    ∏ i, f (y i) = ∏ a, f a ^ count y a := by
  rw [← prod_fiberwise univ y (fun i => f (y i))]
  refine prod_congr rfl fun a _ => ?_
  rw [prod_congr rfl fun i hi => by rw [(mem_filter.1 hi).2], prod_const, count]

/-- `∏ᵢ p(yᵢ) = 2^{−n·H(p)}` for the empirical law `p` of `y`. -/
theorem prod_empirical (hn : 0 < n) (y : Fin n → A) :
    ∏ i, empirical y (y i) = (2 : ℝ) ^ (-(n * empEntropy y)) := by
  rw [prod_comp_eq_prod_pow_count, empEntropy, mul_neg, neg_neg, mul_sum,
    rpow_sum_of_pos two_pos]
  refine prod_congr rfl fun a _ => ?_
  have hc : (n : ℝ) * empirical y a = count y a := by
    rw [empirical, mul_div_cancel₀ _ (by exact_mod_cast hn.ne')]
  rw [← mul_assoc, hc]
  rcases (empirical_nonneg y a).eq_or_lt with h | h
  · have h0 : count y a = 0 := by
      have := hc; rw [← h, mul_zero] at this; exact_mod_cast this.symm
    simp [h0]
  · rw [mul_comm, rpow_mul two_pos.le, rpow_logb two_pos (by norm_num) h, rpow_natCast]

/-- The strings with the same histogram as `y`. -/
def typeClass (y : Fin n → A) : Finset (Fin n → A) := univ.filter fun z => count z = count y

lemma empirical_eq_of_mem {y z : Fin n → A} (hz : z ∈ typeClass y) :
    empirical z = empirical y := by
  rw [typeClass, mem_filter] at hz
  funext a; rw [empirical, empirical, hz.2]

/-- **The type-class bound.** A type class has at most `2^{n·H}` elements, `H` the entropy of its
empirical law. -/
theorem card_typeClass_le (y : Fin n → A) :
    (#(typeClass y) : ℝ) ≤ (2 : ℝ) ^ (n * empEntropy y) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : #(typeClass y) ≤ 1 := card_le_one.2 fun a _ b _ => funext fun i => i.elim0
    simp only [Nat.cast_zero, zero_mul, rpow_zero]
    exact_mod_cast this
  have key : (#(typeClass y) : ℝ) * (2 : ℝ) ^ (-(n * empEntropy y)) ≤ 1 := by
    calc (#(typeClass y) : ℝ) * (2 : ℝ) ^ (-(n * empEntropy y))
        = ∑ z ∈ typeClass y, ∏ i, empirical y (z i) := by
          have e : ∀ z ∈ typeClass y,
              ∏ i, empirical y (z i) = (2 : ℝ) ^ (-(n * empEntropy y)) := fun z hz => by
            have h1 := prod_empirical hn z
            have h2 : empEntropy z = empEntropy y := by
              rw [empEntropy, empEntropy, empirical_eq_of_mem hz]
            rw [empirical_eq_of_mem hz] at h1
            rw [h1, h2]
          rw [sum_congr rfl e, sum_const, nsmul_eq_mul]
      _ ≤ ∑ z : Fin n → A, ∏ i, empirical y (z i) := by
          refine sum_le_sum_of_subset_of_nonneg (subset_univ (typeClass y)) ?_
          intro z _ _
          exact prod_nonneg fun i _ => empirical_nonneg y (z i)
      _ = ∏ _i : Fin n, ∑ a, empirical y a := by
          rw [← sum_prod_piFinset univ (fun _ a => empirical y a), Fintype.piFinset_univ]
      _ = 1 := by rw [sum_empirical hn, prod_const_one]
  have hp : 0 < (2 : ℝ) ^ (n * empEntropy y) := rpow_pos_of_pos two_pos _
  rw [rpow_neg two_pos.le, ← div_eq_mul_inv, div_le_one hp] at key
  exact key

/-- **The number of histograms.** The histograms of strings of length `n` take at most
`(n + 1)^{|A|}` values. -/
theorem card_histograms_le (s : Finset (Fin n → A)) :
    #(s.image count) ≤ (n + 1) ^ Fintype.card A := by
  calc #(s.image count) ≤ #(Fintype.piFinset fun _ : A => range (n + 1)) := by
        refine card_le_card fun c hc => ?_
        obtain ⟨y, -, rfl⟩ := mem_image.1 hc
        refine Fintype.mem_piFinset.2 fun a => mem_range.2 (Nat.lt_succ_of_le ?_)
        exact (single_le_sum (fun b _ => Nat.zero_le (count y b)) (mem_univ a)).trans
          (sum_count y).le
    _ = (n + 1) ^ Fintype.card A := by simp [Fintype.card_piFinset]

/-- **Strings of low empirical entropy are few.** At most `(n + 1)^{|A|} · 2^{u n}` strings of
length `n` have empirical entropy at most `u`. -/
theorem card_lowEntropy_le (u : ℝ) :
    (#(univ.filter fun z : Fin n → A => empEntropy z ≤ u) : ℝ) ≤
      ((n : ℝ) + 1) ^ Fintype.card A * (2 : ℝ) ^ (u * n) := by
  set F := univ.filter fun z : Fin n → A => empEntropy z ≤ u
  rw [card_eq_sum_card_image count F]
  push_cast
  calc ∑ c ∈ F.image count, (#(F.filter fun z => count z = c) : ℝ)
      ≤ ∑ _c ∈ F.image count, (2 : ℝ) ^ (u * n) := by
        refine sum_le_sum fun c hc => ?_
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hc
        have hsub : F.filter (fun z => count z = count y) ⊆ typeClass y :=
          fun z hz => mem_filter.2 ⟨mem_univ z, (mem_filter.1 hz).2⟩
        refine (Nat.cast_le.2 (card_le_card hsub)).trans ((card_typeClass_le y).trans ?_)
        refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (mem_filter.1 hy).2 (Nat.cast_nonneg n)
    _ = #(F.image count) * (2 : ℝ) ^ (u * n) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((n : ℝ) + 1) ^ Fintype.card A * (2 : ℝ) ^ (u * n) := by
        gcongr
        exact_mod_cast card_histograms_le F

end TypeClass
