/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# Sorting is `1`-Lipschitz in `ℓ¹`

For tuples `f g : Fin n → ℝ`, sorting both does not increase their `ℓ¹` distance:
`∑ i, |f (sort f i) - g (sort g i)| ≤ ∑ i, |f i - g i|`, and likewise for the decreasing sort.
This is the finite form of the `L¹` contraction of the monotone rearrangement.

## Main results

* `Tuple.sum_abs_sub_comp_perm_le`: if `a` is monotone and `c ∘ σ` is monotone for a
  permutation `σ`, then `∑ |a i - c (σ i)| ≤ ∑ |a i - c i|`.
* `Tuple.sum_abs_sub_sort_le`: `∑ i, |f (sort f i) - g (sort g i)| ≤ ∑ i, |f i - g i|`.
* `Tuple.sum_abs_sub_sortDesc_le`: the same for `sortDesc`.

## Implementation notes

The proof is the exchange argument: move the largest value of `c` to the last place (which does
not increase the cost, by the four-point inequality `abs_sub_add_abs_sub_le_of_le`), then
induct on `n`.
-/

@[expose] public section

open Finset

namespace Tuple

/-- The four-point inequality behind the exchange argument: matching in the same order is
cheaper. -/
theorem abs_sub_add_abs_sub_le_of_le {a₁ a₂ c₁ c₂ : ℝ} (ha : a₁ ≤ a₂) (hc : c₂ ≤ c₁) :
    |a₁ - c₂| + |a₂ - c₁| ≤ |a₁ - c₁| + |a₂ - c₂| := by
  rcases abs_cases (a₁ - c₂) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases abs_cases (a₂ - c₁) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
  rcases abs_cases (a₁ - c₁) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
  rcases abs_cases (a₂ - c₂) with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
  linarith

/-- Swapping an inverted pair of `c` against a monotone `a` does not increase the `ℓ¹` cost. -/
theorem sum_abs_sub_comp_swap_le {n : ℕ} {a c : Fin n → ℝ} {i j : Fin n} (hij : i ≠ j)
    (ha : a i ≤ a j) (hc : c j ≤ c i) :
    ∑ k, |a k - c (Equiv.swap i j k)| ≤ ∑ k, |a k - c k| := by
  have hji : j ∈ (univ : Finset (Fin n)).erase i := mem_erase.2 ⟨hij.symm, mem_univ _⟩
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ hji,
    ← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ hji, ← add_assoc, ← add_assoc]
  refine add_le_add ?_ (le_of_eq (sum_congr rfl fun k hk => ?_))
  · rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact abs_sub_add_abs_sub_le_of_le ha hc
  · obtain ⟨hkj, hk⟩ := mem_erase.1 hk
    rw [Equiv.swap_apply_of_ne_of_ne (mem_erase.1 hk).1 hkj]

/-- **Exchange lemma.** If `a` is monotone and `c ∘ σ` is monotone, then
`∑ |a i - c (σ i)| ≤ ∑ |a i - c i|`. -/
theorem sum_abs_sub_comp_perm_le : ∀ {n : ℕ} {a : Fin n → ℝ} (_ : Monotone a) (c : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (_ : Monotone (c ∘ σ)),
    ∑ i, |a i - c (σ i)| ≤ ∑ i, |a i - c i|
  | 0, _, _, _, _, _ => by simp
  | n + 1, a, ha, c, σ, hσ => by
    set m := σ (Fin.last n)
    set s := Equiv.swap m (Fin.last n)
    set σ' : Equiv.Perm (Fin (n + 1)) := σ.trans s
    have hσ'last : σ' (Fin.last n) = Fin.last n := by simp [σ', s, m]
    have hne : ∀ i : Fin n, σ' i.castSucc ≠ Fin.last n := fun i h =>
      Fin.castSucc_ne_last i (σ'.injective (h.trans hσ'last.symm))
    let r : Fin n → Fin n := fun i => (σ' i.castSucc).castPred (hne i)
    have hr : Function.Injective r := fun i j h => by
      have := congrArg Fin.castSucc h
      simp only [r, Fin.castSucc_castPred] at this
      exact Fin.castSucc_injective n (σ'.injective this)
    let ρ : Equiv.Perm (Fin n) := Equiv.ofBijective r (Finite.injective_iff_bijective.1 hr)
    have hρ : ∀ i, (ρ i).castSucc = σ' i.castSucc := fun i => Fin.castSucc_castPred _ (hne i)
    set c' := c ∘ s
    have hc'σ' : ∀ k, c' (σ' k) = c (σ k) := fun k => by
      change c (Equiv.swap m (Fin.last n) (Equiv.swap m (Fin.last n) (σ k))) = c (σ k)
      rw [Equiv.swap_apply_self]
    -- the cost of `c'` is at most that of `c`
    have hswap : ∑ k, |a k - c' k| ≤ ∑ k, |a k - c k| := by
      by_cases hm : m = Fin.last n
      · simp [c', s, hm]
      · have hlt : m < Fin.last n := lt_of_le_of_ne (Fin.le_last m) hm
        refine sum_abs_sub_comp_swap_le hm (ha hlt.le) ?_
        have := hσ (Fin.le_last (σ.symm (Fin.last n)))
        simpa [m] using this
    -- induction on the first `n` places
    have ih := sum_abs_sub_comp_perm_le (a := a ∘ Fin.castSucc)
      (fun i j h => ha (Fin.castSucc_le_castSucc_iff.2 h)) (c' ∘ Fin.castSucc) ρ
      (fun i j h => by
        simp only [Function.comp_apply, hρ, hc'σ']
        exact hσ (Fin.castSucc_le_castSucc_iff.2 h))
    calc ∑ i, |a i - c (σ i)|
        = ∑ i : Fin n, |a i.castSucc - c' (ρ i).castSucc| + |a (Fin.last n) - c' (Fin.last n)| := by
          rw [Fin.sum_univ_castSucc]
          congr 1
          · exact sum_congr rfl fun i _ => by rw [hρ, hc'σ']
          · rw [← hσ'last, hc'σ', hσ'last]
      _ ≤ ∑ i : Fin n, |a i.castSucc - c' i.castSucc| + |a (Fin.last n) - c' (Fin.last n)| :=
          add_le_add_left ih _
      _ = ∑ k, |a k - c' k| := (Fin.sum_univ_castSucc (fun k => |a k - c' k|)).symm
      _ ≤ ∑ k, |a k - c k| := hswap

/-- **Sorting is `1`-Lipschitz in `ℓ¹`.** -/
theorem sum_abs_sub_sort_le {n : ℕ} (f g : Fin n → ℝ) :
    ∑ i, |f (sort f i) - g (sort g i)| ≤ ∑ i, |f i - g i| := by
  set π := sort f
  have h := sum_abs_sub_comp_perm_le (a := f ∘ π) (monotone_sort f) (g ∘ π) (π⁻¹ * sort g)
    (by
      have : g ∘ π ∘ (π⁻¹ * sort g) = g ∘ sort g := by
        funext i; simp
      rw [Function.comp_assoc, this]; exact monotone_sort g)
  simp only [Function.comp_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
    Equiv.apply_symm_apply] at h
  calc ∑ i, |f (sort f i) - g (sort g i)| ≤ ∑ i, |f (π i) - g (π i)| := h
    _ = ∑ i, |f i - g i| := Equiv.sum_comp π (fun i => |f i - g i|)

/-- **Decreasing sorting is `1`-Lipschitz in `ℓ¹`.** -/
theorem sum_abs_sub_sortDesc_le {n : ℕ} (f g : Fin n → ℝ) :
    ∑ i, |f (sortDesc f i) - g (sortDesc g i)| ≤ ∑ i, |f i - g i| := by
  have hf := congrFun (comp_sort_comp_rev_eq_comp_sortDesc (f := f))
  have hg := congrFun (comp_sort_comp_rev_eq_comp_sortDesc (f := g))
  simp only [Function.comp_apply] at hf hg
  calc ∑ i, |f (sortDesc f i) - g (sortDesc g i)|
      = ∑ i, |f (sort f (Fin.rev i)) - g (sort g (Fin.rev i))| := by
        simp only [hf, hg]
    _ = ∑ i, |f (sort f i) - g (sort g i)| :=
        Equiv.sum_comp Fin.revPerm (fun i => |f (sort f i) - g (sort g i)|)
    _ ≤ ∑ i, |f i - g i| := sum_abs_sub_sort_le f g

end Tuple
