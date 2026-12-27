/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import Mathlib

/-!
# Energy bound for finite Blaschke products

For `‖α‖ ≤ 1`, multiplying a power series by the Blaschke factor `(X − α)/(1 − ᾱX)` does not
increase any partial sum `∑_{n<N} |aₙ|²` of its squared coefficients. The proof is an exact
energy identity with one state variable `x` (`x₀ = 0`, `x_{n+1} = ᾱ xₙ + aₙ`):
`(1 − |α|²)|x_{n+1}|² + |cₙ|² = (1 − |α|²)|xₙ|² + |aₙ|²`.

Consequently every finite Blaschke product `∏ (X − α)/(1 − ᾱX)` with `‖α‖ ≤ 1` has
`∑_{n<N} |hₙ|² ≤ 1` for all `N` (`blaschke_energy`). This is the only analytic input of the
elementary proof that no Pisot number lies in `[1.499, 1.501]` (`Kol.HM`), replacing the
Schur-function bounds of Dufresnoy–Pisot and Boyd by this Parseval-type bound.
-/

namespace Kol.HM

open PowerSeries Complex Finset

/-- One Blaschke step on coefficient sequences: if `c (1 − ᾱX) = (X − α) a` coefficientwise
and `|α| ≤ 1`, then `∑_{n<N} |cₙ|² ≤ ∑_{n<N} |aₙ|²`. -/
theorem step_energy (α : ℂ) (hα : normSq α ≤ 1) (a c : ℕ → ℂ) (h0 : c 0 = -α * a 0)
    (hs : ∀ n, c (n + 1) = (starRingEnd ℂ) α * c n + a n - α * a (n + 1)) (N : ℕ) :
    ∑ n ∈ range N, normSq (c n) ≤ ∑ n ∈ range N, normSq (a n) := by
  set ρ : ℝ := 1 - normSq α with hρ
  -- the state
  let x : ℕ → ℂ := fun n => Nat.rec 0 (fun k xk => (starRingEnd ℂ) α * xk + a k) n
  have x0 : x 0 = 0 := rfl
  have xs : ∀ n, x (n + 1) = (starRingEnd ℂ) α * x n + a n := fun n => rfl
  have hcx : ∀ n, c n = -α * a n + (ρ : ℂ) * x n := by
    intro n
    induction n with
    | zero => rw [h0, x0]; ring
    | succ n ih =>
      rw [hs, ih, xs, hρ]
      have : (starRingEnd ℂ) α * α = ((normSq α : ℝ) : ℂ) := by
        rw [mul_comm, mul_conj]
      push_cast
      linear_combination (-a n) * this
  have hE : ∀ n, ρ * normSq (x (n + 1)) + normSq (c n) = ρ * normSq (x n) + normSq (a n) := by
    intro n
    rw [xs, hcx, hρ]
    simp only [normSq_apply, add_re, add_im, mul_re, mul_im, neg_re, neg_im, conj_re, conj_im,
      ofReal_re, ofReal_im]
    ring
  have hρ0 : 0 ≤ ρ := by rw [hρ]; linarith
  have tel : ∀ N, ∑ n ∈ range N, normSq (c n) + ρ * normSq (x N) =
      ∑ n ∈ range N, normSq (a n) := by
    intro N
    induction N with
    | zero => simp [x0]
    | succ N ih => rw [sum_range_succ, sum_range_succ, ← ih]; linarith [hE N]
  have := tel N
  have : 0 ≤ ρ * normSq (x N) := mul_nonneg hρ0 (normSq_nonneg _)
  linarith

/-- The Blaschke factor `(X − α)/(1 − ᾱX)` as a power series. -/
noncomputable def bf (α : ℂ) : PowerSeries ℂ :=
  (X - C α) * (1 - C ((starRingEnd ℂ) α) * X)⁻¹

lemma denom_ne (α : ℂ) : constantCoeff (1 - C ((starRingEnd ℂ) α) * X : PowerSeries ℂ) ≠ 0 := by
  simp

lemma bf_mul_denom (α : ℂ) :
    bf α * (1 - C ((starRingEnd ℂ) α) * X) = X - C α := by
  rw [bf, mul_assoc, PowerSeries.inv_mul_cancel _ (denom_ne α), mul_one]

/-- Multiplying by one Blaschke factor does not increase partial energies. -/
theorem bf_energy (α : ℂ) (hα : normSq α ≤ 1) (a : PowerSeries ℂ) (N : ℕ) :
    ∑ n ∈ range N, normSq (coeff n (bf α * a)) ≤ ∑ n ∈ range N, normSq (coeff n a) := by
  have key : bf α * a * (1 - C ((starRingEnd ℂ) α) * X) = (X - C α) * a := by
    rw [mul_right_comm, bf_mul_denom]
  refine step_energy α hα (fun n => coeff n a) (fun n => coeff n (bf α * a)) ?_ ?_ N
  · have := congrArg (coeff 0) key
    simp only [mul_sub, mul_one, sub_mul, map_sub, coeff_zero_mul_X, ← mul_assoc,
      coeff_C_mul, coeff_zero_X_mul] at this
    linear_combination this
  · intro n
    have := congrArg (coeff (n + 1)) key
    simp only [mul_sub, mul_one, sub_mul, map_sub, ← mul_assoc, coeff_succ_mul_X,
      coeff_C_mul, coeff_succ_X_mul] at this
    rw [coeff_mul_C] at this
    linear_combination this

/-- The finite Blaschke product over a multiset of points. -/
noncomputable def bp (M : Multiset ℂ) : PowerSeries ℂ := (M.map bf).prod

/-- **Energy bound.** A finite Blaschke product with all zeros in the closed unit disk has
`∑_{n<N} |hₙ|² ≤ 1` for every `N`. -/
theorem blaschke_energy (M : Multiset ℂ) (hM : ∀ α ∈ M, normSq α ≤ 1) (N : ℕ) :
    ∑ n ∈ range N, normSq (coeff n (bp M)) ≤ 1 := by
  induction M using Multiset.induction_on generalizing N with
  | empty =>
    simp only [bp, Multiset.map_zero, Multiset.prod_zero]
    rcases N with _ | N
    · simp
    · rw [sum_range_succ']
      simp [coeff_one]
  | cons α M ih =>
    simp only [bp, Multiset.map_cons, Multiset.prod_cons]
    exact (bf_energy α (hM α (Multiset.mem_cons_self _ _)) _ N).trans
      (ih (fun β hβ => hM β (Multiset.mem_cons_of_mem hβ)) N)

/-- `bp M · ∏ (1 − ᾱX) = ∏ (X − α)`. -/
lemma bp_mul (M : Multiset ℂ) :
    bp M * (M.map fun α => (1 - C ((starRingEnd ℂ) α) * X : PowerSeries ℂ)).prod =
      (M.map fun α => (X - C α : PowerSeries ℂ)).prod := by
  induction M using Multiset.induction_on with
  | empty => simp [bp]
  | cons α M ih =>
    simp only [bp, Multiset.map_cons, Multiset.prod_cons] at ih ⊢
    rw [← ih, ← bf_mul_denom α]; ring

end Kol.HM
