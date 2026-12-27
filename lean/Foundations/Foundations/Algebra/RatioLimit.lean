/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic

/-!
# Ratio limits of linear recurrences

If a sequence of nonzero reals satisfies the linear recurrence of an integer polynomial `p` and
`u (j + 1) / u j → L`, then `p(L) = 0` (`Polynomial.aeval_eq_zero_of_tendsto_ratio`): divide the
recurrence by `u j` and let `j → ∞`.

For `u j = y ⬝ᵥ A ^ j *ᵥ c` with an integer matrix `A`, Cayley–Hamilton supplies the recurrence of
the characteristic polynomial, so a ratio limit `L` is a root of it, hence an algebraic integer
(`Matrix.isIntegral_of_tendsto_ratio`). A rational algebraic integer is an integer, so the ratio
limit is never a non-integer rational (`Matrix.not_tendsto_ratio_rat`).

No analytic continuation is needed. The Vivanti–Pringsheim theorem enters only for the stronger
statement about `limsup (u j) ^ (1 / j)` without a ratio limit.
-/

@[expose] public section

open Filter Topology Finset Polynomial

namespace Polynomial

/-- The ratios `u (j + i) / u j` tend to `L ^ i` when the consecutive ratios tend to `L`. -/
theorem tendsto_ratio_pow {u : ℕ → ℝ} {L : ℝ} (hu : ∀ j, u j ≠ 0)
    (hlim : Tendsto (fun j => u (j + 1) / u j) atTop (𝓝 L)) (i : ℕ) :
    Tendsto (fun j => u (j + i) / u j) atTop (𝓝 (L ^ i)) := by
  induction i with
  | zero =>
    simp only [add_zero, pow_zero]
    exact tendsto_const_nhds.congr fun j => (div_self (hu j)).symm
  | succ i ih =>
    have h1 : Tendsto (fun j => u (j + i + 1) / u (j + i)) atTop (𝓝 L) :=
      hlim.comp (tendsto_add_atTop_nat i)
    have h2 := h1.mul ih
    rw [← pow_succ'] at h2
    refine h2.congr fun j => ?_
    rw [← Nat.add_assoc, div_mul_div_cancel₀ (hu _)]

/-- **Ratio limits are roots.** If `u` is a sequence of nonzero reals satisfying the recurrence
`∑ i, p.coeff i * u (j + i) = 0` of an integer polynomial `p`, and `u (j + 1) / u j → L`, then
`p(L) = 0`. -/
theorem aeval_eq_zero_of_tendsto_ratio {p : ℤ[X]} {u : ℕ → ℝ} {L : ℝ}
    (hrec : ∀ j, ∑ i ∈ range (p.natDegree + 1), (p.coeff i : ℝ) * u (j + i) = 0)
    (hu : ∀ j, u j ≠ 0) (hlim : Tendsto (fun j => u (j + 1) / u j) atTop (𝓝 L)) :
    aeval L p = 0 := by
  have hsum : Tendsto (fun j => ∑ i ∈ range (p.natDegree + 1), (p.coeff i : ℝ) * (u (j + i) / u j))
      atTop (𝓝 (∑ i ∈ range (p.natDegree + 1), (p.coeff i : ℝ) * L ^ i)) :=
    tendsto_finsetSum _ fun i _ => (tendsto_ratio_pow hu hlim i).const_mul _
  have hzero : (fun j => ∑ i ∈ range (p.natDegree + 1), (p.coeff i : ℝ) * (u (j + i) / u j)) =
      fun _ => 0 := by
    funext j
    simp_rw [mul_div_assoc', ← Finset.sum_div, hrec j, zero_div]
  rw [hzero] at hsum
  rw [aeval_eq_sum_range]
  simp_rw [zsmul_eq_mul]
  exact tendsto_nhds_unique hsum tendsto_const_nhds

end Polynomial

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Cayley–Hamilton as a recurrence for `y ⬝ᵥ A ^ j *ᵥ c`. -/
theorem sum_charpoly_coeff_mul_dotProduct_pow (A : Matrix n n ℤ) (y c : n → ℤ) (j : ℕ) :
    ∑ i ∈ range (A.charpoly.natDegree + 1),
      A.charpoly.coeff i * (y ⬝ᵥ (A ^ (j + i)) *ᵥ c) = 0 := by
  have h : y ⬝ᵥ (A ^ j * aeval A A.charpoly) *ᵥ c = 0 := by
    rw [aeval_self_charpoly, mul_zero, zero_mulVec, dotProduct_zero]
  rw [aeval_eq_sum_range, Finset.mul_sum, sum_mulVec, dotProduct_sum] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, ← pow_add, smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- **Ratio limits of `y ⬝ᵥ A ^ j *ᵥ c` are algebraic integers.** If `A` is an integer matrix,
`u j = y ⬝ᵥ A ^ j *ᵥ c` is never zero and `u (j + 1) / u j → L`, then `L` is a root of the
characteristic polynomial of `A` and so an algebraic integer. -/
theorem isIntegral_of_tendsto_ratio (A : Matrix n n ℤ) (y c : n → ℤ) {L : ℝ}
    (hu : ∀ j, y ⬝ᵥ (A ^ j) *ᵥ c ≠ 0)
    (hlim : Tendsto (fun j => ((y ⬝ᵥ (A ^ (j + 1)) *ᵥ c : ℤ) : ℝ) / (y ⬝ᵥ (A ^ j) *ᵥ c : ℤ))
      atTop (𝓝 L)) :
    aeval L A.charpoly = 0 ∧ IsIntegral ℤ L := by
  have hroot : aeval L A.charpoly = 0 := by
    refine aeval_eq_zero_of_tendsto_ratio (u := fun j => ((y ⬝ᵥ (A ^ j) *ᵥ c : ℤ) : ℝ))
      (fun j => ?_) (fun j => by exact_mod_cast hu j) hlim
    exact_mod_cast sum_charpoly_coeff_mul_dotProduct_pow A y c j
  exact ⟨hroot, ⟨A.charpoly, A.charpoly_monic, by rw [← aeval_def, hroot]⟩⟩

/-- `y ⬝ᵥ A ^ (j + N) *ᵥ c` is `y ⬝ᵥ A ^ j *ᵥ c'` with `c' = A ^ N *ᵥ c`. -/
theorem dotProduct_pow_add_mulVec (A : Matrix n n ℤ) (y c : n → ℤ) (j N : ℕ) :
    y ⬝ᵥ (A ^ (j + N)) *ᵥ c = y ⬝ᵥ (A ^ j) *ᵥ ((A ^ N) *ᵥ c) := by
  rw [pow_add, mulVec_mulVec]

/-- **Difference limits are characteristic roots.** If `u j = y ⬝ᵥ A ^ j *ᵥ c` tends to `+∞` and
`u (j + 1) - β * u j → 0`, then `β` is a root of the characteristic polynomial of `A`, hence an
algebraic integer. -/
theorem isIntegral_of_tendsto_sub (A : Matrix n n ℤ) (y c : n → ℤ) {β : ℝ}
    (hinf : Tendsto (fun j => ((y ⬝ᵥ (A ^ j) *ᵥ c : ℤ) : ℝ)) atTop atTop)
    (hdiff : Tendsto (fun j => ((y ⬝ᵥ (A ^ (j + 1)) *ᵥ c : ℤ) : ℝ) - β * (y ⬝ᵥ (A ^ j) *ᵥ c : ℤ))
      atTop (𝓝 0)) :
    aeval β A.charpoly = 0 ∧ IsIntegral ℤ β := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hinf.eventually_gt_atTop 0)
  set u : ℕ → ℝ := fun j => ((y ⬝ᵥ (A ^ j) *ᵥ c : ℤ) : ℝ) with hu
  have hshift : ∀ j, ((y ⬝ᵥ (A ^ j) *ᵥ ((A ^ N) *ᵥ c) : ℤ) : ℝ) = u (j + N) := fun j => by
    simp only [hu]
    rw [dotProduct_pow_add_mulVec]
  have hpos : ∀ j, 0 < u (j + N) := fun j => hN _ (Nat.le_add_left _ _)
  refine isIntegral_of_tendsto_ratio A y ((A ^ N) *ᵥ c) (fun j h => ?_) ?_
  · have := hpos j
    rw [← hshift, h, Int.cast_zero] at this
    exact lt_irrefl _ this
  · have hinv : Tendsto (fun j => (u (j + N))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (hinf.comp (tendsto_add_atTop_nat N))
    have hd : Tendsto (fun j => u (j + N + 1) - β * u (j + N)) atTop (𝓝 0) := by
      have := hdiff.comp (tendsto_add_atTop_nat N)
      refine this.congr fun j => ?_
      simp only [Function.comp_apply, hu]
    have key := (hd.mul hinv).const_add β
    rw [mul_zero, add_zero] at key
    refine key.congr fun j => ?_
    have hne := (hpos j).ne'
    rw [hshift, hshift, Nat.add_right_comm]
    field_simp
    ring

/-- A real algebraic integer that is rational is an integer. -/
theorem _root_.Rat.exists_int_eq_of_isIntegral {q : ℚ} (h : IsIntegral ℤ (q : ℝ)) :
    ∃ z : ℤ, (z : ℚ) = q := by
  have h' : IsIntegral ℤ q :=
    (isIntegral_algHom_iff (Rat.castHom ℝ).toIntAlgHom (Rat.cast_injective)).1 h
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 h'
  exact ⟨z, by simpa using hz⟩

/-- **No non-integer rational ratio limit.** With `A`, `y`, `c` as in
`isIntegral_of_tendsto_ratio`, the ratios `u (j + 1) / u j` cannot tend to a rational number that
is not an integer. -/
theorem not_tendsto_ratio_rat (A : Matrix n n ℤ) (y c : n → ℤ) (hu : ∀ j, y ⬝ᵥ (A ^ j) *ᵥ c ≠ 0)
    {q : ℚ} (hq : ∀ z : ℤ, (z : ℚ) ≠ q) :
    ¬ Tendsto (fun j => ((y ⬝ᵥ (A ^ (j + 1)) *ᵥ c : ℤ) : ℝ) / (y ⬝ᵥ (A ^ j) *ᵥ c : ℤ))
      atTop (𝓝 (q : ℝ)) := fun hlim =>
  let ⟨z, hz⟩ := Rat.exists_int_eq_of_isIntegral (isIntegral_of_tendsto_ratio A y c hu hlim).2
  hq z hz

end Matrix
