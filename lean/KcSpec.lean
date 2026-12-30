/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Convex.Mul

/-!
# Powers of a symmetric contraction

For a real symmetric matrix `H` with `|⟨x, Hx⟩| ≤ ⟨x, x⟩`:
`⟨x, (1 − H^n) x⟩ ≤ n ⟨x, (1 − H) x⟩`, and `⟨x, Hx⟩^n ≤ ⟨x, H^n x⟩` for even `n` and unit `x`.
Used in Appendix B.2 of `results/measures/keane-criteria`.
-/

namespace Kol
namespace Kc

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The quadratic form of a matrix. -/
def qf (H : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := x ⬝ᵥ (H *ᵥ x)

lemma spec_form {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (x : ι → ℝ) :
    ∃ (lam c : ι → ℝ) (v : ι → ι → ℝ), (∀ i, v i ⬝ᵥ v i = 1) ∧ (∀ i, H *ᵥ v i = lam i • v i) ∧
      (∀ n : ℕ, qf (H ^ n) x = ∑ i, c i ^ 2 * lam i ^ n) := by
  set b := hH.eigenvectorBasis
  have pars : ∀ y z : ι → ℝ, y ⬝ᵥ z = ∑ i, (⇑(b i) ⬝ᵥ y) * (⇑(b i) ⬝ᵥ z) := by
    intro y z
    have h := b.sum_inner_mul_inner (WithLp.toLp 2 y) (WithLp.toLp 2 z)
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
    rw [dotProduct_comm, ← h]
    exact Finset.sum_congr rfl fun i _ => by rw [dotProduct_comm z]
  have ht : Hᵀ = H := by
    ext i j; have := hH.apply i j; simpa using this
  have eig : ∀ i, H *ᵥ ⇑(b i) = hH.eigenvalues i • ⇑(b i) := fun i =>
    hH.mulVec_eigenvectorBasis i
  have eigp : ∀ i (n : ℕ), H ^ n *ᵥ ⇑(b i) = hH.eigenvalues i ^ n • ⇑(b i) := by
    intro i n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mulVec_mulVec, eig, mulVec_smul, ih, smul_smul, pow_succ,
        mul_comm]
  refine ⟨hH.eigenvalues, fun i => ⇑(b i) ⬝ᵥ x, fun i => ⇑(b i), fun i => ?_, eig, fun n => ?_⟩
  · have h : inner ℝ (b i) (b i) = (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i]; norm_num
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa using h
  · rw [qf, pars]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ⇑(b i) ⬝ᵥ (H ^ n *ᵥ x) = hH.eigenvalues i ^ n * (⇑(b i) ⬝ᵥ x) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, transpose_pow, ht, eigp, smul_dotProduct,
        smul_eq_mul]
    rw [this]; ring

variable {H : Matrix ι ι ℝ}

omit [DecidableEq ι] in
lemma eig_bd (hc : ∀ x, |qf H x| ≤ x ⬝ᵥ x) {v : ι → ℝ} {l : ℝ} (h1 : v ⬝ᵥ v = 1)
    (h : H *ᵥ v = l • v) : |l| ≤ 1 := by
  have := hc v
  rwa [qf, h, dotProduct_smul, h1, smul_eq_mul, mul_one] at this

/-- `⟨x, (1 − H^n) x⟩ ≤ n ⟨x, (1 − H) x⟩`. -/
theorem pow_loss (hH : H.IsHermitian) (hc : ∀ x, |qf H x| ≤ x ⬝ᵥ x) (x : ι → ℝ) (n : ℕ) :
    x ⬝ᵥ x - qf (H ^ n) x ≤ n * (x ⬝ᵥ x - qf H x) := by
  obtain ⟨lam, c, v, h1, h2, h3⟩ := spec_form hH x
  have e0 : x ⬝ᵥ x = ∑ i, c i ^ 2 := by
    have := h3 0; simpa [qf] using this
  have e1 : qf H x = ∑ i, c i ^ 2 * lam i := by
    have := h3 1; simpa using this
  rw [h3 n, e0, e1, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hl := abs_le.1 (eig_bd hc (h1 i) (h2 i))
  have hb := one_add_mul_le_pow (show -2 ≤ lam i - 1 by linarith) n
  rw [add_sub_cancel] at hb
  nlinarith [sq_nonneg (c i), mul_le_mul_of_nonneg_left hb (sq_nonneg (c i))]

/-- `⟨x, Hx⟩^n ≤ ⟨x, H^n x⟩` for even `n` and a unit vector `x`. -/
theorem pow_jensen (hH : H.IsHermitian) {x : ι → ℝ} (hx : x ⬝ᵥ x = 1) {n : ℕ} (hn : Even n) :
    qf H x ^ n ≤ qf (H ^ n) x := by
  obtain ⟨lam, c, v, h1, h2, h3⟩ := spec_form hH x
  have e0 : ∑ i, c i ^ 2 = 1 := by
    have := h3 0; rw [← hx]; simpa [qf] using this.symm
  have e1 : qf H x = ∑ i, c i ^ 2 * lam i := by
    have := h3 1; simpa using this
  rw [h3 n, e1]
  have := (hn.convexOn_pow (𝕜 := ℝ)).map_sum_le (t := Finset.univ) (w := fun i => c i ^ 2)
    (p := lam) (fun i _ => sq_nonneg _) e0 (fun i _ => Set.mem_univ _)
  simpa only [smul_eq_mul] using this

end Kc
end Kol
