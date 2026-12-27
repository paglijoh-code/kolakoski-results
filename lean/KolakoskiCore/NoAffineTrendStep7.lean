import Foundations
import KolakoskiCore.NoAffineTrend

/-!
# no-affine-trend, Step 7: β is a characteristic root

The note writes `d_n = 1ᵀ Mⁿ u` for the integer incidence matrix `M` of the window substitution,
and Step 6 gives `d_{n+1} − β d_n → 0` with `d_n → ∞`. From these alone, `β` is a root of the
characteristic polynomial of `M`, hence an algebraic integer, and not an integer since it lies in
`[1.499, 1.501]`. The Pisot half (`step7_pisot`: every other root of the minimal polynomial has
modulus `< 1`) follows from the Pisot–Vijayaraghavan criterion
`Pisot.norm_lt_one_of_tendsto_sub_mul` in the Foundations library.
-/

open Filter Topology Matrix

namespace Kol.NAT

/-- **Step 7, the eigenvalue half.** If `d n = y ⬝ᵥ Mⁿ *ᵥ c` tends to `+∞` and
`d (n + 1) − β d n → 0`, with `β ∈ [1.499, 1.501]`, then `β` is a root of the characteristic
polynomial of `M`, an algebraic integer, and not an integer. -/
theorem step7_charpoly_root {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ)
    (y c : ι → ℤ) {β : ℝ} (ha : 1.499 ≤ β) (hb : β ≤ 1.501)
    (hinf : Tendsto (fun n => ((y ⬝ᵥ (M ^ n) *ᵥ c : ℤ) : ℝ)) atTop atTop)
    (hdiff : Tendsto (fun n => ((y ⬝ᵥ (M ^ (n + 1)) *ᵥ c : ℤ) : ℝ) - β * (y ⬝ᵥ (M ^ n) *ᵥ c : ℤ))
      atTop (𝓝 0)) :
    Polynomial.aeval β M.charpoly = 0 ∧ IsIntegral ℤ β ∧ ∀ m : ℤ, β ≠ m :=
  ⟨(isIntegral_of_tendsto_sub M y c hinf hdiff).1, (isIntegral_of_tendsto_sub M y c hinf hdiff).2,
    band_not_int ha hb⟩

/-- **Step 7, β is a Pisot number.** Under the hypotheses of `step7_charpoly_root`, `β > 1` is an
algebraic integer and every other complex root of its minimal polynomial over `ℤ` has modulus `< 1`.
-/
theorem step7_pisot {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ)
    (y c : ι → ℤ) {β : ℝ} (ha : 1.499 ≤ β) (hb : β ≤ 1.501)
    (hinf : Tendsto (fun n => ((y ⬝ᵥ (M ^ n) *ᵥ c : ℤ) : ℝ)) atTop atTop)
    (hdiff : Tendsto (fun n => ((y ⬝ᵥ (M ^ (n + 1)) *ᵥ c : ℤ) : ℝ) - β * (y ⬝ᵥ (M ^ n) *ᵥ c : ℤ))
      atTop (𝓝 0)) :
    IsIntegral ℤ β ∧ 1 < β ∧ ∀ θ : ℂ, Polynomial.aeval θ (minpoly ℤ β) = 0 → θ ≠ β → ‖θ‖ < 1 := by
  have hβ := (step7_charpoly_root M y c ha hb hinf hdiff).2.1
  refine ⟨hβ, by norm_num at ha ⊢; linarith, fun θ hθ hθβ => ?_⟩
  refine Pisot.norm_lt_one_of_tendsto_sub_mul hβ hdiff (fun N => ?_) hθ hθβ
  obtain ⟨n, hn⟩ := (hinf.eventually_ge_atTop 1).exists_forall_of_atTop
  refine ⟨max N n, le_max_left _ _, fun h0 => ?_⟩
  have := hn (max N n) (le_max_right _ _)
  rw [h0, Int.cast_zero] at this
  norm_num at this

end Kol.NAT
