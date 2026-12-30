import EsSigned
import SrDeltaRun

/-! even-stretches, (1.1) and Theorem 1(b) with the computer-assisted bound of D. -/
namespace Kol.Es
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Dk Set MeasureTheory Filter Topology ProbabilityTheory

/-- **(1.1)**, computer-assisted: 0 ≤ D < 5.03·10⁻¹⁰. -/
theorem D_small : 0 ≤ D ∧ D < 5.03/10^10 := by
  have l := Real.log_two_gt_d9
  have a := Sr.delta_small
  refine ⟨div_nonneg Sr.dl_nonneg (by linarith),?_⟩
  rw [D,div_lt_iff₀ (by linarith)]
  norm_num at a ⊢; linarith

/-- **Theorem 1(b)**: any c > 5.03·10⁻¹⁰ gives smooth sequences with frequency exactly 1/2. -/
theorem one_b_run {c : ℝ} (hc : 5.03/10^10 < c) (h : ∃ᶠ n : ℕ in atTop, ∃ d, FF n d ≤ (2:ℝ)^(-(c*n))) :
    0 < bal ∧ ∃ x ∈ Xs, ∀ s : ℤ, s = 1 ∨ s = -1 → Tendsto (fun n : ℕ => birkhoffAverage ℝ (zsh s)
      ({x : ℤ → Bool | x 0 = true}.indicator fun _ => (1:ℝ)) n x) atTop (𝓝 (1/2)) := by
  have p : 0 < bal := by linarith [one_b h,D_small.2]
  exact ⟨p,(Sr.half_of_bal p).2⟩
end Kol.Es
