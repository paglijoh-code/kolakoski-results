import SrDeltaRun
import SrNine

/-! short-returns, Corollary 9 with the value of δ: it rests on the density search. -/
namespace Kol.Sr
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Dk MeasureTheory Filter Topology

/-- **Corollary 9(a)**. -/
theorem corollary_nine_a (h : bal = 0) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, ∃ V : List Bool, DB.Smooth V ∧ Even V.length ∧ V ≠ [] ∧
      (V.length:ℝ) ≤ Real.exp (γ*n) ∧ Real.exp (-(36/10^11)*n) ≤ pr n fun s =>
        (∀ m < n, 2 ∣ Ln val V s m) ∧ (1/2:ℝ)*n < Hi 25 n V s ∧ (n:ℝ)-Hi 9 n V s < 15/10^7*n :=
  nine_a (by have := delta_small; norm_num at this ⊢; exact this) (returns_zero h) hγ

/-- **The sufficient estimate (2.1)**, Corollary 9(b). -/
theorem corollary_nine_b (h : EstWord) : 0 < bal ∧ (∃ η, Gd η ∧ η.map OM.cpl = η) ∧
    ∃ x ∈ Xs, ∀ s : ℤ, s = 1 ∨ s = -1 → Tendsto (fun n : ℕ => birkhoffAverage ℝ (zsh s)
      ({x : ℤ → Bool | x 0 = true}.indicator fun _ => (1:ℝ)) n x) atTop (𝓝 (1/2)) := by
  have b := nine_b (by have := delta_small; norm_num at this ⊢; exact this) h
  exact ⟨b,half_of_bal b⟩

/-- **Corollary 9(c)**. -/
theorem corollary_nine_c (h : EstMean) : 0 < bal :=
  nine_c (by have := delta_small; norm_num at this ⊢; exact this) h

/-- (2.1) and the condition of Corollary 9(c) each imply the condition of Theorem R(b). -/
theorem order_of_conditions : (EstWord → Late) ∧ (EstMean → Late) :=
  ⟨late_of_word (by have := delta_small; norm_num at this ⊢; exact this),
    late_of_mean (by have := delta_small; norm_num at this ⊢; exact this)⟩

end Kol.Sr
