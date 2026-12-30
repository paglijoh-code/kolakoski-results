import SrExact
import OdSec
import SmoothFinal

/-! short-returns, Proposition 11 for smooth words, with the density search (`native_decide`). -/
namespace Kol.Sr
open Kol.Od

lemma run_smooth {V : List Bool} (h : DB.Smooth V) (s : List Bool) :
    DB.Smooth (run (X val) V s) := by
  induction s generalizing V with
  | nil => exact h
  | cons c s ih => refine ih ?_; change DB.Smooth (X val c V); rw [X_E]; exact DB.smooth_E h c

lemma S_d (w : List Bool) : 2*(S val w : ℤ) = 3*w.length+d w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [S_cons]
    cases x <;> simp [d,val] at ih ⊢ <;> linarith

/-- **Proposition 11**, with β = 1.5·10⁻⁴ and C₀ = 2769. -/
theorem prop_eleven_smooth {V : List Bool} (hV : V ≠ []) (h : DB.Smooth V) (s : List Bool) :
    (∀ j < s.length, Sharp (1.5/10^4) 2769 V s j → Sharp (1.5/10^4) 2769 V s (j+1) →
      2*Ln val V s (j+1) = 3*Ln val V s j) ∧
    ∀ j, j+9 ≤ s.length → ¬∀ i ≤ 9, Sharp (1.5/10^4) 2769 V s (j+i) := by
  refine prop_eleven le_rfl (by norm_num) hV fun j hj => ?_
  have a := S_d (Wd val V s j)
  rw [← Ln_succ V s hj] at a
  have b : (2*(Ln val V s (j+1) : ℝ)-3*Ln val V s j) = (d (Wd val V s j) : ℝ) := by
    have : 2*(Ln val V s (j+1) : ℤ)-3*(Ln val V s j : ℤ) = d (Wd val V s j) := by
      unfold Ln at a ⊢; linarith
    exact_mod_cast this
  rw [b]
  have := Serial.density_run (run_smooth h (s.take j))
  refine this.trans ?_
  change ((Ln val V s j : ℕ) : ℝ)/10000+2769 ≤ _
  have : (0:ℝ) ≤ Ln val V s j := Nat.cast_nonneg _
  linarith

end Kol.Sr
