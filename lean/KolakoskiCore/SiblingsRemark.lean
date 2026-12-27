/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.Siblings

/-!
# The Remark on second fixed points is false for `T1821`

The sibling-sequences note, after Theorem S, says that in the 12 rules with an integer point
(δ = −1) *both* the lower and the upper Beatty word are fixed points. For `T1821 = 1,12/2,22`
(`b = 1`, ℓ = 2, δ = −1, `c(0 + h) = 1`, so the integer point is at `m = 0`) this fails:

* `fixed_T1821_head`: every fixed point starts with the letter 1, since in phase 0 both
  `w(0,1) = 1` and `w(0,2) = 12` begin with 1;
* `lower_T1821_head`: the lower Beatty word starts with 2;
* `lower_T1821_not_fixed`: so the lower Beatty word is not a fixed point;
* `unique_fixed_T1821`: the rule has exactly one fixed point, the upper Beatty word.
-/

namespace Kol.Sib

/-- Every fixed point of `T1821` starts with `1`. -/
theorem fixed_T1821_head (y : ℕ → Bool) (hy : IsFixed wT1821 (Lw wT1821) y) : y 0 = false := by
  have h := hy.2 0 0 (by cases y 0 <;> decide)
  simp only [P, Finset.range_zero, Finset.sum_empty, add_zero] at h
  rw [h]; cases y 0 <;> decide

/-- A fixed point of `T1821` has second letter `2`. -/
theorem fixed_T1821_second (y : ℕ → Bool) (hy : IsFixed wT1821 (Lw wT1821) y) :
    y 1 = true := by
  have h0 := fixed_T1821_head y hy
  have h := hy.2 1 0 (by cases y 1 <;> decide)
  have hP : P (Lw wT1821) y 1 = 1 := by simp [P, h0, Lw, wT1821]
  rw [hP] at h
  cases h1 : y 1
  · rw [h1] at h; simp [ph, wT1821] at h
  · rfl

/-- The lower Beatty word of `T1821` starts with `2`: `c·h = 1`, so `⌊c(0 + h)⌋ = 1 =
⌊c(1 + h)⌋`. -/
theorem lower_T1821_head :
    beatty false (cOf 2 (-1)) (hOf 2 (-1) (eS false false) (fS false 1)) false 0 = true := by
  have he : eS false false = -2 := by decide
  have hf : fS false 1 = 1 := by decide
  simp only [he, hf]
  have hv0 : cOf 2 (-1) * (((0 : ℕ) : ℝ) + hOf 2 (-1) (-2) (1)) = (1 : ℝ) + (0 : ℝ) * √2 := by
    rw [mul_add, ch2m_m2_1, c2m_def]; push_cast; ring
  have hF0 : Fb false (cOf 2 (-1) * (((0 : ℕ) : ℝ) + hOf 2 (-1) (-2) (1))) = 1 :=
    Fb_low _ _ (by rw [hv0]; push_cast; norm_num) (by rw [hv0]; push_cast; norm_num)
  have hv0p : cOf 2 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (-1) (-2) (1)) =
      (2 : ℝ) + ((-1 : ℝ) / 2) * √2 := by
    rw [mul_add, mul_add, ch2m_m2_1, c2m_def]; push_cast; ring
  have hF0p : Fb false (cOf 2 (-1) * (((0 : ℕ) : ℝ) + 1 + hOf 2 (-1) (-2) (1))) = 1 :=
    Fb_low _ _ (by rw [hv0p]; push_cast; nlinarith [s2_lo, s2_hi])
      (by rw [hv0p]; push_cast; nlinarith [s2_lo, s2_hi])
  rw [beatty, hF0p, hF0]; decide

/-- **Counterexample to the Remark (second fixed points).** The lower Beatty word of `T1821` is
not a fixed point. -/
theorem lower_T1821_not_fixed :
    ¬ IsFixed wT1821 (Lw wT1821)
      (beatty false (cOf 2 (-1)) (hOf 2 (-1) (eS false false) (fS false 1)) false) := by
  intro h
  have := fixed_T1821_head _ h
  rw [lower_T1821_head] at this
  exact Bool.noConfusion this

/-- `T1821` has exactly one fixed point, the upper Beatty word. -/
theorem unique_fixed_T1821 (y : ℕ → Bool) (hy : IsFixed wT1821 (Lw wT1821) y) :
    y = beatty true (cOf 2 (-1)) (hOf 2 (-1) (eS false false) (fS false 1)) false := by
  apply unique_T1821 y hy
  rw [fixed_T1821_head y hy, fixed_T1821_second y hy]
  decide

end Kol.Sib
