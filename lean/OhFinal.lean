import OhTab
import OhRun
import DensityRun.Main

/-!
# one-height, §6: the table of δ_m for m ≤ 25, the certified bound, and the density remark

These use `native_decide`: compiled code computes the arrays, and the density search is a
hypothesis of `DX_small` that `DS.thmA_pos` and `DS.thmA_neg` supply.
-/
namespace Kol.Oh
open List Kol.FS Filter

theorem del_4 : del 4 = 1/2 := by
  have := del_of_test (by omega) (by omega) (by omega) run4; exact_mod_cast this
theorem del_5 : del 5 = 1/4 := by
  have := del_of_test (by omega) (by omega) (by omega) run5; exact_mod_cast this
theorem del_6 : del 6 = 3/11 := by
  have := del_of_test (by omega) (by omega) (by omega) run6; exact_mod_cast this
theorem del_7 : del 7 = 1/5 := by
  have := del_of_test (by omega) (by omega) (by omega) run7; exact_mod_cast this
theorem del_8 : del 8 = 3/19 := by
  have := del_of_test (by omega) (by omega) (by omega) run8; exact_mod_cast this
theorem del_9 : del 9 = 3/31 := by
  have := del_of_test (by omega) (by omega) (by omega) run9; exact_mod_cast this
theorem del_10 : del 10 = 2/19 := by
  have := del_of_test (by omega) (by omega) (by omega) run10; exact_mod_cast this
theorem del_11 : del 11 = 1/11 := by
  have := del_of_test (by omega) (by omega) (by omega) run11; exact_mod_cast this
theorem del_12 : del 12 = 5/83 := by
  have := del_of_test (by omega) (by omega) (by omega) run12; exact_mod_cast this
theorem del_13 : del 13 = 1/17 := by
  have := del_of_test (by omega) (by omega) (by omega) run13; exact_mod_cast this
theorem del_14 : del 14 = 3/80 := by
  have := del_of_test (by omega) (by omega) (by omega) run14; exact_mod_cast this
theorem del_15 : del 15 = 1/31 := by
  have := del_of_test (by omega) (by omega) (by omega) run15; exact_mod_cast this
theorem del_16 : del 16 = 3/115 := by
  have := del_of_test (by omega) (by omega) (by omega) run16; exact_mod_cast this
theorem del_17 : del 17 = 2/97 := by
  have := del_of_test (by omega) (by omega) (by omega) run17; exact_mod_cast this
theorem del_18 : del 18 = 2/135 := by
  have := del_of_test (by omega) (by omega) (by omega) run18; exact_mod_cast this
theorem del_19 : del 19 = 3/206 := by
  have := del_of_test (by omega) (by omega) (by omega) run19; exact_mod_cast this
theorem del_20 : del 20 = 9/901 := by
  have := del_of_test (by omega) (by omega) (by omega) run20; exact_mod_cast this
theorem del_21 : del 21 = 27/2765 := by
  have := del_of_test (by omega) (by omega) (by omega) run21; exact_mod_cast this
theorem del_22 : del 22 = 7/964 := by
  have := del_of_test (by omega) (by omega) (by omega) run22; exact_mod_cast this
theorem del_23 : del 23 = 41/6343 := by
  have := del_of_test (by omega) (by omega) (by omega) run23; exact_mod_cast this
theorem del_24 : del 24 = 41/8511 := by
  have := del_of_test (by omega) (by omega) (by omega) run24; exact_mod_cast this
theorem del_25 : del 25 = 51/12673 := by
  have := del_of_test (by omega) (by omega) (by omega) run25; exact_mod_cast this

/-- **A certified bound.** -/
theorem certified {u : List Bool} (hu : DB.Smooth u) :
    |(d u : ℝ)| ≤ 41/8511*u.length+2^24 := by
  have := theorem_one (m := 24) (by omega) hu
  rwa [del_24,del_25,max_eq_left (by norm_num)] at this

/-- … so in long smooth words the share of 2s is within .00241 of ½. -/
theorem certified_DX : DX ≤ 41/8511 := DX_le fun _ hu => certified hu
theorem certified_share : ∃ N : ℕ, ∀ u, DB.Smooth u → N ≤ u.length →
    |(u.count true : ℝ)/u.length-1/2| ≤ 0.00241 := by
  obtain ⟨N,hN⟩ := long_words (c := 0.00482) (certified_DX.trans_lt (by norm_num))
  refine ⟨N+1,fun u hu hl => ?_⟩
  have p : (0 : ℝ) < u.length := by exact_mod_cast (by omega : 0 < u.length)
  rw [share (length_pos_iff.1 (by omega)),abs_div,abs_of_pos (by positivity : (0:ℝ) < 2*u.length),
    div_le_iff₀ (by positivity)]
  linarith [hN u hu (by omega)]
/-- Theorem 2 at m = 25. -/
theorem certified_two : DX/2 ≤ 0.0047 := by
  have := theorem_two_DX (m := 25) (by omega)
  rw [del_25] at this; linarith

/-- **The remark of §6.** -/
theorem remark_limsup : limsup del atTop < 0.00015 := by
  rw [corollary_three_a]; exact DX_small DS.thmA_pos DS.thmA_neg
theorem remark_DX : DX < 0.00015 := DX_small DS.thmA_pos DS.thmA_neg
theorem remark_share : ∃ N : ℕ, ∀ u, DB.Smooth u → N ≤ u.length →
    |(u.count true : ℝ)/u.length-1/2| ≤ 0.000075 := share_small DS.thmA_pos DS.thmA_neg

end Kol.Oh
#print axioms Kol.Oh.certified
