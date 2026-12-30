import FrWords
import SmoothFinal

/-! first-repeats, Theorem 3 with the constants of the computer-assisted density bound. -/
namespace Kol.Fr
open List

/-- The rates from the density bound (compiler-trusted). -/
theorem rate_run : Rate 1.49995 1.50005 1385 2771 2772 := by
  have key (u v : ℕ) (h : u ≤ v) : |2*((P v:ℝ)-P u)-3*((v:ℝ)-u)| ≤ ((v:ℝ)-u)/10000+2769 := by
    have b := Serial.block_run h
    have e : (2*((P v:ℝ)-P u)-3*((v:ℝ)-u)) = (d (seg u v):ℝ) := by
      have a := P_eq_add h
      have l := length_seg u v
      have c := valsum_eq (seg u v)
      have t := DZ.count_add (seg u v)
      have : (P v:ℝ) = P u+valsum (seg u v) := by exact_mod_cast a
      have l' : ((seg u v).length:ℝ) = v-u := by rw [l,Nat.cast_sub h]
      have c' : (valsum (seg u v):ℝ) = (seg u v).length+(seg u v).count true := by exact_mod_cast c
      have t' : ((seg u v).count true:ℝ)+(seg u v).count false = (seg u v).length := by
        exact_mod_cast t
      rw [d]; push_cast; linarith
    rw [e]
    refine b.trans (le_of_eq (by ring))
  constructor <;> norm_num
  · intro u v h; have := (abs_le.1 (key u v h)).1; linarith
  · intro u v h; have := (abs_le.1 (key u v h)).2; linarith

lemma log_three_halves : (0.4054649 : ℝ) < Real.log (3/2) ∧ Real.log (3/2) < 0.4054653 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := 1/3) (by norm_num [abs_of_pos]) 14
  have e : Real.log (1-1/3) = -Real.log (3/2) := by rw [← Real.log_inv]; norm_num
  rw [e,abs_of_pos (show (0:ℝ) < 1/3 by norm_num)] at h
  simp only [Finset.sum_range_succ,Finset.sum_range_zero] at h
  norm_num at h
  rw [abs_le] at h
  constructor <;> linarith [h.1,h.2]

/-- β₀ = 1.0001644… -/
theorem expo_run : 1.0001644 < expo 1.49995 1.50005 ∧ expo 1.49995 1.50005 < 1.0001645 := by
  obtain ⟨a,b⟩ := log_three_halves
  have q0 := Real.log_div (show (1.50005:ℝ) ≠ 0 by norm_num) (show (1.49995:ℝ) ≠ 0 by norm_num)
  have q1 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1.50005/1.49995 by norm_num)
  have q2 := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 1.50005/1.49995 by norm_num)
  have r0 := Real.log_div (show (1.49995:ℝ) ≠ 0 by norm_num) (show (3/2:ℝ) ≠ 0 by norm_num)
  have r1 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1.49995/(3/2) by norm_num)
  have r2 := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 1.49995/(3/2) by norm_num)
  rw [q0] at q1 q2
  rw [r0] at r1 r2
  have p : 0 < Real.log 1.49995 := Real.log_pos (by norm_num)
  norm_num at q1 q2 r1 r2 a b p ⊢
  rw [expo]
  constructor
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

end Kol.Fr
