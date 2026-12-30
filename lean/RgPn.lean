import RgRate

/-!
# structure/fixed-columns, Theorem A(a): the rate of p_n
-/

namespace Kol.Rg
open Kol.Fx

/-- **p_n = 1/(n + log n + O(1))**: the share p_n of the elements of H_n that fix a string of n digits. -/
theorem pn_rate : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → 0 < pn n ∧ |1/pn n-(n+Real.log n)| ≤ C := by
  obtain ⟨c,C,hC,h⟩ := theorem_F
  refine ⟨(|c|+C)/2,fun n hn => ?_⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have s := sv_pos m
  have p : pn (m+2) = 2*sv (m+2) := pn_sv (m+1)
  have np : (0:ℝ) < (m+2:ℕ) := by positivity
  have l : Real.log (m+2:ℕ)/(m+2:ℕ) ≤ 1 := (div_le_one np).2 ((Real.log_le_sub_one_of_pos np).trans (by linarith))
  have b := (h (m+2) hn).trans (mul_le_of_le_one_right hC l)
  rw [p]
  refine ⟨by positivity,?_⟩
  have e : 1/(2*sv (m+2)) = 1/sv (m+2)/2 := by field_simp
  rw [e]
  generalize 1/sv (m+2) = y at *
  have k := abs_le.1 b
  have k1 := neg_abs_le c
  have k2 := le_abs_self c
  rw [abs_le]; constructor <;> linarith [k.1,k.2]

#print axioms pn_rate
end Kol.Rg
