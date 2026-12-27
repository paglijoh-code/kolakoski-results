import ColInterior
namespace Kol.Columns
open Filter

theorem basicRate {q : ℕ → Prop} [DecidablePred q] {m : ℕ}
    (block : ∀ᶠ x in atTop, Block q m x) :
    (4/3-1 : ℝ)/(D*(5/3)^m) ≤ density q := by
  apply densityBound block (by norm_num)
  intro ε he
  obtain ⟨L,hL⟩ := exists_nat_gt (1/ε)
  rw [div_lt_iff₀ he] at hL
  filter_upwards [eventually_ge_atTop L] with x hx
  have j := hL.trans_le (mul_le_mul_of_nonneg_right (show (L : ℝ) ≤ x by exact_mod_cast hx) he.le)
  have h := FC.run_sum 0 x
  rw [zero_add,P_zero,Nat.sub_zero] at h
  have u : 3*(P x : ℝ) ≤ 5*x+3 := by exact_mod_cast (show 3*P x ≤ 5*x+3 by omega)
  have l : 4*(x : ℝ) ≤ 3*P x+2 := by exact_mod_cast PR.P_four x
  constructor <;> linarith

theorem positiveBoth (f : Fourteen) (g : Sixteen) :
    (1.87/10^38 : ℝ) < density (fun y => phs 16 y = bits4) ∧
    (4.04/10^39 : ℝ) < @density joint (Classical.decPred _) := by
  classical
  constructor
  · apply lt_of_lt_of_le _ (basicRate (Eventually.of_forall (deep f g)))
    norm_num [D]
  · have b : ∀ᶠ a in atTop, Block joint 133 a := by
      filter_upwards [eventually_gt_atTop 4] with a ha
      exact deeper f g a ha
    apply lt_of_lt_of_le _ (basicRate b)
    norm_num [D]

#print axioms positiveBoth
end Kol.Columns
