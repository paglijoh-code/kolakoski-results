import ChSize
import DensityRun.Main

/-! finitely-many-subsystems, the size of d_K: the two searches of density-bound are run in
`DensityRun` (`native_decide`). -/
namespace Kol.CH
open Function Kol.CX Kol.FS OM DZ FG

lemma grown : Grow ((3-501/10^7)/2) ((3+501/10^7)/2) := by
  obtain ⟨t,t0,H⟩ := rows_step DS.thmA_pos DS.thmA_neg
  exact grow_of_rows (by norm_num) (by norm_num) t0 H

theorem size_dK (fin : Finite (Ms FC.Yh)) :
    ∃ (A : Ms FC.Yh) (p : ℕ), 0 < p ∧ IsPeriodicPt (der (dc_base BY)) p A ∧
    (∀ (Y : Ms FC.Yh) (q : ℕ), 0 < q → IsPeriodicPt (der (dc_base BY)) q Y →
      (free Y q : ℝ)/q ≤ (free A p : ℝ)/p) ∧
    170944/100000*((free A p : ℝ)/p) ≤ dK ∧ dK ≤ 170959/100000*((free A p : ℝ)/p) :=
  size_of grown fin

theorem size_third (fin : Finite (Ms FC.Yh)) (o : FC.Yh ≠ TT.Xs) : dK < 8548/10000 :=
  size_omit grown fin o

end Kol.CH
#print axioms Kol.CH.size_dK
#print axioms Kol.CH.size_third
