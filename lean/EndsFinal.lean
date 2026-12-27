import KolakoskiCore.DensitySmooth
import EndsRun

/-! Density §5 and block discrepancy §3(a) after discharging the end table. -/
namespace Kol.DB.Finite

theorem end_table : EndCheck := endCheck_of_run Ends.verified

theorem attained {i : ℕ} {m : ℤ} (h : maxima[i]? = some m) :
    ∃ a ts, List.length ts = i ∧ |d (Wf [a] ts)| = m :=
  (exact_maxima Ends.verified h).2

theorem smooth_of_search (search : LiveCheck) {w : List Bool} (hw : Smooth w) :
    |(d w : ℝ)| ≤ (w.length : ℝ) / 10000 + 2769 := theoremC search end_table hw

theorem share_of_search (search : LiveCheck) {w : List Bool} (hw : Smooth w) (hne : w ≠ []) :
    |(w.count true : ℝ) / w.length - 1/2| ≤ 1/20000 + 1385 / w.length :=
  share search end_table hw hne

theorem block_of_search (search : LiveCheck) {u v : ℕ} (huv : u ≤ v) :
    |(d (seg u v) : ℝ)| ≤ 100 / 10 ^ 6 * ((v : ℝ) - u) + 2769 :=
  every_block search end_table huv

#print axioms end_table
#print axioms attained
#print axioms smooth_of_search
#print axioms share_of_search
#print axioms block_of_search

end Kol.DB.Finite
