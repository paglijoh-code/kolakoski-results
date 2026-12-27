import ColReduction
import DensityRun.Main

namespace Kol.Columns.Balance
open Filter

/-- Link the earlier signed depth-28 results. No depth-26 search is used. -/
theorem improvedOfEmpty (h : terminalEmpty) :
    (2.31 / 10^17 : ℝ) < density (fun y => phs 16 y = bits4) ∧
    (1.499975-1 : ℝ)/(D*1.500025^48) ≤ @density joint (Classical.decPred _) :=
  stronger DS.thmA_pos DS.thmA_neg (fromVertices h)

#print axioms improvedOfEmpty
end Kol.Columns.Balance
