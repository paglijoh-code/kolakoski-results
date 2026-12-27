import ColVertices
import ColBudget
import ColFinal

namespace Kol.Columns.Balance

def level (V : Vertices) (r : ℕ) := prune^[r-1] (first V)

theorem reduceLevels (rs : List ℕ) (V : Vertices) (h : 0 ∉ rs) :
    finalGraph rs (induced V) = induced (rs.foldl level V) := by
  induction rs generalizing V with
  | nil => rfl
  | cons r rs ih =>
    cases r with
    | zero => simp at h
    | succ r =>
      change finalGraph rs (liftTrim (r+1) (induced V)) = induced (rs.foldl level (level V (r+1)))
      rw [vertexLevel]
      exact ih _ (by simp_all)

def terminalEmpty := ∀ s, ¬ rounds.foldl level vertex s

theorem fromVertices (h : terminalEmpty) : Supply12 := by
  apply supply_of_empty
  intro s a
  change ¬ finalGraph rounds (induced vertex) s a
  rw [reduceLevels rounds vertex (by decide)]
  exact fun e => h s e.1

theorem rateOfEmpty (h : terminalEmpty) :
    (1.34/10^19 : ℝ) < density (fun y => phs 16 y = bits4) :=
  (quantitative (fromVertices h)).2

#print axioms fromVertices
#print axioms rateOfEmpty
end Kol.Columns.Balance
