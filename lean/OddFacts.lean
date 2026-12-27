import OddNeighbour
import KolakoskiCore.ParityLock

namespace Kol.OddChoice
open Kol.EndsTest Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Ages
variable {x y z n i q N a b : ℕ}

theorem forwardLock (p : {s | Limit s}.Finite) : PL.Morphic PL.kap := by
  apply PL.cols_morphic
  have a : (Strips.mark '' Set.univ).Finite :=
    (columnFinite p).subset (Set.image_subset_range _ _)
  rw [← Set.image_univ]
  apply finiteImage a
  intro x _ y _ h
  funext n
  have e : phs (n+1) x = phs (n+1) y := congrFun h (n+1)
  rw [Strips.snoc,Strips.snoc,Strips.child,Strips.child,
    show phs n x = phs n y from congrFun h n] at e
  exact (List.cons.inj (List.append_cancel_left e)).1

theorem earlyData :
    List.map P [0,1,2,3,4,5,6,7] = [0,1,3,5,6,7,9,10] ∧
    child 8 = 14 ∧ child 10 = 14 ∧ choice 8 ≠ choice 10 ∧ k 12 = false ∧
    left 8 = 11 ∧ right 9 = 15 ∧ left 11 = 16 ∧ right 15 = 24 ∧ left 16 = 23 := by
  decide

#print axioms earlyData
#print axioms forwardLock
end Kol.OddChoice
