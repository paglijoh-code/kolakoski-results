import OneTabs
import OneRun
import OneRun13

/-! one-defect: the result of the finite search. -/
namespace Kol.One
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR Kol.Pairs Kol.RN
variable {x b b' B : ℕ}

section
variable (A : ¬ Supply 3 3) (R : Rows Supply B) (U : OneContact) (G : ∀ u ≥ 5, GapBound u)
include A R U G

/-- The result of the search. -/
theorem search (l : 6 ≤ x) (u : x ≤ 482) (xb : b = x ∨ b = x+1) (s : Strip x b (left x) b') :
    (x,b) ∈ left8 := by
  by_contra no
  rcases (show x < 12 ∨ x = 12 ∨ x = 13 ∨ (14 ≤ x ∧ x < 21) ∨ (21 ≤ x ∧ x < 41) ∨ 41 ≤ x by omega)
    with h | h | h | h | h | h
  · exact part_ok A R U G run6 (by omega) (by omega) l (by omega) xb no s
  · exact part_ok A R U G run12 (by omega) (by omega) (by omega) (by omega) xb no s
  · exact part_ok A R U G run13 (by omega) (by omega) (by omega) (by omega) xb no s
  · exact part_ok A R U G run14 (by omega) (by omega) h.1 (by omega) xb no s
  · exact part_ok A R U G run21 (by omega) (by omega) h.1 (by omega) xb no s
  · exact part_ok A R U G run41 (by omega) (by omega) h (by omega) xb no s
end

#print axioms search
end Kol.One
