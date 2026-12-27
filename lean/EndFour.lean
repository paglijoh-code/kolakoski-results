import EndCover

namespace Kol.EndsTest
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages
variable {a b c d e i j x y z r q n m N : ℕ}

theorem D_iff : D ↔ B 4 :=
  ⟨fun p => fourOfSix (six p),fun p => ⟨1,le_rfl,fun q _ _ h _ _ => allPairs p h.1 q⟩⟩

theorem theoremOne : (D ↔ Strong 5 6) ∧ (D ↔ ∀ x ≥ 5, Strong x (x+1)) ∧
    (D ↔ B 3 ∨ B 4) := by
  exact ⟨⟨six,fun p => D_iff.mpr (fourOfSix p)⟩,
    ⟨fun p _ h => sites (six p).forward h,fun p => D_iff.mpr (fourOfSix (p 5 le_rfl))⟩,
    ⟨fun p => Or.inr (D_iff.mp p),fun h => D_iff.mpr (h.elim threeFour id)⟩⟩

theorem five : J 5 ↔ B 4 :=
  ⟨fun p => D_iff.mp p.doubles,fun p => ⟨1,le_rfl,fun q _ _ h _ _ => allPairs p h q⟩⟩

lemma fourPair (p : B 3) (l : 4 ≤ x) : Strong x (x+2) := by
  rcases l.eq_or_lt with rfl|h
  · exact Strong.pad p (by decide) le_rfl
  exact allPairs (threeFour p) h

theorem four : J 4 ↔ B 3 := by
  refine ⟨fun p => ?_,fun p => ⟨1,le_rfl,fun q _ _ h _ _ => fourPair p h q⟩⟩
  have b := five.mp (p.down (by decide))
  have v := (sixOfFour b).sub (by decide : 5 ≤ 6) le_rfl le_rfl
  exact Strong.unpad (a := 3) (b := 3) (Test.pair p le_rfl b v) (by decide) le_rfl

theorem forwardThree : Supply 3 3 ↔ B 3 := by
  refine ⟨fun p => ?_,fun p => Strong.forward p⟩
  have h : Supply 4 6 := supply_pad (by decide) le_rfl p
  have b := fromFour (supplySub h le_rfl le_rfl (by decide))
  have r : Strong 4 6 := by
    intro q
    apply escalate (h q)
    intro d s
    rw [show 6+d = 4+d+2 by omega]
    exact (allPairs b (by have := s.pos; omega)).forward q
  exact Strong.unpad (a := 3) (b := 3) r (by decide) le_rfl

#print axioms theoremOne
#print axioms five
#print axioms four
#print axioms forwardThree
end Kol.EndsTest
