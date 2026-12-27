import EndCases

namespace Kol.EndsTest
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages
variable {a b c d e i j x y z r q n m N : ℕ}

lemma early (l : x < 5) (p : Double x) : x = 1 ∨ x = 3 := by
  interval_cases x <;> first | omega | revert p; unfold Double; decide

lemma firstPair (p : B 1) : Strong 1 3 := by
  have h : Strong 0 2 := Strong.pad p le_rfl le_rfl
  have t : Strong 1 2 := h.sub (by decide) (by decide) le_rfl
  have u : Strong 0 4 := t.pad le_rfl (by decide)
  exact u.sub (by decide) (by decide) (by decide)

lemma enough (x : ℕ) : ∃ n ≥ 1, ∀ q ≥ n, Late q x x → B x := by
  by_cases h : B x
  · exact ⟨1,le_rfl,fun _ _ _ => h⟩
  unfold B Strong at h
  push Not at h
  obtain ⟨m,u⟩ := h
  exact ⟨m+1,by omega,fun q l t => (u (t.down (by omega))).elim⟩

theorem allDoubles : Test Double ↔ Hrec ∨ (B 4 ∧ ¬ B 3) := by
  constructor
  · intro p
    have b := D_iff.mp (Test.sub p (fun _ h => h.2))
    by_cases g : B 3
    · have f := (sixOfFour b).sub le_rfl le_rfl (by decide)
      exact Or.inl (recurrence.mpr (doubleTwo (p.pair (by unfold Double; decide : Double 3) g f)))
    exact Or.inr ⟨b,g⟩
  intro p
  obtain ⟨n,l,t⟩ := enough 1
  obtain ⟨m,_,u⟩ := enough 3
  refine ⟨n+m,by omega,?_⟩
  intro q h x d r s
  by_cases g : 5 ≤ x
  · rcases p with e|e
    · exact allTail (recurrence.mp e) (by omega) (by omega) q
    exact allPairs e.1 g q
  rcases early (by omega) d with rfl|rfl
  · exact firstPair (t q (by omega) r) q
  · rcases p with e|e
    · exact allTail (recurrence.mp e) (by decide) (by decide) q
    exact (e.2 (u q (by omega) r)).elim

theorem forwardH : Hforward ↔ Hrec := by
  refine ⟨fun p => recurrence.mpr (forwardTwo.mp (prefixBack p)),?_⟩
  intro p n
  exact p n 1

theorem theoremTwo : (D ↔ J 5) ∧ (J 5 ↔ Supply 4 4) ∧ (J 4 ↔ Supply 3 3) ∧
    (J 3 ↔ Supply 2 2) ∧ (J 3 ↔ Hrec) :=
  ⟨D_iff.trans five.symm,five.trans ⟨fun h => Strong.forward h,fromFour⟩,
    four.trans forwardThree.symm,three.trans forwardTwo.symm,three.trans recurrence.symm⟩

#print axioms allDoubles
#print axioms forwardH
#print axioms theoremTwo
end Kol.EndsTest
