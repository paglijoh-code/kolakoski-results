import OddIsolate

namespace Kol.OddChoice
open Kol.EndsTest Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Ages
variable {x y z n i q N a b : ℕ}

lemma singleton (e : P i = x) (t : k x ≠ k (x+1)) : k i = false ∧ P (i+1) = x+1 := by
  have f : k i = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have g := (SQ.run_len i).mp h
    rw [e] at g
    exact t g.symm
  exact ⟨f,by rw [P_succ,e,f]; rfl⟩

lemma noAlt (x : ℕ) (a : k x ≠ k (x+1)) (b : k (x+1) ≠ k (x+2))
    (c : k (x+2) ≠ k (x+3)) (d : k (x+3) ≠ k (x+4)) : False := by
  obtain ⟨i,e⟩ := (RO.bd_iff (show 1 ≤ x+1 by omega)).mpr a
  obtain ⟨u,l⟩ := singleton e b
  obtain ⟨v,r⟩ := singleton l c
  obtain ⟨w,_⟩ := singleton r d
  exact FC.no3 i (u.trans v.symm) (w.trans v.symm)

lemma middle (a : k x = false) (b : k (x+2) = false) : k (x+1) = true := by
  cases e : k (x+1)
  · exact (FC.no3 x (a.trans e.symm) (b.trans e.symm)).elim
  · rfl

lemma threeEven (l : x.bodd = false) : Source x ∨ Source (x+2) ∨ Source (x+4) := by
  by_contra! bad
  have f := Bool.eq_false_iff.mpr (fun t => bad.1 ⟨l,t⟩)
  have g := Bool.eq_false_iff.mpr (fun t => bad.2.1 ⟨by rw [Nat.bodd_add,l]; decide,t⟩)
  have h := Bool.eq_false_iff.mpr (fun t => bad.2.2 ⟨by rw [Nat.bodd_add,l]; decide,t⟩)
  have m := middle f g
  have n := middle g h
  exact noAlt x (by rw [f,m]; decide) (by rw [m,g]; decide)
    (by rw [g,n]; decide) (by rw [n,h]; decide)

theorem everySix (x : ℕ) : ∃ y, x ≤ y ∧ y ≤ x+5 ∧ Source y := by
  obtain ⟨z,l,r,t⟩ : ∃ z, x ≤ z ∧ z ≤ x+1 ∧ z.bodd = false := by
    cases e : x.bodd
    · exact ⟨x,le_rfl,by omega,e⟩
    · exact ⟨x+1,by omega,le_rfl,by rw [Nat.bodd_succ,e]; rfl⟩
  rcases threeEven t with h|h|h
  · exact ⟨z,l,by omega,h⟩
  · exact ⟨z+2,by omega,by omega,h⟩
  · exact ⟨z+4,by omega,by omega,h⟩

#print axioms everySix
end Kol.OddChoice
