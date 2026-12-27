import EndTest

namespace Kol.EndsTest
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages
variable {a b c d e i j x y z r q n m N : ℕ}

lemma fromSix (s : Shift q 5 6 d) : (∃ e, Shift q 4 6 e ∧ d = e) ∨ Shift q 5 7 d := by
  by_cases h : k 4 = k (4+d)
  · exact .inl ⟨d,addLeft s (by decide) h,rfl⟩
  right
  apply addRight s (by decide)
  have g := s.letter (x := 5) le_rfl (by decide)
  have t : k (4+d) = true := by
    rw [show k 4 = false by decide] at h
    cases e : k (4+d)
    · exact (h e.symm).elim
    · rfl
  have l := FC.no3 (4+d) (by rw [show 4+d+1 = 5+d by omega,t,← g]; decide)
  rw [show 4+d+2 = 6+d by omega,show 4+d+1 = 5+d by omega,← g,
    show k 5 = true by decide] at l
  rw [show k 6 = false by decide]
  exact (Bool.eq_false_iff.mpr l).symm

lemma fourOfSix (s : Strong 5 6) : B 4 := by
  intro q N
  obtain ⟨d,l,p⟩ := s q (2*(N+4))
  rcases fromSix p with ⟨e,h,rfl⟩|h
  · obtain ⟨u,t,v,_⟩ := decode h (by decide : 1 ≤ 3) le_rfl (by decide) (by decide)
    have := PR.P_le_two (3+u)
    obtain ⟨w,g,z,_⟩ := padOne (by decide) le_rfl t
    have b : Shift q 4 6 w := z
    exact ⟨w,by omega,b.inner le_rfl le_rfl (by decide)⟩
  · obtain ⟨u,t,v,_⟩ := decode h (by decide : 1 ≤ 4) le_rfl (by decide) (by decide)
    have := PR.P_le_two (4+u)
    exact ⟨u,by omega,t.pos,t.eq,truncBits (by omega) t.bits⟩

lemma threeFour (p : B 3) : B 4 := by
  have h : Strong 4 6 := Strong.pad p (by decide) le_rfl
  exact h.sub le_rfl le_rfl (by decide)

lemma sixOfFour (p : B 4) : Strong 5 6 := by
  have h : Strong 5 7 := Strong.pad p (by decide) le_rfl
  exact h.sub le_rfl (by decide) (by decide)

#print axioms fourOfSix
end Kol.EndsTest
