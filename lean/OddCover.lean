import OddReverse

namespace Kol.OddChoice
open Kol.EndsTest Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Ages
variable {x y z n i q N a b : ℕ}

lemma reversed (p : Protected N) (h : RecGap 1) (m L : ℕ) :
    ∃ x z, L ≤ z ∧ z ≤ x ∧ seg z x = (seg 2 (2+m)).reverse := by
  obtain ⟨x,z,b,l,r,t,e⟩ := reverseLong p h m L
  have w : seg z x = Seeds.orient true (seg 2 b) := by
    change seg z x = (seg 2 b).reverse
    rw [← e,List.reverse_reverse]
  obtain ⟨c,d,u,v,_,g,_⟩ := Breaks.shift_piece w r le_rfl (by omega) t
  exact ⟨d,c,l.trans u,v,g⟩

theorem reverseRec (p : Protected N) (h : RecGap 1) : Hrec := by
  intro m M
  obtain ⟨x,z,l,r,f⟩ := reversed p h m 2
  obtain ⟨y,u,b,j,k,t,e⟩ := reverseLong p h x (M+2)
  have w : seg u y = Seeds.orient true (seg 2 b) := by
    change seg u y = (seg 2 b).reverse
    rw [← e,List.reverse_reverse]
  obtain ⟨c,d,a,v,_,g,_⟩ := Breaks.shift_piece w k l r (by omega)
  change seg c d = (seg z x).reverse at g
  rw [f,List.reverse_reverse] at g
  have s := congrArg List.length g
  rw [length_seg,length_seg] at s
  exact ⟨c-2,by omega,by rw [Nat.add_sub_of_le (by omega : 2 ≤ c),show c+m = d by omega,g]⟩

theorem coverTail (p : Protected N) : ∃ M, ∀ x ≥ M, Strong x (x+1) := by
  by_contra! e
  have g : RecGap 1 := by
    intro n
    obtain ⟨x,l,r⟩ := e n
    exact ⟨x,l,by omega,fun i a b => by rw [show i = x by omega]; exact r⟩
  obtain ⟨x,l,r⟩ := e 2
  exact r (allTail (recurrence.mp (reverseRec p g)) l (by omega))

theorem finiteTypeTail (h : FiniteType) : ∃ M, ∀ x ≥ M, Strong x (x+1) := by
  obtain ⟨N,p⟩ := finiteSources h
  exact coverTail (N := N) p

#print axioms reverseRec
#print axioms finiteTypeTail
end Kol.OddChoice
