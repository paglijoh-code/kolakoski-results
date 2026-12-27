import EndBase

namespace Kol.EndsTest
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages
variable {a b c d e i j x y z r q n m N : ℕ}

def Double (x : ℕ) := k x = k (x+1)
def TouchTwo (x : ℕ) := k x = true ∨ k (x-1) = true

lemma run (t : k i = true) : Double (P i) ∧ P (i+1) = P i+2 :=
  ⟨((SQ.run_len i).mp t).symm,by rw [P_succ,t]; rfl⟩

lemma parent (h : Double x) : ∃ i, P i = x ∧ k i = true := by
  let i := BDK.J x
  have q : P i ≤ x ∧ x < P (i+1) := BDK.J_spec _
  have l := BDK.P_step i
  have e : P i = x := by
    by_contra ne
    have z := (RO.bd_iff (show 1 ≤ x+1 by omega)).mp ⟨i+1,by omega⟩
    exact z h
  exact ⟨i,e,(SQ.run_len i).mpr (by rw [e]; exact h.symm)⟩

lemma edges (h : Double x) (p : 1 ≤ x) : TouchTwo x ∧ TouchTwo (x+2) := by
  have l : k (x-1) ≠ k x := by
    intro e
    exact FC.no3 (x-1) (by rwa [Nat.sub_add_cancel p])
      (by rw [show x-1+2 = x+1 by omega,Nat.sub_add_cancel p]; exact h.symm)
  have r := FC.no3 x h
  unfold TouchTwo Double at *
  rw [show x+2-1 = x+1 by omega]
  revert l r h
  cases k x <;> cases k (x+1) <;> cases k (x-1) <;> cases k (x+2) <;> simp

lemma Late.doubleBack (t : k i = true) (p : Late q (P i) (P i+2)) :
    Late (q+1) i (i+1) := by
  have hi : 1 ≤ i := by
    by_contra! l
    rw [show i = 0 by omega] at t
    exact (by decide : k 0 ≠ true) t
  have u := (run t).2
  have g := le_P i
  have w : Late q (P i-1) (P i+2+1) := by
    intro N
    obtain ⟨d,l,s⟩ := p N
    have eq := s.letter (x := P i) le_rfl (by omega)
    have e := s.letter (x := P i+1) (by omega) (by omega)
    have h := (run t).1
    unfold Double at h
    have z : Shift q (P i-1) (P i+2) d := by
      apply addLeft (by rw [Nat.sub_add_cancel (by omega : 1 ≤ P i)]; exact s) (by omega)
      apply Strips.force eq
      · have b := Strips.prev (P i-1) (by rw [show P i-1+1 = P i by omega,
          show P i-1+2 = P i+1 by omega,h])
        rwa [show P i-1+1 = P i by omega] at b
      · have b := Strips.prev (P i-1+d) (by rw [show P i-1+d+1 = P i+d by omega,
          show P i-1+d+2 = P i+1+d by omega,← eq,← e,h])
        rwa [show P i-1+d+1 = P i+d by omega] at b
    exact ⟨d,l,Strips.rightPad z (by omega) (by omega : 2 ≤ i+1) u
      (by rw [Nat.add_sub_cancel])⟩
  exact w.decodeAt hi (by omega) (by omega) (by omega)

#print axioms Late.doubleBack
end Kol.EndsTest
