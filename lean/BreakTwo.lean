import TailD

/-! The recurrence section of close-ages v1.1. Finite precision allows varying witnesses. -/
namespace Kol.TailTwo
open Kol.Seeds Kol.FirstStart Kol.ReturnPads Kol.ReturnGaps

def FiniteSupply (a : ℕ) := ∀ n, ∃ y, a < y ∧ phs n y = phs n a

lemma finite_iff (a : ℕ) : FiniteSupply a ↔ Supply a a := by
  constructor
  · intro h n
    obtain ⟨y,l,e⟩ := h n
    exact ⟨y-a,by omega,by simp [seg_self],by rwa [Nat.add_sub_of_le l.le,eq_comm]⟩
  · intro h n
    obtain ⟨d,p⟩ := h n
    exact ⟨a+d,Nat.lt_add_of_pos_right p.pos,p.bits.symm⟩

lemma single (n : ℕ) : (∃ y, 2 < y ∧ phs n y = phs n 2) ↔ Copy 0 2 (endCut n) := by
  constructor
  · rintro ⟨y,h,e⟩
    obtain ⟨d,q,_⟩ := grow_copy h e
    exact ⟨d,q⟩
  · intro p
    have aux (i r : ℕ) (s : Copy r 2 (endCut i)) : Copy (r+i) 2 2 := by
      induction i generalizing r with
      | zero => exact s
      | succ i ih =>
        apply (show Copy (r+1+i) 2 2 → Copy (r+i.succ) 2 2 by rw [show r+1+i = r+i.succ by omega]; exact id)
        apply ih
        apply decode_pad (by decide) (by have := long i; omega)
        rw [fixed]
        rw [end_step] at s; exact s
    obtain ⟨d,q⟩ := aux n 0 p
    rw [Nat.zero_add] at q
    exact ⟨2+d,Nat.lt_add_of_pos_right q.pos,q.bits.symm⟩

theorem supply_recurrence : FiniteSupply 2 ↔ TailRec := by
  refine ⟨?_,fun h => (finite_iff 2).mpr (supply h)⟩
  intro h a b ha ab N
  obtain ⟨y,l,t⟩ := h (N+b)
  obtain ⟨d,q,eq,_⟩ := grow_copy l t
  have := grows l (N+b)
  have := long (N+b)
  exact ⟨a+d,b+d,by omega,by omega,(q.inner ha ab (by omega)).eq.symm⟩

theorem alternatives : FiniteSupply 2 ↔ Universal ∨ ExactTwo :=
  supply_recurrence.trans theoremD

#print axioms single
#print axioms supply_recurrence
#print axioms alternatives
end Kol.TailTwo
