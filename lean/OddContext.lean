import OddWindow

namespace Kol.OddChoice
open Kol.EndsTest Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Ages
variable {x y z n i q N a b : ℕ}

variable {c : Bool} {s : Codes}

def Context (c : Bool) (x : ℕ) := if c then k (x+1) = false ∧ k (x+2) = false
  else 2 ≤ x ∧ k (x-2) = false ∧ k (x-1) = false

lemma context (p : Source x) : Context (choice x) (child x) := by
  obtain ⟨_,a,b,_⟩ := shape p
  have := p.pos.trans (le_P x)
  unfold Context child
  split
  · rw [show left x+1 = P x by unfold left; omega,show left x+2 = P x+1 by unfold left; omega]
    exact ⟨a,b⟩
  exact ⟨by omega,by rwa [Nat.add_sub_cancel],by rw [show P x+2-1 = P x+1 by omega,b]⟩

lemma recover (p : Source x) (t : Context c x) :
    ∃ y, Source y ∧ choice y = c ∧ child y = x ∧ x ≤ 2*y+2 := by
  have f (u : ℕ) (a : k u = false) (b : k (u+1) = false) :
      ∃ y, Source y ∧ P y = u := by
    obtain ⟨i,e,g⟩ := EndsTest.parent (a.trans b.symm)
    exact ⟨i,⟨by rw [← k_P,e,a],g⟩,e⟩
  cases c
  · obtain ⟨l,a,b⟩ := (show 2 ≤ x ∧ k (x-2) = false ∧ k (x-1) = false from t)
    obtain ⟨y,g,e⟩ := f (x-2) a (by rw [show x-2+1 = x-1 by omega,b])
    have h : choice y = false := by
      have w := p.1
      rw [show x = P y+2 by omega,Nat.bodd_add] at w
      simpa [choice,show Nat.bodd 2 = false by decide] using w
    have := PR.P_le_two y
    exact ⟨y,g,h,by rw [child,h]; simp; omega,by omega⟩
  · obtain ⟨a,b⟩ := (show k (x+1) = false ∧ k (x+2) = false from t)
    obtain ⟨y,g,e⟩ := f (x+1) a b
    have h : choice y = true := by rw [choice,e,Nat.bodd_succ,p.1]; rfl
    have := PR.P_le_two y
    exact ⟨y,g,h,by rw [child,h]; simp [left,e],by omega⟩

def Admission (c : Bool) (s : Codes) := ∀ n N, ∃ x ≥ N, Source x ∧ Context c x ∧ Agree n s (seq x)

theorem admits : Admission c s ↔ Limit (put c s) := by
  constructor
  · intro h n N
    obtain ⟨x,l,p,t,g⟩ := h n (2*N+2)
    obtain ⟨y,r,u,v,w⟩ := recover p t
    refine ⟨y,by omega,r,?_⟩
    intro i b
    cases i with
    | zero => exact u.symm
    | succ i => rw [seqStep,v]; exact g i (by omega)
  intro t n N
  obtain ⟨y,l,p,g⟩ := t (n+1) (N+3)
  have u : c = choice y := g 0 (by omega)
  have := childGrow (show 3 ≤ y by omega)
  refine ⟨child y,by omega,childSource p,by rw [u]; exact context p,?_⟩
  intro i v
  rw [← seqStep]
  exact g (i+1) (by omega)

#print axioms admits
end Kol.OddChoice
