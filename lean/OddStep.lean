import EndEarly

namespace Kol.OddChoice
open Kol.EndsTest Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Ages
variable {x y z n i q N a b : ℕ}

-- The argument is the cut before the odd site. True means the left neighbour.
def Source (x : ℕ) := x.bodd = false ∧ k x = true
def choice (x : ℕ) := (P x).bodd
def child (x : ℕ) := if choice x then left x else P x+2
def seq (x i : ℕ) := choice (child^[i] x)
def Allowed (x : ℕ) := 8 ≤ x ∧ x ≠ 10 ∧ Source x

lemma Source.pos (p : Source x) : 2 ≤ x := by
  by_contra! h
  interval_cases x <;> revert p <;> unfold Source <;> decide

lemma shape (p : Source x) :
    k (left x) = true ∧ k (P x) = false ∧ k (P x+1) = false ∧ k (P x+2) = true := by
  obtain ⟨_,h⟩ := run p.2
  rw [show left x = P x-1 from rfl,SQ.k_pred_P (by have := p.pos; omega),
    k_P,k_P_succ p.2,← h,k_P,Nat.bodd_succ,p.1]
  decide

lemma childSource (p : Source x) : Source (child x) := by
  obtain ⟨a,_,_,b⟩ := shape p
  have h := p.pos
  have t := le_P x
  have e := Nat.bodd_succ (P x-1)
  rw [Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ P x)] at e
  unfold child choice
  split
  next w =>
    refine ⟨?_,a⟩
    unfold left
    rw [w] at e
    revert e; cases (P x-1).bodd <;> decide
  next w =>
    exact ⟨by rw [Nat.bodd_add,Bool.eq_false_iff.mpr w]; decide,b⟩

lemma childGrow (l : 3 ≤ x) : x+1 ≤ child x := by
  have := left_grows l
  have := le_P x
  unfold child
  split <;> omega

lemma allowedChild (p : Allowed x) : Allowed (child x) := by
  obtain ⟨l,h,s⟩ := p
  have u := childGrow (show 3 ≤ x by omega)
  refine ⟨by omega,?_,childSource s⟩
  by_cases e : x ≤ 9
  · interval_cases x <;> decide
  omega

lemma orbit (n : ℕ) : Allowed (child^[n] 8) ∧ 8+n ≤ child^[n] 8 := by
  induction n with
  | zero => exact ⟨⟨by decide,by decide,by unfold Source; decide⟩,le_rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have l := ih.2
    have := childGrow (show 3 ≤ child^[n] 8 by omega)
    exact ⟨allowedChild ih.1,by omega⟩

#print axioms orbit
end Kol.OddChoice
