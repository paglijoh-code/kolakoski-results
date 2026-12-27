import HitExit
import NearRoute

namespace Kol.HitPaths
open Kol.Ages Kol.Strips Kol.ReturnGaps Kol.Seeds
variable {a b c d e x y z h n : ℕ}


lemma border (l : 1 ≤ e) (t : e.bodd = false) : Turn (P e) false :=
  ⟨by rw [SQ.k_pred_P l,t],by rw [k_P,t]⟩

lemma one (l : 6 < e) (t : k e = true) (u : Bf [false] (phs (h+1) e) = phs (h+1) 5) :
    phs (h+1) e = phs (h+1) 4 ∧ e.bodd = false ∧ phs h (left e) = phs h 5 ∧
    seg (left e) (left e+3) = [true,false,false] := by
  have g := step (h+1) 4
  rw [show k 4 = false by decide] at g
  have p := OM.Bf_injective _ (u.trans g.symm)
  have b := truncBits (by omega : 1 ≤ h+1) p
  have f : e.bodd = false := Near.first b
  refine ⟨p,f,(Near.low.bits _ _ (by omega) (by decide) b h).mp p,?_⟩
  have q := le_P e
  rw [seg_cons (by omega),seg_cons (by omega),seg_single,
    show left e+1 = P e by unfold left; omega,
    k_P,k_P_succ t,show left e = P e-1 by rfl,SQ.k_pred_P (by omega),f]
  rfl

lemma two (t : k e = false) (u : Bf [true] (phs (h+1) e) = phs (h+1) 5) :
    e.bodd = false ∧ phs h (right e) = phs h 6 ∧ Turn (right e) true := by
  rw [phs_succ,phs_succ h 5,Bf,List.cons.injEq] at u
  have f : e.bodd = false := by
    have a := u.1
    revert a
    cases e.bodd <;> decide
  have g := u.2
  rw [f] at g
  change Bf ([false] ++ [false]) (phs h (P e)) = phs h 7 at g
  rw [Bf_append,← show k (P e) = false by rw [k_P,f],step] at g
  have a := step h 6
  rw [show k 6 = k (P e) by rw [k_P,f]; decide] at a
  have d : P (e+1) = P e+1 := by rw [P_succ,t]; rfl
  refine ⟨f,OM.Bf_injective _ (g.trans a.symm),?_,?_⟩
  · unfold right; rw [Nat.add_sub_cancel,k_P,f]; rfl
  · unfold right; rw [← d,k_P,Nat.bodd_succ,f]; rfl

lemma three (l : 6 < e) (u : phs (h+1) e = Bf [false] (phs (h+1) 5)) :
    e.bodd = false ∧ phs h (P e) = phs h 8 ∧ Turn (P e) false := by
  rw [phs_succ,phs_succ h 5,Bf,List.cons.injEq] at u
  have f : e.bodd = false := u.1
  exact ⟨f,u.2.trans (step h 7),border (by omega) f⟩

lemma four (l : 6 < e) (t : k (e-1) = false)
    (u : phs (h+1) e = Bf [true] (phs (h+1) 5)) :
    phs (h+1) e = phs (h+1) 6 ∧ e.bodd = false ∧ phs h (left e) = phs h 8 ∧ Turn (left e) true := by
  have p := u.trans (step (h+1) 5)
  have b := truncBits (by omega : 1 ≤ h+1) p
  have f : e.bodd = false := Near.first b
  have g : left e = P (e-1) := by
    have z := P_succ (e-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ e),t,show val false = 1 by decide] at z
    unfold left; omega
  have o : (e-1).bodd = true := by
    have z := Nat.bodd_succ (e-1)
    rw [Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ e),f] at z
    revert z; cases (e-1).bodd <;> decide
  refine ⟨p,f,(Near.low.bits _ _ (by omega) (by decide) b h).mp p,?_,?_⟩
  · rw [g,SQ.k_pred_P (by omega),o]
  · rw [g,k_P,o]

#print axioms one
#print axioms two
#print axioms three
#print axioms four
end Kol.HitPaths
