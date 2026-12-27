import EndEarly

namespace Kol.HitPaths
open Kol.Ages Kol.Strips Kol.ReturnGaps Kol.Seeds
variable {a b c d e x y z h n : ℕ}

def Turn (x : ℕ) (c : Bool) := k (x-1) = (!c) ∧ k x = c

lemma small (l : x < y) (s : y ≤ x+5) (p : phs 4 x = phs 4 5)
    (q : phs 4 y = phs 4 5) (t : k x = k (y-1)) : False := by
  have f := Bf_seg 4 l.le
  rw [p,q] at f
  have d := truncBits (by decide : 1 ≤ 4) (p.trans q.symm)
  rw [phs_succ,phs_succ] at d
  have u := (List.cons.inj d).1
  have r := Nat.mod_two_of_bodd x
  have g := Nat.mod_two_of_bodd y
  rw [u] at r
  rcases (show y = x+2 ∨ y = x+4 by omega) with rfl|rfl
  · rw [show x+2-1 = x+1 by omega] at t
    rw [seg_snoc (by omega),seg_single,t] at f
    exact (show ∀ a : Bool, Bf [a,a] (phs 4 5) ≠ phs 4 5 by decide) _ f
  · rw [show x+4-1 = x+3 by omega] at t
    have no := FC.no3 x
    rw [seg_snoc (by omega),seg_snoc (by omega),seg_snoc (by omega),seg_single,← t] at f
    exact (show ∀ a b c : Bool, (a = b → c ≠ b) →
      Bf [a,b,c,a] (phs 4 5) ≠ phs 4 5 by decide) _ _ _ no f

theorem opposite {c : Bool} (p : phs 4 x = phs 4 5) (q : phs 4 y = phs 4 5)
    (t : Turn x c) (u : Turn y (!c)) : x+4 < y ∨ y+4 < x := by
  by_contra! bad
  rcases lt_trichotomy x y with l|rfl|l
  · exact small l (by omega) p q (by rw [t.2,u.1,Bool.not_not])
  · have := t.2.symm.trans u.2; cases c <;> contradiction
  · exact small l (by omega) q p (u.2.trans t.1.symm)

lemma threeSteps (l : y ≤ x+3) : P y ≤ P x+5 := by
  apply (P_mono l).trans
  rw [P_succ,P_succ,P_succ]
  have no := FC.no3 x
  revert no
  cases k x <;> cases k (x+1) <;> cases k (x+2) <;> simp [val]

theorem nearThree (p : Turn (P z) false) (t : phs 4 (P z) = phs 4 5)
    (l : x ≤ z+3) (r : z ≤ x+3) : phs 5 x ≠ phs 5 3 := by
  intro eq
  rw [phs_succ 4 x,phs_succ 4 3,List.cons.injEq] at eq
  have odd : x.bodd = true := eq.1
  have pos : 1 ≤ x := by
    by_contra! u
    rw [show x = 0 by omega] at odd
    contradiction
  have turn : Turn (P x) true := ⟨by rw [SQ.k_pred_P pos,odd],by rw [k_P,odd]⟩
  have q : phs 4 (P x) = phs 4 5 := eq.2
  rcases lt_trichotomy (P x) (P z) with g|g|g
  · exact small g (threeSteps r) q t (turn.2.trans p.1.symm)
  · have e := turn.2
    rw [g,p.2] at e
    contradiction
  exact small g (threeSteps l) t q (p.2.trans turn.1.symm)

#print axioms opposite
#print axioms nearThree
end Kol.HitPaths
