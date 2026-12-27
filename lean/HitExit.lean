import HitClose

namespace Kol.HitPaths
open Kol.Ages Kol.Strips Kol.ReturnGaps Kol.Seeds
variable {a b c d e x y z h n : ℕ}

def Fail (h : ℕ) := ∀ x > 5, phs h x = phs h 5 → phs (h+1) x ≠ phs (h+1) 5
def flipEnd (w : Word) (f : Bool) := child (!f) w

lemma step (n x : ℕ) : Bf [k x] (phs n x) = phs n (x+1) := by
  rw [← seg_single,Bf_seg _ (by omega)]

lemma oppositeBit (p : Split x y h) :
    phs (h+1) y = flipEnd (phs h x) (P^[h] x).bodd := by
  obtain ⟨e,r⟩ := p
  rw [snoc,snoc,e] at r
  rw [snoc,e]
  have ne : (P^[h] y).bodd ≠ (P^[h] x).bodd := by intro t; rw [t] at r; contradiction
  unfold flipEnd
  congr 1
  revert ne
  cases (P^[h] y).bodd <;> cases (P^[h] x).bodd <;> decide

lemma splitCancel (s : Split x y h) (t : Split x z h) :
    phs (h+1) y = phs (h+1) z := (oppositeBit s).trans (oppositeBit t).symm

lemma escape (f : Fail h) (l : 5 < x) (r : 5 < y) (p : Split x y h) :
    phs h x ≠ phs h 5 := by
  intro e
  exact f y r (p.1.symm.trans e) (splitCancel p ⟨e,f _ l e⟩)

lemma cancelStep (s : Split x y h) (p : Split (x+1) z h) :
    Bf [k x] (phs (h+1) y) = phs (h+1) z := by
  rw [oppositeBit s,oppositeBit p]
  have g := step (h+1) x
  rw [snoc,snoc,child,child,Bf_snoc,step] at g
  have eq := (List.cons.inj (List.append_cancel_left g)).1
  unfold flipEnd child
  rw [Bf_snoc,step,← eq]
  simp

lemma exitRight (f : Fail h) (l : 6 < b) (r : 6 < e) (p : Split b e h)
    (hit : phs h (b+1) = phs h 5) :
    k b ≠ k e ∧ Bf [k b] (phs (h+1) e) = phs (h+1) 5 := by
  have u := cancelStep p (show Split (b+1) 5 h from ⟨hit,f _ (by omega) hit⟩)
  refine ⟨fun t => ?_,u⟩
  rw [t,step] at u
  exact f _ (by omega) (truncBits (by omega) u) u

lemma exitLeft (f : Fail h) (l : 5 < b) (r : 5 < e) (p : Split (b+1) (e+1) h)
    (hit : phs h b = phs h 5) :
    k b ≠ k e ∧ phs (h+1) (e+1) = Bf [k b] (phs (h+1) 5) := by
  have u := (cancelStep (show Split b 5 h from ⟨hit,f _ l hit⟩) p).symm
  refine ⟨fun t => ?_,u⟩
  rw [t,← step] at u
  have g := OM.Bf_injective _ u
  exact f _ r (truncBits (by omega) g) g

#print axioms exitRight
#print axioms exitLeft
end Kol.HitPaths
