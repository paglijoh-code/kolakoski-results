import SeedCheck
import ReturnPads

/-! Crossing and both orientations of the padded interval. -/
namespace Kol.Seeds
open Kol.Dek Kol.ReturnGaps Kol.ReturnPads

def flip (w : Word) := w.map Bool.not

theorem mirror (n : ℕ) (c : Bool) (w : Word) :
    cr n c (flip w) = flip (back n c w) := by
  induction n generalizing c w with
  | zero => rfl
  | succ n ih =>
    cases w with
    | nil => rfl
    | cons b u =>
      have cons (x : Bool) (v : Word) : flip (x::v) = (!x)::flip v := rfl
      cases c <;> simp only [cons, cr_cons_false, cr_cons_true, back, ih, Bool.false_eq_true,
        ite_false, ite_true]

lemma reflect_step {n x y : ℕ} (same : k x = k y) :
    phs n (y+1) = flip (phs n x) ↔ phs n y = flip (phs n (x+1)) := by
  rw [← cr_phs, ← cr_phs, same]
  constructor
  · intro h
    apply cr_injective n (k y)
    rw [mirror, undo, h]
  · intro h
    rw [h,mirror,undo]

variable {a b u v n : ℕ}

lemma padded_word (ha : 1 ≤ a) (ab : a ≤ b) :
    seg (left a) (right b) = [!a.bodd] ++ E a.bodd (seg a b) ++ [b.bodd] := by
  have pa := ha.trans (le_P a)
  have pm := P_mono ab
  unfold left right
  rw [E_seg ab, ← SQ.k_pred_P ha, ← k_P b, ← seg_single, ← seg_single,
    Nat.sub_add_cancel pa, seg_append (by omega) pm, seg_append (by omega) (by omega)]

def orient (s : Bool) (w : Word) := if s then w.reverse else w

structure Match (s : Bool) (n a b u v : ℕ) : Prop where
  word : seg u v = orient s (seg a b)
  hist : (if s then phs n v else phs n u) = if s then flip (phs n a) else phs n a

lemma Match.pad {s : Bool} (h : Match s (n+1) a b u v)
    (ha : 1 ≤ a) (ab : a ≤ b) (hu : 1 ≤ u) (uv : u ≤ v) :
    Match s n (left a) (right b) (left u) (right v) := by
  obtain ⟨w,e⟩ := h
  have len := congrArg List.length w
  have parity (x y : ℕ) (le : x ≤ y) : y.bodd = (x.bodd ^^ (y-x).bodd) := by
    rw [← Nat.bodd_add, Nat.add_sub_of_le le]
  have pa := ha.trans (le_P a)
  have pu := hu.trans (le_P u)
  cases s
  · simp only [orient, Bool.false_eq_true, ite_false, length_seg] at w len
    simp only [Bool.false_eq_true, ite_false, phs_succ, List.cons.injEq] at e
    have bv : v.bodd = b.bodd := by rw [parity u v uv, parity a b ab, e.1, len]
    constructor
    · rw [padded_word hu uv, padded_word ha ab,w,e.1,bv]; rfl
    · change phs n (P u - 1) = phs n (P a - 1)
      apply (phs_step_iff (show k (P u-1) = k (P a-1) by
        rw [SQ.k_pred_P hu,SQ.k_pred_P ha,e.1])).mp
      rw [Nat.sub_add_cancel pa,Nat.sub_add_cancel pu,e.2]
  · simp only [orient, ite_true, List.length_reverse, length_seg] at w len
    change phs (n+1) v = flip (phs (n+1) a) at e
    simp only [phs_succ,flip,List.map_cons,List.cons.injEq] at e
    have ua : u.bodd = (a.bodd ^^ !(seg a b).length.bodd) ∧ (!u.bodd) = b.bodd := by
      have hv := e.1
      rw [parity u v uv,len] at hv
      rw [length_seg,parity a b ab]
      revert hv
      cases u.bodd <;> cases a.bodd <;> cases (b-a).bodd <;> decide
    constructor
    · rw [padded_word hu uv,padded_word ha ab,w,ua.2,ua.1,e.1]
      simp [orient,E_reverse]
    · change phs n (P v+1) = flip (phs n (P a-1))
      apply (reflect_step (show k (P a-1) = k (P v) by rw [SQ.k_pred_P ha,k_P,e.1])).mpr
      rw [Nat.sub_add_cancel pa]
      exact e.2

#print axioms mirror
#print axioms Match.pad
end Kol.Seeds
