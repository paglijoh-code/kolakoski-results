import BridgeJoint
import BreakTwo

/-! Close ages. Pull back and lift ordinary copies with their actual displacements. -/
namespace Kol.Ages
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds

variable {a b d e x n m : ℕ}

lemma one (ha : 2 ≤ a) (ab : a ≤ b) (s : Shift (n+1) a b d) :
    ∃ e, Shift n (left a) (right b) e ∧ left a+e = left (a+d) ∧
      right b+e = right (b+d) ∧ ∀ x, a ≤ x → x ≤ b → left x+e = left (x+d) := by
  have q : Match false (n+1) a b (a+d) (b+d) := ⟨s.eq.symm,s.bits.symm⟩
  have p := q.pad (by omega) ab (by omega) (by omega)
  let e := P (a+d) - P a
  have lt := RO.P_lt_iff.mpr (Nat.lt_add_of_pos_right s.pos : a < a+d)
  have eq (x : ℕ) (l : a ≤ x) (r : x ≤ b) : P x + e = P (x+d) := by
    have t := P_eq_add l
    have z := P_eq_add (show a+d ≤ x+d by omega)
    rw [← (s.inner le_rfl l r).eq] at z
    unfold e; omega
  have h (x : ℕ) (l : a ≤ x) (r : x ≤ b) : left x+e = left (x+d) := by
    have := eq x l r
    have := le_P x
    unfold left; omega
  have g : right b+e = right (b+d) := by unfold right; have := eq b ab le_rfl; omega
  refine ⟨e,⟨by unfold e; omega,?_,?_⟩,h a le_rfl ab,g,h⟩
  · rw [h a le_rfl ab,g]; exact p.word.symm
  · rw [h a le_rfl ab]; exact p.hist.symm

lemma lift (ha : 3 ≤ a) (ab : a ≤ b) (s : Shift (m+n) a b d) :
    ∃ e, Shift m (left^[n] a) (right^[n] b) e ∧ right^[n] b+e = right^[n] (b+d) ∧
      ∀ x, a ≤ x → x ≤ b → left^[n] x+e = left^[n] (x+d) := by
  induction n generalizing m with
  | zero => exact ⟨d,s,rfl,fun _ _ _ => rfl⟩
  | succ n ih =>
    rw [show m+n.succ = m+1+n by omega] at s
    obtain ⟨u,q,r,l⟩ := ih s
    obtain ⟨v,t,_,g,h⟩ := one (by have := grows ha n; omega) (iter_order ab n) q
    simp only [Function.iterate_succ_apply']
    refine ⟨v,t,by rw [g,r],fun x ax xb => ?_⟩
    rw [h _ (lm.iterate n ax) (iter_order xb n),l x ax xb]

lemma pull (ha : 3 ≤ a) (ab : a ≤ b) (s : Shift m (left^[n] a) (right^[n] b) d) :
    ∃ e, Shift (m+n) a b e ∧ left^[n] a+d = left^[n] (a+e) ∧
      right^[n] b+d = right^[n] (b+e) := by
  induction n generalizing m d with
  | zero => exact ⟨d,s,rfl,rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at s
    have gr := grows ha n
    have pl := le_P (left^[n] a)
    obtain ⟨u,p,l,r⟩ := decode s (by omega) (iter_order ab n)
      (Nat.sub_lt (by omega) (by decide)) (Nat.lt_succ_self _)
    obtain ⟨v,q,a1,b1⟩ := ih p
    rw [show m+n.succ = m+1+n by omega]
    refine ⟨v,q,?_,?_⟩
    · rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← a1]
      change P _ - 1 + d = P _ - 1
      omega
    · rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← b1]
      change P _ + 1 + d = P _ + 1
      omega

lemma ends (ha : 3 ≤ a) (ab : a ≤ b) (s : Shift n a b d) :
    (k (left^[n] a-1) = k (left^[n] (a+d)-1) ↔ k (a-1) = k (a+d-1)) ∧
    (k (right^[n] b) = k (right^[n] (b+d)) ↔ k b = k (b+d)) := by
  induction n generalizing a b d with
  | zero => exact ⟨Iff.rfl,Iff.rfl⟩
  | succ n ih =>
    obtain ⟨u,p,l,r,_⟩ := one (by omega) ab s
    have la := left_grows ha
    have t := ih (by omega) (show left a ≤ right b from iter_order ab 1) p
    rw [l,r] at t
    simp only [Function.iterate_succ_apply]
    rw [t.1,t.2]
    have f := p.letter (x := left a) le_rfl (by
      unfold left right; have := P_mono ab; omega)
    rw [l] at f
    have g := p.letter (x := P b) (by unfold left; have := P_mono ab; omega) (by unfold right; omega)
    have q : P b + u = P (b+d) := by unfold right at r; omega
    rw [q] at g
    unfold left at *
    unfold right
    rw [Bool.eq_iff_iff (a := k (a-1)) (b := k (a+d-1)),prev_double a (by omega),
      prev_double (a+d) (by omega),Bool.eq_iff_iff (a := k b) (b := k (b+d)),
      SQ.run_len,SQ.run_len,← f,← g]
    have aux : ∀ x y z : Bool, (x=y ↔ (x=z ↔ y=z)) := by decide
    exact ⟨aux _ _ _,aux _ _ _⟩

#print axioms lift
#print axioms pull
#print axioms ends
end Kol.Ages
