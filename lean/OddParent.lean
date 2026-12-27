import OddWeak

namespace Kol.OddChoice
open Kol.EndsTest Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Ages
variable {x y z n i q N a b : ℕ}

lemma insideOne (p : Protected N) (l : N ≤ a) (g : Gap x y) (h : Parent x y a b)
    (u : a < i) (v : i+1 < b) : k i = false := by
  apply Bool.eq_false_iff.mpr
  intro e
  have t := avoids p (by omega) (h.gap.2 i u.le (by omega)) e
  have r := h.first.trans (P_mono (show a+1 ≤ i by omega))
  have s := (P_mono (show i+1 ≤ b-1 by omega)).trans h.last
  rw [(run e).2] at s
  have z := le_P i
  exact noTwo p (by omega) (g.2 _ r (by omega)) (g.2 _ (by omega) (by omega))
    ((k_P i).trans t) ((k_P_succ e).trans t)

lemma singleSpan (l : a ≤ b) (s : ∀ i, a ≤ i → i < b → k i = false) :
    P b = P a+(b-a) := by
  induction b,l using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    rw [P_succ,s _ h (by omega),show val false = 1 by decide,ih (fun _ l r => s _ l (by omega))]
    omega

theorem persists (p : Protected N) (l : N ≤ a) (g : Gap x y) (h : Parent x y a b)
    (w : b-a ≤ y-x) : b = a+3 ∧ a.bodd = true ∧ x = right a ∧ y = x+3 := by
  have u := h.lo
  have v := h.hi
  have t := h.gap.1
  have r := g.1
  have bound : a+2 ≤ b := by
    by_contra! e
    have := BDK.P_step a
    rw [show b = a+1 by omega] at v
    omega
  have inner {j : ℕ} := insideOne (i := j) p l g h
  have eq := singleSpan (show a+1 ≤ b-1 by omega) (fun i f e => inner (j := i) (by omega) (by omega))
  have f : P (a+1) = P a + val (k a) := P_succ _
  have z := P_succ (b-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ b)] at z
  have small (i : ℕ) : val (k i) ≤ 2 := by cases k i <;> decide
  have l1 := small a
  have r1 := small (b-1)
  have two (i : ℕ) (c : 2 ≤ val (k i)) : k i = true := by
    cases e : k i
    · rw [e,show val false = 1 by decide] at c; omega
    · rfl
  have o := avoids p l (h.gap.2 a le_rfl t) (two a (by omega))
  have d := avoids p (by omega) (h.gap.2 (b-1) (by omega) (by omega)) (two (b-1) (by omega))
  have top : b ≤ a+4 := by
    by_contra! e
    exact FC.no3 (a+1) ((inner (j := a+1) (by omega) (by omega)).trans (inner (j := a+2) (by omega) (by omega)).symm)
      ((inner (j := a+3) (by omega) (by omega)).trans (inner (j := a+2) (by omega) (by omega)).symm)
  have k1 := Nat.mod_two_of_bodd a
  have k2 := Nat.mod_two_of_bodd (b-1)
  rw [o] at k1
  rw [d] at k2
  unfold right
  exact ⟨by omega,o,by omega,by omega⟩

#print axioms persists
end Kol.OddChoice
