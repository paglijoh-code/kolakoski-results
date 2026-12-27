import ColAvoid

namespace Kol.Columns.Balance
open Kol.DB

def rounds : List ℕ := [1,1,1,1,1,2,3,2,3,4,4,5,7,8,11,13,20,32,75,87,2]

def finalGraph (rs : List ℕ) (G : Edges) := rs.foldl (fun g r => liftTrim r g) G

def budget (rs : List ℕ) := rs.foldr (fun r n => T (n+2*r)) 0

theorem budget_ok (rs : List ℕ) (G : Edges) (empty : ∀ s a, ¬ finalGraph rs G s a) :
    bounded G (budget rs) := by
  induction rs generalizing G with
  | nil =>
    intro w s _ h
    cases w with
    | nil => exact le_rfl
    | cons a w => exact False.elim (empty s a h.1)
  | cons r rs ih => exact b3 (G := G) (r := r) (n := budget rs) (ih (liftTrim r G) empty)

def back (m : ℕ) := T m + 2

lemma restore (k m : ℕ) {w : Word} (hw : Smooth w) (h : (inner^[k] w).length ≤ m) :
    w.length ≤ back^[k] m := by
  induction k generalizing w with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply] at h
    rw [Function.iterate_succ_apply']
    exact (boundInner hw).trans (Nat.add_le_add_right (monoT (ih (innerSmooth hw) h)) 2)

lemma printed : back^[12] (budget rounds + 2) = 256869294 := by decide +kernel

/-- Both boundary cuts are available for the shortened derivative, giving a
slightly better estimate than the printed argument using interior cuts. -/
lemma endpoints : back^[12] (budget rounds) = 256868926 := by decide +kernel

def noEdges := ∀ s a, ¬ finalGraph rounds base s a

lemma boundOfAvoid (n : ℕ) (rs : List ℕ) (empty : ∀ s a, ¬ finalGraph rs (edgesAt n) s a)
    {w : Word} (hw : Smooth w) (no : ¬ seedWord n <:+: w) :
    w.length ≤ back^[n] (budget rs) := by
  obtain ⟨s,p⟩ := avoid n hw no
  exact restore n (budget rs) hw (budget_ok rs (edgesAt n) empty (inner_iter hw n) p)

theorem supply_of_empty (empty : noEdges) : Supply12 := by
  intro w hw len
  by_contra no
  have lim := boundOfAvoid 12 rounds empty hw no
  rw [endpoints] at lim
  omega

#print axioms printed
#print axioms supply_of_empty
end Kol.Columns.Balance
