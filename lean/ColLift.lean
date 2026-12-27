import ColRounds

namespace Kol.Columns.Balance
open Kol.DB

def lift (G : Edges) : Edges
  | [], _ => False
  | b::s, a => G s b ∧ (a = true → G (Bf [b] s) b)

lemma segment {G : Edges} {u w v s : Word} (h : route G (u ++ w ++ v) s) :
    ∃ t, route G w t := by
  induction u generalizing s with
  | nil =>
    refine ⟨s,?_⟩
    induction w generalizing s with
    | nil => trivial
    | cons b w ih => exact ⟨h.1,ih h.2⟩
  | cons a u ih => exact ih h.2

lemma elevate {G : Edges} {s w : Word} {b : Bool} (h : route G (E b w) s) :
    route (lift G) w (b::s) := by
  induction w generalizing b s with
  | nil => trivial
  | cons a w ih =>
    rw [route,crossOne]
    cases a with
    | false =>
      change route G (b::E (!b) w) s at h
      exact ⟨⟨h.1,by simp⟩,ih h.2⟩
    | true =>
      change route G (b::b::E (!b) w) s at h
      exact ⟨⟨h.1,fun _ => h.2.1⟩,ih h.2.2⟩

def liftTrim (r : ℕ) (G : Edges) := trim^[r] (lift G)

theorem b3 {G : Edges} {n r : ℕ} (h : bounded (liftTrim r G) n) :
    bounded G (T (n + 2*r)) := by
  intro w s hw p
  obtain ⟨l,v,b,_,_,e⟩ := Finite.peel hw
  have q : route G (l ++ E b (Dw w) ++ v) s := by rw [← e]; exact p
  obtain ⟨t,ht⟩ := segment q
  exact (boundD hw).trans (monoT (roundsLoss h (Kol.Dek.smooth_Dw hw) (elevate ht)))

#print axioms b3
end Kol.Columns.Balance
