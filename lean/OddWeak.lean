import OddCorrespond

namespace Kol.OddChoice
open Kol.EndsTest Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Ages
variable {x y z n i q N a b : ℕ}

def Weak (x : ℕ) := ¬ Strong x (x+1)
def Gap (a b : ℕ) := a < b ∧ ∀ i, a ≤ i → i < b → Weak i
def Protected (N : ℕ) := ∀ x ≥ N, Source x → Strong x (x+1)

lemma avoids (p : Protected N) (l : N ≤ x) (w : Weak x) (t : k x = true) :
    x.bodd = true := by
  cases e : x.bodd
  · exact (w (p x l ⟨e,t⟩)).elim
  · rfl

lemma noTwo (p : Protected N) (l : N ≤ x) (w : Weak x) (v : Weak (x+1))
    (t : k x = true) (u : k (x+1) = true) : False := by
  have h := avoids p (by omega) v u
  rw [Nat.bodd_succ,avoids p l w t] at h
  contradiction

lemma bounded (p : Protected N) (l : N ≤ a) (g : Gap a b) : b ≤ a+5 := by
  obtain ⟨y,u,v,t⟩ := everySix a
  by_contra! h
  exact (g.2 _ u (by omega)) (p y (by omega) t)

lemma weakParent (w : Weak x) (l : 1 ≤ i) (s : left i ≤ x) (t : x < right (i+1)) :
    Weak i := fun r => w ((r.pad l (by omega)).sub s (by omega) t)

structure Parent (x y a b : ℕ) : Prop where
  gap : Gap a b
  lo : P a < x
  hi : y < P b
  first : x ≤ P (a+1)
  last : P (b-1) ≤ y

lemma parentGap (l : P (N+1) < x) (g : Gap x y) : ∃ a ≥ N+1, ∃ b, Parent x y a b := by
  let a := BDK.J (x-1)
  let b := BDK.J y+1
  have h : P a ≤ x-1 ∧ x-1 < P (a+1) := BDK.J_spec _
  have r : P (b-1) ≤ y ∧ y < P b := BDK.J_spec y
  have u : N+1 ≤ a := BDK.le_J (by omega)
  have v := g.1
  have z : a < b := RO.P_lt_iff.mp (by omega)
  refine ⟨a,u,b,⟨⟨z,?_⟩,by omega,r.2,by omega,r.1⟩⟩
  intro i s t
  have low := P_mono (show a+1 ≤ i+1 by omega)
  have high := P_mono (show i ≤ b-1 by omega)
  have inc := P_mono (show i ≤ i+1 by omega)
  let j := max x (left i)
  have q : x ≤ j := le_max_left _ _
  have e : j < y := by unfold j left; omega
  exact weakParent (g.2 j q e) (by omega) (le_max_right _ _) (by unfold j left right; omega)

#print axioms parentGap
end Kol.OddChoice
