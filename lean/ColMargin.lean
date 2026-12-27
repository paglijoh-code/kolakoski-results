import ColDensity

namespace Kol.Columns

/-- Both ends retain three letters, even after spending one on the next step. -/
structure Inside (a h u v : ℕ) : Prop where
  lo : P^[h] a + 3 ≤ u
  le : u ≤ v
  hi : v + 3 ≤ P^[h] (a+D)

variable {a h u v x y : ℕ}

lemma Inside.sub (s : Inside a h u v) (l : u ≤ x) (m : x ≤ y) (r : y ≤ v) :
    Inside a h x y := ⟨s.lo.trans l,m,(Nat.add_le_add_right r 3).trans s.hi⟩

lemma fourMore (l : x+3 ≤ y) : P x+4 ≤ P y := by
  have := Ages.expand (show x ≤ y by omega)
  omega

lemma Inside.pad (s : Inside a h u v) : Inside a (h+1) (P u-1) (P v+1) := by
  have l := fourMore s.lo
  have r := fourMore s.hi
  have m := P_mono s.le
  constructor
  · rw [Function.iterate_succ_apply']; omega
  · omega
  · rw [Function.iterate_succ_apply']; omega

lemma Inside.image (s : Inside a h u v) : Inside a (h+1) (P u) (P v) :=
  s.pad.sub (by omega) (P_mono s.le) (by omega)

def Reach (a h d : ℕ) (t : Word) :=
  ∃ j ≤ d, ∃ z, Inside a (h+j) z z ∧ phs t.length z = t

lemma Reach.later {d : ℕ} {t : Word} (r : Reach a (h+1) d t) : Reach a h (d+1) t := by
  obtain ⟨j,l,z,i,p⟩ := r
  exact ⟨1+j,by omega,z,by rwa [← Nat.add_assoc],p⟩

lemma Reach.more {d : ℕ} {t : Word} (r : Reach a h d t) : Reach a h (d+1) t := by
  obtain ⟨j,l,z,i,p⟩ := r
  exact ⟨j,by omega,z,i,p⟩

/-- Complement of survival. The prefix option is stopping before the full depth. -/
def can (t : Word) : ℕ → Word → Bool
  | 0, w => w == t
  | _+1, [] => false
  | d+1, b::w =>
      can t d ((b::w).take (t.length+d)) || can t d w ||
        can t d (Bf [b] w) || can t d (Binvf [!b] w)

lemma backStep (n : ℕ) (hx : 1 ≤ x) :
    Binvf [!x.bodd] (phs n (P x)) = phs n (P x-1) := by
  have f := HitPaths.step n (P x-1)
  rw [SQ.k_pred_P hx,Nat.sub_add_cancel (hx.trans (le_P x))] at f
  rw [← f,Binvf_Bf]

lemma can_real (t : Word) (d : ℕ) (s : Inside a h x x)
    (p : can t d (phs (t.length+d) x) = true) : Reach a h d t := by
  induction d generalizing h x with
  | zero =>
    simp [can] at p
    exact ⟨0,le_rfl,x,s,p⟩
  | succ d ih =>
    rw [← Nat.add_assoc,phs_succ,can,← phs_succ,take_phs (Nat.le_succ _)] at p
    have hx : 1 ≤ x := by have := s.lo; omega
    rw [backStep _ hx,← k_P x,HitPaths.step] at p
    simp only [Bool.or_eq_true] at p
    rcases p with ((q|q)|q)|q
    · exact (ih s q).more
    · exact (ih s.image q).later
    · exact (ih (s.pad.sub (by omega) le_rfl le_rfl) q).later
    · exact (ih (s.pad.sub le_rfl le_rfl (by omega)) q).later

#print axioms can_real
end Kol.Columns
