import OddTile

namespace Kol.OddChoice
open Kol.EndsTest Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Ages
variable {x y z n i q N a b : ℕ}

open Kol.Seeds Kol.TailTwo

def LongLeft := ∀ N, ∃ n ≥ N, ∃ x, Source x ∧ Agree n (seq x) (seq 2) ∧ seq x n = false

lemma breaks (p : LongLeft) (N : ℕ) :
    ∃ i ≥ N, ∃ x > 2, phs i x = phs i 2 ∧ phs (i+1) x ≠ phs (i+1) 2 := by
  obtain ⟨n,l,x,r,a,t⟩ := p N
  have z : Source 2 := by unfold Source; decide
  have v : x ≠ 2 := by
    intro e
    rw [e,fixed] at t
    contradiction
  have := r.pos
  refine ⟨n+1,by omega,x,by omega,(prefixBits r z n).mp a,?_⟩
  intro g
  have e := (prefixBits r z (n+1)).mpr g n (by omega)
  rw [fixed,t] at e
  contradiction

lemma other (p : LongLeft) (l : 2 ≤ a) (r : a ≤ b) :
    ∃ y ≥ 2, y.bodd = !a.bodd ∧ seg y (y+(b-a)) = seg a b := by
  obtain ⟨i,h,x,g,u,v⟩ := breaks p b
  obtain ⟨d,s,_,f⟩ := grow_copy g u
  have odd := mt f.mpr v
  have := long i
  refine ⟨a+d,by omega,?_,?_⟩
  · rw [Nat.bodd_add] at odd ⊢
    revert odd; cases a.bodd <;> cases d.bodd <;> decide
  rw [show a+d+(b-a) = b+d by omega]
  exact (s.inner l r (by omega)).eq.symm

lemma expandWord (p : LongLeft) {w : Word} (h : Occurs w) (c : Bool) : Occurs (E c w) := by
  obtain ⟨a,l,e⟩ := h
  obtain ⟨y,r,b,t⟩ := other p l (Nat.le_add_right a w.length)
  rw [Nat.add_sub_cancel_left,e] at t
  obtain ⟨z,m,v,u⟩ : ∃ z ≥ 2, z.bodd = c ∧ seg z (z+w.length) = w := by
    by_cases g : a.bodd = c
    · exact ⟨a,l,g,e⟩
    exact ⟨y,r,by rw [b]; revert g; cases a.bodd <;> cases c <;> decide,t⟩
  have g := E_seg (Nat.le_add_right z w.length)
  rw [v,u] at g
  exact ⟨P z,m.trans (le_P z),by rw [g,length_seg,Nat.add_sub_of_le (P_mono (by omega))]⟩

theorem longFull (p : LongLeft) : Universal := by
  have tiles (c : Bool) (t : Word) : Occurs (W c t) := by
    induction t using List.reverseRecOn with
    | nil =>
      cases c
      · exact ⟨3,by decide,by decide⟩
      · exact ⟨2,le_rfl,by decide⟩
    | append_singleton t b ih =>
      rw [W,Wf_snoc]
      exact expandWord p ih b
  intro w hw
  obtain ⟨c,t,A,B,e,_,_⟩ := OM.tile_embedding w hw 0
  obtain ⟨z,_,g⟩ := tiles c t
  obtain ⟨y,_,r⟩ := Dek.occ_infix g (show w <:+: W c t from ⟨A,B,e.symm⟩)
  exact ⟨y,r⟩

theorem isolated (p : ¬ Full) :
    ∃ N, ∀ s, Limit s → Agree N s (seq 2) → s = seq 2 := by
  have t : ¬ LongLeft := fun h => p (fromDekking (longFull h))
  unfold LongLeft at t
  push Not at t
  obtain ⟨N,r⟩ := t
  refine ⟨N,?_⟩
  intro s h a
  funext i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases u : i < N
    · exact a i u
    obtain ⟨x,_,l,g⟩ := h (i+1) 0
    have z := r i (by omega) x l (fun j v => (g j (by omega)).symm.trans (ih j v))
    rw [g i (by omega),fixed]
    cases e : seq x i
    · exact (z e).elim
    · rfl

#print axioms longFull
#print axioms isolated
end Kol.OddChoice
