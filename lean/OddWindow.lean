import OddOpen

namespace Kol.OddChoice
open Kol.EndsTest Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Ages
variable {x y z n i q N a b : ℕ}

open Kol.Seeds
variable {s t : Codes}

def windows (s : Codes) (n : ℕ) :=
  ∀ i, ∃ t, Limit t ∧ Agree n (fun j => s (i+j)) t

lemma shiftedMany (p : Limit s) (i : ℕ) : Limit (fun j => s (i+j)) := by
  induction i with
  | zero => simpa
  | succ i ih =>
    have e := shifted ih
    unfold shift at e
    simpa [Nat.succ_add,Nat.add_assoc] using e

lemma assemble (h : Local n) (p : windows s (n+1)) : Limit s := by
  have aux (k i : ℕ) : ∃ t, Limit t ∧ Agree (n+k) (fun j => s (i+j)) t := by
    induction k generalizing i with
    | zero =>
      obtain ⟨t,l,g⟩ := p i
      exact ⟨t,l,g.down (by omega)⟩
    | succ k ih =>
      obtain ⟨t,l,g⟩ := ih (i+1)
      obtain ⟨u,r,v⟩ := p i
      have a : Agree n (shift u) t := by
        intro j b
        rw [shift,← v (j+1) (by omega),← g j (by omega)]
        simp [Nat.add_assoc,Nat.add_comm 1]
      have e : put (s i) (shift u) = u := by
        funext j
        cases j with
        | zero => exact v 0 (by omega)
        | succ j => rfl
      refine ⟨put (s i) t,h _ _ _ (shifted r) l a (by rwa [e]),?_⟩
      intro j b
      cases j with
      | zero => rfl
      | succ j =>
        change s (i+(j+1)) = t j
        rw [← g j (by omega)]
        simp [Nat.add_assoc,Nat.add_comm 1]
  apply closed
  intro k
  obtain ⟨t,l,g⟩ := aux k 0
  exact ⟨t,l,by simpa using g.down (show k ≤ n+k by omega)⟩

def prefixes (w : Word) (s : Codes) := ∀ j : Fin w.length, s j.val = w.get j

theorem finiteList (h : RelOpen) : FiniteType := by
  classical
  obtain ⟨n,t⟩ := common h
  let F := (strings (n+1)).toFinset.filter (fun w => ¬ ∃ s, Limit s ∧ prefixes w s)
  refine ⟨F,?_⟩
  intro s
  constructor
  · intro p w l i
    by_contra! e
    exact (Finset.mem_filter.mp l).2 ⟨_,shiftedMany p i,e⟩
  intro g
  apply assemble t
  intro i
  let f (j : Fin (n+1)) := s (i+j.val)
  let w := List.ofFn f
  have e : w.length = n+1 := List.length_ofFn
  have a (j : Fin w.length) : w.get j = s (i+j.val) := by
    rw [List.get_eq_getElem]; unfold w; rw [List.getElem_ofFn]
  have u : ∃ v, Limit v ∧ prefixes w v := by
    by_contra r
    have m : w ∈ F := Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr ((listed _ _).mpr e),r⟩
    obtain ⟨j,z⟩ := g _ m i
    exact z (a _).symm
  obtain ⟨v,r,b⟩ := u
  exact ⟨v,r,fun j l => (a ⟨j,by omega⟩).symm.trans (b _).symm⟩

theorem open_iff : FiniteType ↔ RelOpen := by
  refine ⟨?_,finiteList⟩
  rintro ⟨F,h⟩ c s _ r
  refine ⟨F.sup List.length,?_⟩
  intro t l g
  apply (h _).mpr
  intro w hw i
  cases i with
  | zero =>
    obtain ⟨j,z⟩ := (h _).mp r w hw 0
    have u := Finset.le_sup (f := List.length) hw
    refine ⟨j,?_⟩
    rw [← g.put c _ (by have := j.isLt; omega)]
    exact z
  | succ i =>
    obtain ⟨j,z⟩ := (h _).mp l w hw i
    exact ⟨j,by rw [Nat.succ_add]; exact z⟩

#print axioms open_iff
end Kol.OddChoice
