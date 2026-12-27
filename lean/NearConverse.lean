import NearDetails

/-! Near-hit-splits v1.1. One fixed exact hit suffices to descend by a fixed step. -/
namespace Kol.Near
open Kol.Breaks Kol.Seeds Kol.ReturnGaps

def Deep (x : ℕ) := ∀ n, ∃ s y, n ≤ s ∧ 3 ≤ y ∧ Difference x y s
def Neighbours := ∀ n, ∃ r x y s, 5 ≤ r ∧ EqCol r 3 ∧ Listed r x ∧
    3 ≤ y ∧ n ≤ s ∧ Difference x y s

lemma path {x : ℕ} (h : 3 < x) : ∃ j f, 1 ≤ j ∧ Good j f ∧ f 3 = x := by
  obtain ⟨j,l,a,b⟩ := locate (show Breaks.A 1 ≤ x by rw [show Breaks.A 1 = 4 by decide]; omega)
  have u := overlap j l
  have t := inc (show j+1 < j+2 by omega)
  obtain ⟨f,g,e⟩ := route (by decide : 3 ≤ 3) a (b.le.trans (t.le.trans u))
  exact ⟨j,f,l,g,e⟩

lemma transfer_down {j i : ℕ} {f : ℕ → ℕ} (g : Good j f)
    (p : Heights false i) (l : j ≤ i) :
    ∃ y, f 3 < y ∧ Difference (f 3) y (i-j) := by
  obtain ⟨z,h,a,b⟩ := p
  have q : Difference 3 z i := ⟨Eq.symm a,fun e => b e.symm⟩
  exact ⟨f z,g.strict _ _ (by decide) h,through g (by decide) h.le l q⟩

theorem all_deep (h : Large false) {x : ℕ} (hx : 3 < x) : Deep x := by
  obtain ⟨j,f,_,g,rfl⟩ := path hx
  intro n
  obtain ⟨i,l,p⟩ := h (n+j)
  obtain ⟨y,t,v⟩ := transfer_down g p (by omega)
  exact ⟨_,y,by omega,by omega,v⟩

lemma reduce_split {j i : ℕ} {f : ℕ → ℕ} (g : Good j f)
    (l : j ≤ i) (e : EqCol (f 3) 3) (p : Heights false i) : Heights false (i-j) := by
  obtain ⟨y,t,u,b⟩ := transfer_down g p l
  have := g.grows 3 (by decide)
  exact ⟨y,by omega,u.symm.trans (e _),fun bad => b ((e _).trans (Eq.symm bad))⟩

theorem exact_gaps (t : Later) (h : Large false) : Gaps (Heights false) := by
  obtain ⟨r,l,e⟩ := t
  obtain ⟨j,f,jp,g,rfl⟩ := path l
  refine ⟨j,0,fun a _ => ?_⟩
  have aux (i : ℕ) (lo : a ≤ i) (p : Heights false i) :
      ∃ b, a ≤ b ∧ b ≤ a+j ∧ Heights false b := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases z : i ≤ a+j
      · exact ⟨i,lo,z,p⟩
      exact ih (i-j) (by omega) (by omega) (reduce_split g (by omega) e p)
  obtain ⟨i,lo,p⟩ := h a
  exact aux i lo p

lemma five {r : ℕ} (l : 3 < r) (e : EqCol r 3) : 5 ≤ r := by
  have p : r.bodd = true := first (e 1)
  by_contra! b
  obtain rfl : r = 4 := by omega
  contradiction

lemma exists_hit (h : Neighbours) : Later := by
  obtain ⟨r,_,_,_,l,e,_⟩ := h 0
  exact ⟨r,by omega,e⟩

lemma neighbours_large (h : Neighbours) : Large false := by
  obtain ⟨B,t⟩ := uniform (exists_hit h)
  intro n
  obtain ⟨r,x,y,s,l,e,p,b,a,d⟩ := h (n+B)
  obtain ⟨i,u,_,q⟩ := t r x y s l e p b (by omega) d
  exact ⟨i,by omega,q⟩

theorem fixed_hit {r : ℕ} (l : 3 < r) (e : EqCol r 3) :
    (Neighbours ↔ Large false) ∧ (Large false ↔ Deep (r-1)) ∧ (Deep (r-1) ↔ Universal) := by
  have m := five l e
  have a : Deep (r-1) → Neighbours := by
    intro p n
    obtain ⟨s,y,t,b,q⟩ := p n
    exact ⟨r,r-1,y,s,m,e,Or.inr (Or.inl rfl),b,t,q⟩
  have b : Large false → Deep (r-1) := fun h => all_deep h (by omega)
  have c : Large false → Universal := fun p => ordinary_full.mpr (exact_gaps ⟨r,l,e⟩ p)
  have d : Universal → Large false := by
    intro u n
    obtain ⟨y,_,v⟩ := every u false n 0
    exact ⟨n,le_rfl,y,v⟩
  exact ⟨⟨neighbours_large,a ∘ b⟩,⟨b,neighbours_large ∘ a⟩,⟨c ∘ neighbours_large ∘ a,b ∘ d⟩⟩

theorem unconditional : Neighbours ↔ Universal ∧ Later := by
  constructor
  · intro h
    exact ⟨ordinary_full.mpr (exact_gaps (exists_hit h) (neighbours_large h)),exists_hit h⟩
  · rintro ⟨u,r,l,e⟩
    obtain ⟨a,b,c⟩ := fixed_hit l e
    exact a.mpr (b.mpr (c.mpr u))

#print axioms fixed_hit
#print axioms unconditional
end Kol.Near
