import NearSteps

/-! Near-hit-splits. Uniform transfer and its isolation corollary. -/
namespace Kol.Near
open Kol.Seeds Kol.ReturnGaps Kol.FirstStart Kol.Breaks

def Later := ∃ r, 3 < r ∧ EqCol r 3
def Difference (x y s : ℕ) := phs s x = phs s y ∧ phs (s+1) x ≠ phs (s+1) y
def Isolated (h : ℕ) := ∀ y, 3 ≤ y → phs h y = phs h 3 → EqCol y 3

lemma small_contacts (a : ℕ) (l : 4 ≤ a) (h : a ≤ 7) :
    left^[4+1] a + 0 ≤ right^[4] (a+0) := by
  interval_cases a <;> decide +kernel

lemma common (h : Later) :
    ∃ J : ℕ, ∀ a, 2 ≤ a → a ≤ 7 → ∃ j f, j ≤ J ∧ Good j f ∧ EqCol (f a) 3 := by
  obtain ⟨z,l,t⟩ := many_hits h (left^[4] 7)
  refine ⟨z+1,fun a lo hi => ?_⟩
  rcases eq_or_ne a 2 with rfl|n
  · exact ⟨1,P,by omega,mid,by rw [P_two]; exact fun _ => rfl⟩
  rcases eq_or_ne a 3 with rfl|m
  · exact ⟨0,id,by omega,stay,fun _ => rfl⟩
  have ha : 4 ≤ a := by omega
  obtain ⟨j,_,k,r⟩ := cover (by omega) (by decide) (small_contacts a ha hi)
    (((lm.iterate 4) hi).trans l)
  obtain ⟨f,g,e⟩ := route (by omega) k r
  exact ⟨j,f,by have := grows (show 3 ≤ a by omega) j; omega,g,by rwa [e]⟩

lemma through {f : ℕ → ℕ} {j x y s : ℕ} (g : Good j f) (a : 3 ≤ x) (b : 3 ≤ y)
    (l : j ≤ s) (p : Difference x y s) : Difference (f x) (f y) (s-j) := by
  have e : phs j x = phs j y := by
    simpa only [take_phs l] using congrArg (List.take j) p.1
  have q := g.bits x y (by omega) (by omega) e
  constructor
  · exact (q _).mp (by rw [Nat.sub_add_cancel l]; exact p.1)
  · intro bad
    have t := (q _).mpr bad
    rw [show s-j+1+j = s+1 by omega] at t
    exact p.2 t

def Transfer (B : ℕ) := ∀ r x y s, 5 ≤ r → EqCol r 3 → Listed r x → 3 ≤ y →
    B ≤ s → Difference x y s → ∃ i, s-B ≤ i ∧ i ≤ s ∧ Heights false i

theorem transfer_of_routes {J : ℕ}
    (t : ∀ a, 2 ≤ a → a ≤ 7 → ∃ j f, j ≤ J ∧ Good j f ∧ EqCol (f a) 3) :
    Transfer (2+J) := by
  intro r x y s hr e l hy hs p
  have hx : 3 ≤ x := by unfold Listed at l; omega
  obtain ⟨i,f,a,hi,g,lo,up,q⟩ := short hr e l
  obtain ⟨j,k,hj,d,z⟩ := t a lo up
  have m := g.grows x (by omega)
  have v := g.grows y (by omega)
  have eq : EqCol (k (f x)) 3 := fun n =>
    ((d.same (by omega : 2 ≤ f x) lo q) n).trans (z n)
  have b := through (g.comp d) hx hy (by omega) p
  let n := s-(i+j)
  have b' : Difference (k (f x)) (k (f y)) n := b
  have bad : phs (n+1) (k (f y)) ≠ phs (n+1) 3 := by
    intro w
    exact b'.2 ((eq _).trans w.symm)
  have ne : k (f y) ≠ 3 := by intro w; exact bad (by rw [w])
  have := d.grows (f y) (by omega)
  exact ⟨n,by unfold n; omega,by unfold n; omega,k (f y),by omega,
    b'.1.symm.trans (eq n),bad⟩

theorem uniform (h : Later) : ∃ B, Transfer B := by
  obtain ⟨J,t⟩ := common h
  exact ⟨2+J,transfer_of_routes t⟩

theorem isolation (h : Later) : ∃ B, ∀ m, Isolated m →
    ∀ r x y s, 5 ≤ r → EqCol r 3 → Listed r x → 3 ≤ y → m+B ≤ s → ¬ Difference x y s := by
  obtain ⟨B,p⟩ := uniform h
  refine ⟨B,fun m t r x y s l e a b q bad => ?_⟩
  obtain ⟨i,u,_,z,hz,hit,no⟩ := p r x y s l e a b (by omega) bad
  exact no (t z hz.le (smaller hit (show m ≤ i by omega)) (i+1))

#print axioms uniform
#print axioms isolation
end Kol.Near
