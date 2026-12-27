import OddParent

namespace Kol.OddChoice
open Kol.EndsTest Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Ages
variable {x y z n i q N a b : ℕ}

def RecGap (n : ℕ) := ∀ M, ∃ x ≥ M, Gap x (x+n)

lemma maximum (p : Protected N) (h : RecGap 1) :
    ∃ n, RecGap n ∧ ∃ M, ∀ x ≥ M, ∀ y, Gap x y → y-x ≤ n := by
  classical
  have ex : ∃ n, ¬ RecGap (n+1) := by
    refine ⟨5,?_⟩
    intro t
    obtain ⟨x,l,g⟩ := t N
    have := bounded p l g
    omega
  let n := Nat.find ex
  have u : ¬ RecGap (n+1) := Nat.find_spec ex
  have l : 0 < n := by
    by_contra! e
    rw [show n = 0 by omega] at u
    exact u h
  have g : RecGap n := by
    have v := not_not.mp (Nat.find_min ex (show n-1 < n by omega))
    rwa [Nat.sub_add_cancel l] at v
  unfold RecGap at u
  push Not at u
  obtain ⟨M,t⟩ := u
  refine ⟨n,g,M,?_⟩
  intro x e y r
  by_contra! b
  exact t x e ⟨by omega,fun i a c => r.2 i a (by omega)⟩


theorem predecessors (p : Protected N) (h : RecGap 1) :
    ∃ n, RecGap n ∧ ∀ L, ∃ B, ∀ x ≥ B, Gap x (x+n) →
      ∃ a ≥ L, Gap a (a+n) ∧ a.bodd = true ∧ x = right a := by
  obtain ⟨n,r,M,t⟩ := maximum p h
  refine ⟨n,r,?_⟩
  intro L
  refine ⟨P (N+M+L+1)+1,?_⟩
  intro x l g
  obtain ⟨a,u,b,v⟩ := parentGap (N := N+M+L) l g
  have w := t _ (by omega : M ≤ a) _ v.gap
  obtain ⟨e,o,f,k⟩ := persists p (by omega) g v (by omega)
  exact ⟨a,by omega,by rw [show a+n = b by omega]; exact v.gap,o,f⟩

#print axioms predecessors
end Kol.OddChoice
