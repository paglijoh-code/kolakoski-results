import OddJoint

namespace Kol.OddChoice
open Kol.EndsTest Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Ages
variable {x y z n i q N a b : ℕ}

def ContextOpen := ∀ c u, Hist u → Approaches u (Context c) →
    ∃ n, ∀ v, Hist v → Rays.Near n u v → Approaches v (Context c)

theorem contextOpen : FiniteType ↔ ContextOpen := by
  rw [open_iff]
  constructor
  · intro h c u l a
    obtain ⟨s,p⟩ := byHist l
    obtain ⟨n,t⟩ := h c s p.lim ((p.adjacent c).mp a)
    refine ⟨n+1,?_⟩
    intro v r g
    obtain ⟨w,f⟩ := byHist r
    exact (f.adjacent c).mpr (t w f.lim ((p.compare f n).mpr g))
  intro h c s l a
  obtain ⟨u,p⟩ := byCode l
  obtain ⟨n,t⟩ := h c u p.hist ((p.adjacent c).mpr a)
  refine ⟨n,?_⟩
  intro v r g
  obtain ⟨w,f⟩ := byCode r
  exact (f.adjacent c).mp (t w f.hist (((p.compare f n).mp g).down (by omega)))

theorem claimOne : (FiniteType ↔ ContextOpen) ∧
    (FiniteType → ∃ M, ∀ x ≥ M, Strong x (x+1)) :=
  ⟨contextOpen,finiteTypeTail⟩

theorem compareSix (p : Strong 5 6) : Strong 8 9 :=
  sites p.forward (by decide)

#print axioms claimOne
#print axioms compareSix
end Kol.OddChoice
