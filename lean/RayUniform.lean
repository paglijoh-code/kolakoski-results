import RayDeficit

namespace Kol.Rays
open Kol.Strips Kol.Seeds Finset Filter

def ShortAt (a L G H b : ℕ) := Deficit a G H b (seg a (a+L))

theorem uniformShort (L G b : ℕ) : ∃ E : Finset Ray, ∀ n, ∃ B, ∀ a ≥ B, ∀ H ≥ B,
    ShortAt a L G H b → ∃ x ∈ E, Near n (mark a) x := by
  classical
  choose F h using fun w => deficient w G b
  let E := univ.biUnion (fun w : List.Vector Bool L => F w.val)
  refine ⟨E,?_⟩
  intro n
  by_contra! bad
  choose a l H r t u using bad
  obtain ⟨U,hU⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have late (M : ℕ) : ∀ᶠ j in U, M ≤ j := (eventually_ge_atTop M).filter_mono hU
  obtain ⟨z,p⟩ := select U (fun j => mark (a j)) (fun i m => ⟨a i,Near.refl _ _⟩)
  have fixed : ∃ w : List.Vector Bool L, ∀ᶠ i in U, seg (a i) (a i+L) = w.val := by
    apply Ultrafilter.eventually_exists_iff.mp
    apply Eventually.of_forall
    intro i
    exact ⟨⟨seg (a i) (a i+L),by rw [length_seg]; omega⟩,rfl⟩
  obtain ⟨w,g⟩ := fixed
  have m : z ∈ AtWord w.val := by
    intro d B
    obtain ⟨j,v,e,q⟩ := ((late B).and (g.and (p d))).exists
    exact ⟨a j,v.trans (l j),by rw [w.property]; exact e,q⟩
  have f : Few (AtWord w.val) G b z := by
    apply limitFew
    intro d
    obtain ⟨j,v,e,q⟩ := ((late d).and (g.and (p d))).exists
    exact ⟨a j,H j,v.trans (r j),q,by rw [← e]; exact t j⟩
  have hz : z ∈ E := mem_biUnion.mpr ⟨w,mem_univ _,(h _).2 z m f⟩
  obtain ⟨j,q⟩ := (p n).exists
  exact u j z hz q

#print axioms uniformShort
end Kol.Rays
