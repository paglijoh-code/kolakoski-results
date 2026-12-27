import RayUniform

namespace Kol.Rays
open Kol.Strips Kol.Seeds Finset
open scoped Classical
variable {a x y n R L G H b : ℕ} {E : Finset Ray}

noncomputable def reach (E : Finset Ray) : ℕ → Finset Ray
  | 0 => E
  | r+1 => reach E r ∪ univ.biUnion (fun d : Dir => (reach E r).image (move d))

lemma localize (p : ∃ z ∈ E, Near n (mark x) z)
    (l : x ≤ y+R) (r : y ≤ x+R) : ∃ z ∈ reach E R, Near n (mark y) z := by
  induction R generalizing y with
  | zero => rw [show y = x by omega]; exact p
  | succ R ih =>
    by_cases low : x ≤ y
    · by_cases e : y = x
      · subst y
        obtain ⟨z,m,h⟩ := ih (y := x) (by omega) (by omega)
        exact ⟨z,by rw [reach]; exact mem_union_left _ m,h⟩
      obtain ⟨z,m,h⟩ := ih (y := y-1) (by omega) (by omega)
      have q := h.moveEq (false,Kol.k (y-1))
      rw [forward,Nat.sub_add_cancel (by omega : 1 ≤ y)] at q
      rw [reach]
      exact ⟨_,mem_union_right _ (mem_biUnion.mpr ⟨_,mem_univ _,mem_image_of_mem _ m⟩),q⟩
    obtain ⟨z,m,h⟩ := ih (y := y+1) (by omega) (by omega)
    have q := h.moveEq (true,Kol.k y)
    rw [backward] at q
    rw [reach]
    exact ⟨_,mem_union_right _ (mem_biUnion.mpr ⟨_,mem_univ _,mem_image_of_mem _ m⟩),q⟩

def SparseStrip (a R L G H b : ℕ) := ∀ x, a ≤ x → x+R ≤ P a →
    ∃ y, x ≤ y ∧ y ≤ x+R ∧ ShortAt y L G H b

theorem finiteLabels (R L G b : ℕ) : ∃ F : Finset Ray, ∀ n, ∃ B, ∀ a ≥ B, ∀ H ≥ B,
    SparseStrip a R L G H b → ∀ x, Band a x → ∃ z ∈ F, Near n (mark x) z := by
  obtain ⟨E,p⟩ := uniformShort L G b
  refine ⟨reach E R,?_⟩
  intro n
  obtain ⟨B,q⟩ := p n
  refine ⟨B+3*R,?_⟩
  intro a ha H hH s x hx
  obtain ⟨l,r⟩ := hx
  have := Ages.expand (Nat.zero_le a)
  obtain ⟨y,u,v,t⟩ := s (min x (P a-R)) (by omega) (by omega)
  exact localize (q y (by omega) H (by omega) t) (by omega) (by omega)

#print axioms finiteLabels
end Kol.Rays
