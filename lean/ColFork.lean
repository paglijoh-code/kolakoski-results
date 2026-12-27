import ColSix

namespace Kol.Columns
open Kol.Strips
variable {x y n k : ℕ}

lemma propagate (rs : Word) (p : Split x y (k+rs.length)) :
    Split (cut rs x) (cut rs y) k := by
  obtain ⟨e,f⟩ := p
  constructor
  · rw [← actual,← actual,e]
  · rw [snoc,snoc,e] at f
    have ne : (P^[k+rs.length] x).bodd ≠ (P^[k+rs.length] y).bodd := by
      intro h
      rw [h] at f
      contradiction
    obtain ⟨d,u⟩ := last rs (phs (k+rs.length) y) (by rw [length_phs]; omega)
    rw [← actual,← actual,show k+1+rs.length = k+rs.length+1 by omega,
      snoc,snoc,child,child,e,u,u]
    intro h
    have z := List.append_cancel_left h
    cases l : (P^[k+rs.length] x).bodd <;> cases r : (P^[k+rs.length] y).bodd <;>
      cases d <;> simp [l,r] at ne z

lemma lateCut (rs : Word) (x : ℕ) : x ≤ cut rs x :=
  (le_P_iter _ _).trans (envelope rs x).1

lemma transferFork (inf : InfiniteMarks) (t : Word) (l : t.length ≤ k)
    (h : Transfer [] (t.length+n) n t) :
    ∃ w ∈ branches k, List.take t.length w = t := by
  obtain ⟨N,q⟩ := cutoff (k+1)
  obtain ⟨x,y,lx,ly,p,_⟩ := lateSplit inf N (k+n) 0
  obtain ⟨rs,u,e⟩ := h (phs (t.length+n) x) (length_phs _ _)
  subst n
  refine ⟨_,split_mem (propagate rs p) (q _ (lx.trans (lateCut rs x)))
    (q _ (ly.trans (lateCut rs y))),?_⟩
  rw [take_phs l,← actual]
  exact e

lemma transferOften (t : Word) (h : Transfer [] (t.length+n) n t) : t ∈ V t.length := by
  apply recurring.mpr
  intro N
  obtain ⟨rs,u,e⟩ := h (phs (t.length+n) N) (length_phs _ _)
  exact ⟨_,lateCut rs N,by rw [← actual,u]; exact e⟩

abbrev Universal (d n : ℕ) := ∀ t : Word, t.length = d → Transfer [] (d+n) n t

open Finset
theorem growth {d : ℕ} (inf : InfiniteMarks) (l : d ≤ k) (h : Universal d n) :
    2^d ≤ count (k+1) - count k := by
  rw [count_step]
  have m : menu d ⊆ (branches k).image (List.take d) := by
    intro t p
    obtain ⟨⟨w,e⟩,_,rfl⟩ := mem_image.mp p
    change w.length = d at e
    subst d
    exact mem_image.mpr (transferFork inf w l (h w rfl))
  have c : (menu d).card = 2^d := by
    rw [menu,card_image_of_injective _ (show Function.Injective
      (fun w : List.Vector Bool d => w.val) from fun _ _ e => Subtype.ext e)]
    simp [card_vector]
  exact c ▸ (card_le_card m).trans card_image_le

theorem growthSix (inf : InfiniteMarks) (l : 6 ≤ k) : 64 ≤ count (k+1) - count k :=
  growth (n := 16) inf l six

#print axioms growth
#print axioms growthSix
end Kol.Columns
