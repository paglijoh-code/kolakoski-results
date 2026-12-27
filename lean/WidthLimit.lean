import WidthLabels

/-! The numerical divergence uses strip width alone. -/
namespace Kol.Strips
open Kol.Ages Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
variable {a b d e i j n m x y z h g u v k t : ℕ}

open Finset

theorem stripCriterion : InfiniteMarks ↔ Width := by
  refine ⟨width,?_⟩
  intro p
  unfold InfiniteMarks
  by_contra! finite
  classical
  let _ := Fintype.ofFinite (Set.range mark)
  obtain ⟨h,B,q⟩ := p (Fintype.card (Set.range mark))
  let f (z : Set.range mark) := z.val h
  have sub : labels B h ⊆ univ.image f := by
    intro w e
    obtain ⟨x,_,rfl⟩ := label_iff.mp e
    exact mem_image.mpr ⟨⟨mark x,x,rfl⟩,mem_univ _,rfl⟩
  exact (q B le_rfl).not_ge ((card_le_card sub).trans card_image_le)

theorem counts (w : WholeStrip) :
    ∀ M : ℕ, ∃ H, ∀ k ≥ H, M < count (k+1)-count k := by
  intro M
  obtain ⟨H,B,t⟩ := width (infinite w) (M+10)
  refine ⟨H,?_⟩
  intro k hk
  obtain ⟨a,l,r⟩ := branchStrip w k B
  let f (i : ℕ) := phs H (P a-i)
  have sub : labels a H ⊆ (branches k).image (List.take H) ∪ (range 10).image f := by
    intro u p
    obtain ⟨x,⟨lo,hi⟩,rfl⟩ := label_iff.mp p
    rw [mem_union]
    by_cases h : x+10 ≤ P a
    · exact Or.inl (mem_image.mpr ⟨_,r x lo h,take_phs hk x⟩)
    · exact Or.inr (mem_image.mpr ⟨P a-x,mem_range.mpr (by omega),
        by unfold f; rw [Nat.sub_sub_self hi]⟩)
  have le : (labels a H).card ≤ (branches k).card + (range 10).card :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  rw [card_range] at le
  rw [count_step]
  have := t a l
  omega

theorem countLimit (w : WholeStrip) :
    Filter.Tendsto (fun k => count (k+1)-count k) Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop.2
  intro M
  obtain ⟨H,t⟩ := counts w M
  exact Filter.eventually_atTop.2 ⟨H,fun k h => (t k h).le⟩

theorem eventuallyExact (low : ∃ M : ℕ, ∀ H, ∃ k ≥ H, count (k+1)-count k ≤ M) :
    ∃ B, ∀ a ≥ B, ∀ d > 0, seg a (P a) = seg (a+d) (P a+d) → mark a = mark (a+d) := by
  by_contra! w
  obtain ⟨M,t⟩ := low
  obtain ⟨H,h⟩ := counts w M
  obtain ⟨k,l,r⟩ := t H
  exact (h k l).not_ge r

#print axioms stripCriterion
#print axioms countLimit
#print axioms eventuallyExact
end Kol.Strips
