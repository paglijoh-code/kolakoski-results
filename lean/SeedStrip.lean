import SeedGeometry

/-! From an exact strip to one of three exact seeds. -/
namespace Kol.Seeds
open Kol.ReturnGaps Kol.ReturnPads Kol.FirstStart Kol.PR
variable {a w : ℕ}

lemma cut_to_seed (h : Twice a a) (ha : 2 ≤ a) (small : a ≤ 9) :
    Twice 9 9 ∨ Twice 11 12 := by
  have at6 (t : Twice 6 6) : Twice 9 9 := (t.pad (by decide) le_rfl).inner
    (by decide) le_rfl (by decide)
  have at5 (t : Twice 5 5) : Twice 9 9 := at6 ((t.pad (by decide) le_rfl).inner
    (by decide) le_rfl (by decide))
  have q := h.pad (by omega) le_rfl
  interval_cases a
  · exact Or.inl (at5 (((q.pad (by decide) (by decide))).inner (by decide) le_rfl (by decide)))
  · exact Or.inl (at5 (q.inner (by decide) le_rfl (by decide)))
  · exact Or.inl (at5 (q.inner (by decide) le_rfl (by decide)))
  · exact Or.inl (at5 h)
  · exact Or.inl (at6 h)
  · exact Or.inl (q.inner (by decide) le_rfl (by decide))
  · exact Or.inr (q.inner (by decide) (by decide) (by decide))
  · exact Or.inl h

def Strip := ∃ x, 2 ≤ x ∧ Twice x (left x)

lemma from_strip (h : Strip) : AnySeed OftenExact := by
  obtain ⟨x,hx,t⟩ := h
  obtain ⟨a,b,ha,ab,p,s⟩ := short_list t hx
  have seed : Twice 9 9 ∨ Twice 10 11 ∨ Twice 11 12 := by
    rcases s with s|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (cut_to_seed (p.inner le_rfl le_rfl ab) ha s).imp_right Or.inr
    · exact Or.inr (Or.inl p)
    · exact Or.inr (Or.inr p)
  have promote {c w j l r t : ℕ} (q : Twice c (c+w)) (hc : Contact c w j l r t)
      (hc' : 3 ≤ c) (hw : w ≤ 1) (hj : 1 ≤ j) : OftenExact c w := by
    obtain ⟨d,f⟩ := q
    have z : Full false c (c+w) (c+d) (c+d+w) := by
      rw [show c+d+w = c+w+d by omega]
      exact fun i => ⟨(f i).eq.symm,(f i).bits.symm⟩
    exact exact_nest z (Nat.lt_add_of_pos_right (f 0).pos) hc hc' hw hj
  rcases seed with h|h|h
  · exact Or.inl (promote h contacts.2.1 (by decide) (by decide) (by decide))
  · exact Or.inr (Or.inl (promote h contacts.2.2.1 (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (promote h contacts.2.2.2 (by decide) (by decide) (by decide)))

lemma OftenExact.inside_pad (h : OftenExact a w) (ha : 3 ≤ a) (i : ℕ)
    {x y : ℕ} (l : left^[i] a ≤ x) (o : x ≤ y) (r : y ≤ right^[i] (a+w)) :
    OftenExact x (y-x) := by
  intro N
  obtain ⟨u,lo,t⟩ := h (N+3)
  have z := t.lift ha (by omega) (by omega) (by omega) i
  obtain ⟨c,d,k,cd,_,f⟩ := z.inner (iter_order (by omega) i) l o r
  have len := f.width
  have := grows (show 3 ≤ u by omega) i
  exact ⟨c,by omega,by rw [Nat.add_sub_of_le o,show c+(y-x) = d by omega]; exact f⟩

def ContactAt (a w j : ℕ) := left^[j+1] a ≤ right^[j] (a+w)

lemma contact_at {j l r t : ℕ} (h : Contact a w j l r t) : ContactAt a w j := by
  obtain ⟨el,er,et,ov,_⟩ := h
  change left^[j] a = l at el
  change right^[j] (a+w) = r at er
  unfold ContactAt
  rw [Function.iterate_succ_apply',el,er,left,et]
  omega

lemma good_seed (h : AnySeed OftenExact) :
    ∃ a w j, 3 ≤ a ∧ OftenExact a w ∧ ContactAt a w j := by
  rcases h with h|h|h
  · exact ⟨9,0,12,by decide,h,contact_at contacts.2.1⟩
  · exact ⟨10,1,3,by decide,h,contact_at contacts.2.2.1⟩
  · exact ⟨11,1,4,by decide,h,contact_at contacts.2.2.2⟩

lemma OftenExact.twice (h : OftenExact a w) : Twice a (a+w) := by
  obtain ⟨u,l,p⟩ := h (a+1)
  refine ⟨u-a,fun i => ⟨by omega,?_,?_⟩⟩
  · rw [show a+(u-a) = u by omega,show a+w+(u-a) = u+w by omega]
    exact (p i).word.symm
  · rw [show a+(u-a) = u by omega]
    exact (p i).hist.symm

theorem strip_test : 0 < Filter.limsup fraction Filter.atTop ↔ Strip := by
  rw [exact_test]
  refine ⟨?_,from_strip⟩
  intro h
  obtain ⟨a,w,j,ha,p,o⟩ := good_seed h
  unfold ContactAt at o
  rw [Function.iterate_succ_apply'] at o
  have := grows ha j
  have t := p.inside_pad ha j le_rfl (show left^[j] a ≤ left (left^[j] a) by
    have := left_grows (show 3 ≤ left^[j] a by omega); omega) o
  have r := t.twice
  rw [Nat.add_sub_of_le (show left^[j] a ≤ left (left^[j] a) by
    have := left_grows (show 3 ≤ left^[j] a by omega); omega)] at r
  exact ⟨_,by omega,r⟩

#print axioms strip_test
end Kol.Seeds
