import RayPath

namespace Kol.Strips
open Finset
variable {a b k r h x y d L G : ℕ} {S : Finset ℕ}

def Spaced (d : ℕ) (S : Finset ℕ) := ∀ i ∈ S, ∀ j ∈ S, i < j → i+d ≤ j

lemma thin (hd : 0 < d) (p : b*d ≤ S.card) :
    ∃ T ⊆ S, T.card = b ∧ Spaced d T := by
  induction b generalizing S with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp [Spaced]⟩
  | succ b ih =>
    rw [Nat.succ_mul] at p
    have ne := card_pos.mp (show 0 < S.card by omega)
    let i := S.min' ne
    let W := S.filter (fun j => i+d ≤ j)
    have sub : S ⊆ W ∪ Ico i (i+d) := by
      intro j hj
      have : i ≤ j := min'_le S j hj
      by_cases h : i+d ≤ j
      · exact mem_union_left _ (mem_filter.mpr ⟨hj,h⟩)
      · exact mem_union_right _ (mem_Ico.mpr ⟨this,by omega⟩)
    have h := (card_le_card sub).trans (card_union_le _ _)
    rw [Nat.card_Ico] at h
    obtain ⟨T,t,e,g⟩ := ih (S := W) (by omega)
    have big (j) (hj : j ∈ T) : i+d ≤ j := (mem_filter.mp (t hj)).2
    have miss : i ∉ T := fun hi => by have := big i hi; omega
    refine ⟨insert i T,insert_subset (min'_mem S ne) (t.trans (filter_subset _ _)),
      by rw [card_insert_of_notMem miss,e],?_⟩
    intro x hx y hy lt
    rcases mem_insert.mp hy with rfl|fy
    · rcases mem_insert.mp hx with rfl|fx
      · omega
      · have := big x fx; omega
    · rcases mem_insert.mp hx with rfl|fx
      · exact big y fy
      · exact g x fx y fy lt

def OrderedPath (S : Finset ℕ) (G H b d r x : ℕ) :=
  x ∈ S ∧ ∃ T : Finset ℕ, T.card = b ∧ Spaced d T ∧
      ∀ k ∈ T, G ≤ k ∧ k < H ∧ Later S x k r

theorem orderedCopies (inf : InfiniteMarks) (hl : 0 < L) (hb : 0 < b)
    (hd : 0 < d) (G r : ℕ) (α : Type) [Finite α] :
    ∃ H B, ∀ a ≥ B, ∀ f : ℕ → α, ∃ S, Group f a L G S ∧
      Tree H (b*d+r) (fun i => i ∈ S) ∧ ∃ x, OrderedPath S G H b d r x := by
  obtain ⟨H,B,t⟩ := groups inf hl (show 0 < b*d+r by positivity) G α
  refine ⟨H,B,?_⟩
  intro a ha f
  obtain ⟨S,q,w⟩ := t a ha f
  obtain ⟨x,l,_,T,sz,h⟩ := path (b := b*d) (r := r) w
  obtain ⟨U,u,z,g⟩ := thin (b := b) hd sz.ge
  refine ⟨S,q,w,x,l,U,z,g,?_⟩
  intro k hk
  obtain ⟨lt,V,m,v⟩ := h k (u hk)
  obtain ⟨y,hy⟩ := card_pos.mp (lt_of_lt_of_le (by positivity) m)
  obtain ⟨p,_,s⟩ := v y hy
  have low : G ≤ k := by
    by_contra! e
    exact s.2 (Ages.truncBits e (q.bits x l y p))
  exact ⟨low,lt,V,(Nat.lt_two_pow_self (n := r)).le.trans m,v⟩

#print axioms orderedCopies
end Kol.Strips
