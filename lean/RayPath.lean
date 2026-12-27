import RayGroup

namespace Kol.Strips
open Finset Kol.Seeds
variable {a b k r h x y : ℕ} {S : Finset ℕ}

def Later (S : Finset ℕ) (x k N : ℕ) :=
  ∃ T : Finset ℕ, N ≤ T.card ∧ ∀ y ∈ T, y ∈ S ∧ x < y ∧ Split x y k

lemma Tree.card (p : Tree h r (fun i => i ∈ S)) : 2^r ≤ S.card :=
  (p.size le_rfl (S.image (phs h)) (fun _ hi => mem_image_of_mem _ hi)).trans card_image_le

def Path (S : Finset ℕ) (h b r x : ℕ) :=
  x ∈ S ∧ (2^r ≤ (S.filter fun y => x ≤ y).card) ∧
    ∃ T : Finset ℕ, T.card = b ∧ ∀ k ∈ T, k < h ∧ Later S x k (2^r)

lemma extend {u : Word} {c d : Bool} (ne : c ≠ d)
    (p : Path (S.filter fun i => phs (k+1) i = child c u) h b r x)
    (q : Path (S.filter fun i => phs (k+1) i = child d u) h b r y)
    (lt : x ≤ y) (kh : k < h) : Path S h (b+1) r x := by
  obtain ⟨l,size,T,t,z⟩ := p
  obtain ⟨_,s,_⟩ := q
  obtain ⟨hx,bit⟩ := mem_filter.mp l
  have miss : k ∉ T := by
    intro bad
    obtain ⟨U,hU,w⟩ := (z k bad).2
    obtain ⟨j,hj⟩ := card_pos.mp (lt_of_lt_of_le (by positivity) hU)
    obtain ⟨e,_,m⟩ := w j hj
    exact m.2 (bit.trans (mem_filter.mp e).2.symm)
  refine ⟨hx,size.trans (card_le_card (filter_subset_filter _ (filter_subset _ _))),
    insert k T,by rw [card_insert_of_notMem miss,t],?_⟩
  intro i hi
  rcases mem_insert.mp hi with eq|e
  · subst i
    refine ⟨kh,_,s,?_⟩
    intro j hj
    obtain ⟨p1,p2⟩ := mem_filter.mp hj
    obtain ⟨p3,p4⟩ := mem_filter.mp p1
    have sp := splitAt ne bit p4
    have : x ≠ j := by intro eq; subst j; exact sp.2 rfl
    exact ⟨p3,by omega,sp⟩
  · obtain ⟨b1,U,hU,w⟩ := z i e
    exact ⟨b1,U,hU,fun j hj => ⟨(mem_filter.mp (w j hj).1).1,(w j hj).2⟩⟩

theorem path (p : Tree h (b+r) (fun i => i ∈ S)) : ∃ x, Path S h b r x := by
  induction b generalizing S with
  | zero =>
    rw [Nat.zero_add] at p
    have ne : S.Nonempty := p.witness
    let x := S.min' ne
    have eq : (S.filter fun y => x ≤ y) = S := filter_true_of_mem (fun i hi => min'_le S i hi)
    exact ⟨x,min'_mem S ne,by rw [eq]; exact p.card,∅,rfl,by simp⟩
  | succ b ih =>
    rw [Nat.succ_add,Tree] at p
    obtain ⟨k,l,w,t⟩ := p
    have aux (c : Bool) : ∃ x, Path (S.filter fun i => phs (k+1) i = child c w) h b r x :=
      ih ((t c).mono (fun _ h => mem_filter.mpr h))
    obtain ⟨x,p⟩ := aux false
    obtain ⟨y,q⟩ := aux true
    rcases le_total x y with e|e
    · exact ⟨x,extend (by decide) p q e l⟩
    · exact ⟨y,extend (by decide) q p e l⟩

#print axioms path
end Kol.Strips
