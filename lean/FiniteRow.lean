import FiniteCover

namespace Kol.Strips
open Kol.Ages Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
variable {a b d e i j n m x y z h g u v k t : ℕ}

open Finset

def Partition (i : ℕ) (E : Finset ℕ) :=
  E ⊆ Ioc (Kol.u i) (Kol.u (i+1)) ∧ Kol.u (i+1) ∈ E ∧
  ∀ x y, Row i x → x < y → y ≤ Kol.u (i+1) → (∀ z ∈ E, z ≤ x ∨ y ≤ z) → Strong x y

theorem partition (f : ¬ InfiniteMarks) :
    ∃ a ≥ 4, ∃ N, ∀ j ≥ N, ∃ E, Partition j E ∧ E.card ≤ 2*(P a-a+1) := by
  obtain ⟨a,ha,t⟩ := finiteTail f
  obtain ⟨i,q⟩ := rowAt (show 2 ≤ a by omega)
  refine ⟨a,ha,i+2,?_⟩
  intro j hj
  let n := j-i-1
  have hn : 1 ≤ n := by unfold n; omega
  let blocks := ({n,n+1} : Finset ℕ) ×ˢ Icc a (P a)
  let ends := blocks.image (fun p => min (R p.2 0 p.1) (Kol.u (j+1)))
  let E := ends ∩ Ioc (Kol.u j) (Kol.u (j+1))
  have aux (x) (hx : Row j x) : ∃ z ∈ E, x < z ∧ Strong x z := by
    have r : Row (i+n+1) x := by rwa [show i+n+1 = j by unfold n; omega]
    obtain ⟨k,z,e,⟨l,u⟩,p,b⟩ := coverRow q hn r
    have mem : (k,z) ∈ blocks := mem_product.mpr ⟨by simpa using e,mem_Icc.mpr ⟨l,u⟩⟩
    let v := min (R z 0 k) (Kol.u (j+1))
    have lt : x < v := lt_min b hx.2
    have good := strongPad (show 3 ≤ z by omega) (t z l) k
    exact ⟨v,mem_inter.mpr ⟨mem_image.mpr ⟨_,mem,rfl⟩,mem_Ioc.mpr
      ⟨hx.1.trans_lt lt,min_le_right _ _⟩⟩,lt,good.sub p lt.le (min_le_left _ _)⟩
  refine ⟨E,⟨inter_subset_right,?_,?_⟩,?_⟩
  · have h := u_lt_succ j
    obtain ⟨z,p,l,_⟩ := aux (Kol.u (j+1)-1) ⟨by omega,by omega⟩
    have := (mem_Ioc.mp (mem_inter.mp p).2).2
    rwa [show Kol.u (j+1) = z by omega]
  · intro x y h xy _ e
    obtain ⟨z,p,l,b⟩ := aux x h
    exact b.sub le_rfl xy.le ((e z p).resolve_left l.not_ge)
  · have c : blocks.card = 2*(P a-a+1) := by
      unfold blocks
      rw [card_product,Nat.card_Icc,card_insert_of_notMem (by simp),card_singleton]
      have := le_P a
      rw [show P a+1-a = P a-a+1 by omega]
    exact (card_le_card inter_subset_left).trans (card_image_le.trans c.le)

def BadFamily (i : ℕ) (S : Finset ℕ) (r : ℕ → ℕ) :=
  (∀ x ∈ S, Row i x ∧ x < r x ∧ r x ≤ Kol.u (i+1) ∧ ¬ Supply x (r x)) ∧
  ∀ x ∈ S, ∀ y ∈ S, x < y → r x ≤ y

lemma bounded {E S : Finset ℕ} {r : ℕ → ℕ} (p : Partition i E) (s : BadFamily i S r) :
    S.card ≤ E.card := by
  have interior (x) (h : x ∈ S) : ∃ z ∈ E, x < z ∧ z < r x := by
    obtain ⟨t,l,u,q⟩ := s.1 x h
    by_contra! bad
    have w := p.2.2 x (r x) t l u (fun z e => by specialize bad z e; omega)
    obtain ⟨d,_,g⟩ := w 0
    exact q (fun n => ⟨d,g n⟩)
  choose! f m h using interior
  apply card_le_card_of_injOn f m
  intro x l y u e
  have a := h x l
  have b := h y u
  rcases lt_trichotomy x y with z|z|z
  · have := s.2 x l y u z; omega
  · exact z
  · have := s.2 y u x l z; omega

theorem unboundedFailures
    (p : ∀ M : ℕ, ∃ j S r, BadFamily j S r ∧ M < S.card) : Simultaneous := by
  apply simultaneous
  by_contra f
  obtain ⟨a,_,N,q⟩ := partition f
  obtain ⟨j,S,r,h,l⟩ := p (Kol.u N + 2*(P a-a+1))
  by_cases e : N ≤ j
  · obtain ⟨E,s,b⟩ := q j e
    have := bounded s h
    omega
  · have mono : StrictMono Kol.u := strictMono_nat_of_lt_succ u_lt_succ
    have sub : S ⊆ range (Kol.u N) := fun x hx => mem_range.mpr
      ((h.1 x hx).1.2.trans_le (mono.monotone (by omega)))
    have := card_le_card sub
    rw [card_range] at this
    omega

#print axioms unboundedFailures
#print axioms partition
#print axioms bounded
end Kol.Strips
