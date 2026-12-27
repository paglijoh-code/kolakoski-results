import RankLift

namespace Kol.Strips
open Kol.OM Kol.Ages Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
variable {a b x y u v i j m n q t L A : ℕ}

def Windows (m q i : ℕ) := ∀ D B : ℕ, ∃ L ≥ D, ∃ H N, ∀ a ≥ N,
  ∃ x ≥ a, x+L ≤ P a ∧ ∃ T : Finset ℕ, T.card = B ∧ Spaced 2 T ∧
    ∀ k ∈ T, 1 ≤ k ∧ k < H ∧ ∃ y, x+L ≤ y ∧ y+L ≤ P a ∧
      seg x (x+L) = seg y (y+L) ∧ Split x y k ∧ Levels a x y L (k-1) m q i

theorem windows (inf : InfiniteMarks) (e : Excluded A m i) (ei : i ≤ 1)
    (q0 : Uniform q) : Windows m q i := by
  obtain ⟨C,n,p⟩ := q0
  intro D B
  let L := D+n+1
  have l : 0 < L := by unfold L; omega
  obtain ⟨H,N,u⟩ := orderedCopies inf l (Nat.succ_pos B) (by decide : 0 < 2) 1 1 Unit
  refine ⟨L,by unfold L; omega,H,N+A+C,?_⟩
  intro a ha
  obtain ⟨S,g,_,x,hx,T,c,sp,t⟩ := u a (by omega) (fun _ => ())
  obtain ⟨V,sub,sz⟩ := Finset.exists_subset_card_eq (show B ≤ T.card by omega)
  obtain ⟨lo,hi⟩ := g.room _ hx
  refine ⟨x,lo,hi,V,sz,fun j hj k hk => sp j (sub hj) k (sub hk),?_⟩
  intro k hk
  obtain ⟨kg,kh,W,w,v⟩ := t k (sub hk)
  obtain ⟨y,hy⟩ := Finset.card_pos.mp w
  obtain ⟨h,lt,s⟩ := v y hy
  have gap := g.separate x hx y h lt
  have r := (g.room y h).2
  have eq := g.letters x hx y h
  refine ⟨kg,kh,y,gap,r,eq,s,?_⟩
  apply levels (A := A+C) (fun b z g w v f => e b z g w v (f.extend (by omega) le_rfl)) ei
    (fun z g u j => p _ _ (by omega) (by unfold L at j; omega)) (by omega)
    ⟨lo,by omega,gap,lt,by omega,r,eq⟩
  rwa [Nat.sub_add_cancel kg]

lemma strictRank (c : Cap A m) (w : Windows m q i) : q < m := by
  obtain ⟨L,_,H,N,p⟩ := w 1 1
  obtain ⟨x,_,_,T,l,_,r⟩ := p (N+A) (by omega)
  obtain ⟨k,h⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  obtain ⟨_,_,y,_,_,_,_,z⟩ := r k h
  have u := z.2.2.2.2.2.2.1
  by_contra! v
  exact c _ _ ((Nat.le_add_left A N).trans (forward _ _))
    ((le_P _).trans (le_P _)) (InB.mono (Nat.succ_le_succ v) u)

#print axioms windows
#print axioms strictRank
end Kol.Strips
