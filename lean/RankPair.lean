import RaySpace
import KolakoskiCore.TileEmbed

namespace Kol.Strips
open Kol.OM Kol.Ages Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
variable {a b x y u v i j m n q t L A : ℕ}

structure Pair (a b x u y v : ℕ) : Prop where
  lo : a ≤ x
  len : x ≤ u
  gap : u ≤ y
  pos : x < y
  endLen : y ≤ v
  hi : v ≤ b
  same : seg x u = seg y v

lemma inside (l : a ≤ x) (h : x ≤ u) (r : u ≤ b) :
    Occ (seg x u) (seg a b) (x-a) :=
  ⟨seg a x,seg u b,by rw [seg_append l h,seg_append (l.trans h) r],length_seg _ _⟩

lemma portion (l : a ≤ x) (h : x ≤ y) (r : y ≤ b) :
    slice (seg a b) (x-a) (y-a) = seg x y := by
  have e : seg a b = seg a x ++ seg x y ++ seg y b := by
    rw [seg_append l h,seg_append (l.trans h) r]
  rw [e,slice,← length_seg a y,← length_seg a x,
    ← seg_append l h,List.take_left,List.drop_left]

lemma coords (l : x ≤ y) :
    (x.bodd ^^ ((dv (seg x y)).1 ^^ (dv (seg x y)).2)) = y.bodd ∧
    ((P x).bodd ^^ (dv (seg x y)).1) = (P y).bodd := by
  constructor
  · rw [dv,← Nat.bodd_add,← length_count,length_seg,bodd_sub l]
  · rw [P_eq_add l,valsum_eq,dv,length_count,Nat.bodd_add,Nat.bodd_add,Nat.bodd_add]
    generalize (P x).bodd = c
    generalize ((seg x y).count false).bodd = d
    generalize ((seg x y).count true).bodd = e
    cases c <;> cases d <;> cases e <;> rfl

lemma diff (s : Split x y 0) : x.bodd ≠ y.bodd := by
  intro e
  apply s.2
  rw [phs_succ,phs_succ,e]
  rfl

lemma independent {z w : ℕ} (l : x ≤ y) (r : z ≤ w)
    (s : Split x y 1) (p : Split z w 0) : indep (dv (seg x y)) (dv (seg z w)) := by
  have c := coords l
  have d := (coords r).1
  obtain ⟨e,f⟩ := dropBit s
  have aux : ∀ (i j k l m n : Bool) (u v : Bool × Bool),
      (i ^^ (u.1 ^^ u.2)) = j ∧ (k ^^ u.1) = l →
      (m ^^ (v.1 ^^ v.2)) = n → i = j → k ≠ l → m ≠ n → indep u v := by
    unfold indep
    decide
  exact aux _ _ _ _ _ _ _ _ c d e (diff f) (diff p)

lemma raiseRank {z w g h : ℕ} (p : Pair a b x u y v) (r : Pair a b z g w h)
    (s : Split x y 1) (t : Split z w 0)
    (l : InB q (seg x u)) (d : InB q (seg z g)) : InB (q+1) (seg a b) := by
  have c := p.lo
  have e := p.pos
  have f := r.lo
  have k := r.pos
  rw [InB]
  refine ⟨_,x-a,y-a,_,z-a,w-a,by omega,by omega,l,d,
    inside c p.len (p.gap.trans (p.endLen.trans p.hi)),?_,
    inside f r.len (r.gap.trans (r.endLen.trans r.hi)),?_,?_⟩
  · rw [p.same]; exact inside (c.trans e.le) p.endLen p.hi
  · rw [r.same]; exact inside (f.trans k.le) r.endLen r.hi
  · rw [portion c e.le (p.endLen.trans p.hi),portion f k.le (r.endLen.trans r.hi)]
    exact independent e.le k.le s t

#print axioms raiseRank
end Kol.Strips
