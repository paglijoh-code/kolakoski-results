import RankTail

namespace Kol.Strips
open Kol.OM Kol.Ages Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
variable {a b x y u v i j m n q t L A : ℕ}

lemma Pair.lift (p : Pair a b x u y v) (s : Split x y (t+1)) :
    Pair (P a) (P b) (P x) (P u) (P y) (P v) := by
  refine ⟨P_mono p.lo,P_mono p.len,P_mono p.gap,RO.P_lt_iff.mpr p.pos,
    P_mono p.endLen,P_mono p.hi,?_⟩
  rw [← E_seg p.len,← E_seg p.endLen,p.same,(dropBit s).1]

lemma Pair.iterate (p : Pair a b x u y v) (s : Split x y (n+t)) :
    Pair (P^[n] a) (P^[n] b) (P^[n] x) (P^[n] u) (P^[n] y) (P^[n] v) ∧
      Split (P^[n] x) (P^[n] y) t := by
  induction n generalizing a b x u y v with
  | zero => rw [Nat.zero_add] at s; exact ⟨p,s⟩
  | succ n ih =>
    rw [Nat.succ_add] at s
    exact ih (p.lift s) (dropBit s).2

lemma stretch (l : x+L ≤ u) (n : ℕ) : P^[n] x + L ≤ P^[n] u := by
  induction n with
  | zero => exact l
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    rw [P_eq_add (show P^[n] x ≤ P^[n] u by omega),valsum_eq,length_seg]
    omega

lemma forward (x n : ℕ) : x ≤ P^[n] x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (le_P _)

def Levels (a x y L n m q i : ℕ) :=
  let b := P^[n] a
  let z := P^[n] x
  let w := P^[n] y
  let g := P^[n] (x+L)
  let h := P^[n] (y+L)
  Pair b (P b) z g w h ∧ Pair (P b) (P (P b)) (P z) (P g) (P w) (P h) ∧
  z+L ≤ g ∧ P z+L ≤ P g ∧ Split z w 1 ∧ Split (P z) (P w) 0 ∧
  InB (q+1) (seg b (P (P b))) ∧
  (if i = 1 then ¬ InB m (seg z g) else ¬ InB m (seg (P z) (P g)))

lemma levels (e : Excluded A m i) (ei : i ≤ 1)
    (r : ∀ x u : ℕ, A ≤ x → x+L ≤ u → InB q (seg x u))
    (l : A ≤ a) (p : Pair a (P a) x (x+L) y (y+L)) (s : Split x y (n+1)) :
    Levels a x y L n m q i := by
  obtain ⟨d,f⟩ := p.iterate s
  rw [← Function.iterate_succ_apply P n a,Function.iterate_succ_apply' P n a] at d
  have g := d.lift f
  have h := (dropBit f).2
  have b := l.trans (forward a n)
  have c := b.trans (le_P _)
  have len := stretch (le_refl (x+L)) n
  have len' := stretch (le_refl (x+L)) (n+1)
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at len'
  refine ⟨d,g,len,len',f,h,raiseRank (d.extend le_rfl (le_P _))
    (g.extend (le_P _) le_rfl) f h (r _ _ (b.trans d.lo) len) (r _ _ (c.trans g.lo) len'),?_⟩
  split
  · subst i; exact e _ _ _ _ _ (d.extend b le_rfl) f
  · rw [show i = 0 by omega] at e
    exact e _ _ _ _ _ (g.extend c le_rfl) h

#print axioms levels
end Kol.Strips
