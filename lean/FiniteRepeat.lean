import FiniteRow

namespace Kol.Strips
open Kol.Ages Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
variable {a b d e i j n m x y z h g u v k t : ℕ}

open Finset

lemma longPiece (hn : 3 ≤ n) (ht : 1 ≤ t)
    (p : 4*(P a-a+1)*n ≤ P^[t] a) :
    ∃ z, Band a z ∧ L z t+n ≤ R z 0 t := by
  let m := P a-a+1
  let u := P^[t] a
  have grow := expand (Nat.zero_le u)
  have room : u+m*n < P^[t] (P a) := by
    rw [← Function.iterate_succ_apply,Function.iterate_succ_apply']
    change u+m*n < P u
    change 4*m*n ≤ u at p
    rw [Nat.mul_assoc] at p
    have := Nat.le_mul_of_pos_left n (show 0 < m by unfold m; omega)
    omega
  have aux (i : Fin (m+1)) : ∃ z, Band a z ∧ L z t ≤ u+i.val*n ∧ u+i.val*n < R z 0 t :=
    cover t ht (Nat.le_add_right _ _) (lt_of_le_of_lt
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (show i.val ≤ m by omega)) u) room)
  choose f q using aux
  have h : Fintype.card (↥(Icc a (P a))) < Fintype.card (Fin (m+1)) := by
    rw [Fintype.card_coe,Nat.card_Icc,Fintype.card_fin]
    have := le_P a
    unfold m; omega
  obtain ⟨i,j,l,e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => (⟨f i,mem_Icc.mpr (q i).1⟩ : ↥(Icc a (P a)))) h
  have eq : f i = f j := congrArg Subtype.val e
  have len (v w : Fin (m+1)) (lt : v < w) (same : f v = f w) :
      L (f v) t+n ≤ R (f v) 0 t := by
    have x := (q v).2.1
    have y := (q w).2.2
    rw [← same] at y
    have z := Nat.mul_le_mul_right n (show v.val+1 ≤ w.val from lt)
    rw [Nat.succ_mul] at z
    omega
  rcases lt_or_gt_of_ne l with b|b
  · exact ⟨_,(q i).1,len i j b eq⟩
  · exact ⟨_,(q j).1,len j i b eq.symm⟩

lemma boundedImage (x n : ℕ) : P^[n] x ≤ 2^n*x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ',Nat.mul_assoc]
    exact (PR.P_le_two _).trans (Nat.mul_le_mul_left _ ih)

theorem linearRepeat (f : ¬ InfiniteMarks) :
    ∃ M N, ∀ n ≥ N, ∃ x y, x < y ∧ y ≤ M*n ∧ seg x (x+n) = seg y (y+n) := by
  obtain ⟨a,ha,p⟩ := finiteTail f
  have aux (z) (h : z ∈ Icc a (P a)) : ∃ y, z < y ∧ Tie z y :=
    p z (mem_Icc.mp h).1 (z+1)
  choose! y h using aux
  let W := (Icc a (P a)).sup y
  let m := P a-a+1
  refine ⟨2^W*(8*m),a+1,?_⟩
  intro n hn
  have ex : ∃ t, 4*m*n ≤ P^[t] a := by
    let i := 4*m*n
    exact ⟨i,(Nat.le_add_left i a).trans ((LL (by omega) i).trans (center a 0 i).1)⟩
  let t := Nat.find ex
  have l : 4*m*n ≤ P^[t] a := Nat.find_spec ex
  have pos : 1 ≤ t := by
    by_contra! bad
    rw [show t = 0 by omega,Function.iterate_zero_apply] at l
    have := Nat.le_mul_of_pos_left n (show 0 < 4*m by unfold m; omega)
    omega
  have hi : P^[t] a < 8*m*n := by
    have r := Nat.find_min ex (show t-1 < t by omega)
    have b := PR.P_le_two (P^[t-1] a)
    rw [← Function.iterate_succ_apply' P (t-1) a,Nat.succ_eq_add_one,Nat.sub_add_cancel pos] at b
    rw [show 8*m*n = 2*(4*m*n) by ring]
    omega
  obtain ⟨z,u,q⟩ := longPiece (by omega : 3 ≤ n) pos l
  have mem : z ∈ Icc a (P a) := mem_Icc.mpr u
  obtain ⟨lt,tie⟩ := h z mem
  obtain ⟨d,s,e,_⟩ := within (by have := u.1; omega : 3 ≤ z) lt tie t
  have bound : y z ≤ P^[W] a := (le_sup mem).trans
    ((Nat.le_add_left W a).trans ((LL (by omega) W).trans (center a 0 W).1))
  have b := (center (y z) 0 t).1.trans (P_iter_mono t bound)
  rw [← Function.iterate_add_apply,Nat.add_comm t W,Function.iterate_add_apply] at b
  have size := b.trans ((boundedImage _ W).trans (Nat.mul_le_mul_left _ hi.le))
  refine ⟨L z t,L z t+d,Nat.lt_add_of_pos_right (s 0).pos,?_,?_⟩
  · rw [e,Nat.mul_assoc]; exact size
  · rw [show L z t+d+n = L z t+n+d by omega]
    exact ((s 0).inner le_rfl (Nat.le_add_right _ _) q).eq

#print axioms linearRepeat
end Kol.Strips
