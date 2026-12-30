import BcMain
import KolakoskiCore.DZPalm

/-!
# structure/balanced-columns, Section 3: the types of the k-tiles of two-sided sequences

Public note `results/structure/balanced-columns/NOTE.md`. `St k y` says that 0 is a k-start of y,
`DZ.kp k y` is its phase, and `Dz^[k] y 0` is the letter behind it. `Ty e` is the set of the y that have a
k-start with a tile of type e at 0.

`Inv Y M` is a finitely additive shift-invariant function on the closed and open sets, with values in
a commutative group M, that sees only the points of Y. A law on Y is one, with values in ℝ; the class
of the indicator function in the space H(Y) is another one.

* `Inv.kirchhoff`: at each phase the sums over the arriving and over the leaving tiles are equal;
* `Inv.tiles`: the sum of ℓ_j(e)·m(Ty e) over the types e of height h+j is the value of the set of
  h-starts: formula (5).
-/

namespace Kol.Bc
open Finset Filter Topology Oa
open Kol.DZ Kol.TT Kol.TZ Kol.OM

/-- Finitely additive shift-invariant functions on the closed and open sets, seen on Y. -/
structure Inv (Y : Set (ℤ → Bool)) (M : Type*) [AddCommGroup M] where
  m : Set (ℤ → Bool) → M
  congr : ∀ A B, IsClopen A → IsClopen B → (∀ y ∈ Y, y ∈ A ↔ y ∈ B) → m A = m B
  add : ∀ A B, IsClopen A → IsClopen B → (∀ y ∈ Y, y ∈ A → y ∉ B) → m (A ∪ B) = m A+m B
  shift : ∀ A (n : ℤ), IsClopen A → m (zsh n ⁻¹' A) = m A

variable {Y : Set (ℤ → Bool)} {M : Type*} [AddCommGroup M] {k : ℕ}

lemma Inv.empty (F : Inv Y M) : F.m ∅ = 0 := by
  have := F.add ∅ ∅ isClopen_empty isClopen_empty (by simp)
  simpa using this

/-- Additivity over a finite partition of A ∩ Y. -/
lemma Inv.sum (F : Inv Y M) {ι : Type*} (s : Finset ι) {S : ι → Set (ℤ → Bool)}
    (c : ∀ i ∈ s, IsClopen (S i)) {A : Set (ℤ → Bool)} (cA : IsClopen A)
    (dis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ y ∈ Y, y ∈ S i → y ∉ S j)
    (h : ∀ y ∈ Y, y ∈ A ↔ ∃ i ∈ s, y ∈ S i) : F.m A = ∑ i ∈ s, F.m (S i) := by
  classical
  induction s using Finset.induction_on generalizing A with
  | empty =>
    rw [sum_empty,← F.empty]
    exact F.congr _ _ cA isClopen_empty fun y hy => by simp [h y hy]
  | insert i s hi ih =>
    have cU : IsClopen (⋃ j ∈ s, S j) :=
      isClopen_biUnion_finset fun j hj => c j (mem_insert_of_mem hj)
    have e := ih (fun j hj => c j (mem_insert_of_mem hj)) cU
      (fun a ha b hb => dis a (mem_insert_of_mem ha) b (mem_insert_of_mem hb))
      (fun y _ => by simp)
    rw [sum_insert hi,← e,← F.add _ _ (c i (mem_insert_self _ _)) cU]
    · exact F.congr _ _ cA ((c i (mem_insert_self _ _)).union cU) fun y hy => by simp [h y hy]
    · intro y hy h1 h2
      obtain ⟨j,hj,h3⟩ := Set.mem_iUnion₂.1 h2
      exact dis i (mem_insert_self _ _) j (mem_insert_of_mem hj) (by rintro rfl; exact hi hj) y hy h1 h3

/-! ### Types -/

/-- 0 is a k-start whose tile has type e. -/
def Ty (e : Ed k) : Set (ℤ → Bool) := {y | St k y ∧ DZ.kp k y = e.1.1 ∧ Dz^[k] y 0 = e.2}

/-- 0 is a k-start with phase t. -/
def At (t : List.Vector Bool k) : Set (ℤ → Bool) := {y | St k y ∧ DZ.kp k y = t.1}

lemma clopen_St : ∀ k, IsClopen {y | St k y}
  | 0 => isClopen_univ
  | k+1 => isClopen_Bs.inter ((clopen_St k).preimage continuous_Dz)

lemma loc_at (i : ℤ) : IsLocallyConstant fun y : ℤ → Bool => y i :=
  (IsLocallyConstant.iff_continuous _).2 (continuous_apply i)

lemma loc_kp : ∀ k, IsLocallyConstant (DZ.kp k)
  | 0 => IsLocallyConstant.const []
  | k+1 => ((loc_kp k).comp_continuous continuous_Dz).comp₂ (loc_at 0) fun w b => w++[b]

lemma clopen_kp (t : List Bool) : IsClopen {y | DZ.kp k y = t} := (loc_kp k).isClopen_fiber t

lemma clopen_At (t : List.Vector Bool k) : IsClopen (At t) := (clopen_St k).inter (clopen_kp _)

lemma clopen_top (i : ℤ) (b : Bool) : IsClopen {y : ℤ → Bool | Dz^[k] y i = b} :=
  ((loc_at i).comp_continuous (continuous_Dz.iterate k)).isClopen_fiber b

lemma clopen_Ty (e : Ed k) : IsClopen (Ty e) :=
  (clopen_St k).inter ((clopen_kp _).inter (clopen_top 0 _))

/-- The length of the tile of type e. -/
def len (e : Ed k) : ℕ := (Wf [e.2] e.1.1).length

/-- The tile before a k-start. -/
lemma pred_tile {y : ℤ → Bool} (hy : y ∈ Xs) (hS : St k y) :
    ∃ t : List.Vector Bool k, gk 1 2 k (Dz^[k] y (-1)) t = ⟨DZ.kp k y,DZ.length_kp k y⟩ ∧
      zsh (-(len (t,Dz^[k] y (-1)) : ℤ)) y ∈ Ty (t,Dz^[k] y (-1)) ∧
      Dz^[k] (zsh (-(len (t,Dz^[k] y (-1)) : ℤ)) y) = zsh (-1) (Dz^[k] y) := by
  obtain ⟨s1,s2⟩ := St_cu hy hS (-1)
  have c := cu_shift hy hS (-1) 1
  have hy' : zsh (cu k y (-1)) y ∈ Xs := zsh_mem_Xs hy _
  have n := DZ.kp_next hy' s1
  have l := Ray.cu_len hy' s1 1
  rw [show (-1 : ℤ)+1 = 0 by norm_num,cu_zero,zero_sub] at c
  have z : Dz^[k] (zsh (cu k y (-1)) y) 0 = Dz^[k] y (-1) := by rw [s2]; simp [zsh]
  have w1 : wd (Dz^[k] (zsh (cu k y (-1)) y)) 0 1 = [Dz^[k] y (-1)] := by
    rw [← z]; simp [wd]
  rw [Nat.cast_one,c,w1] at l
  rw [c,z,zsh_zsh] at n
  have e0 : zsh (-cu k y (-1)+cu k y (-1)) y = y := by rw [neg_add_cancel,zsh_zero]
  refine ⟨⟨DZ.kp k (zsh (cu k y (-1)) y),DZ.length_kp _ _⟩,?_,?_⟩
  · apply Subtype.ext
    change sh 1 2 _ _ = _
    rw [sh_K,← n]
    rw [e0]
  · have e : -(len ((⟨DZ.kp k (zsh (cu k y (-1)) y),DZ.length_kp _ _⟩,Dz^[k] y (-1)) : Ed k) : ℤ) =
        cu k y (-1) := by rw [len]; dsimp only; omega
    rw [e]
    exact ⟨⟨s1,rfl,z⟩,s2⟩

/-- The tile behind a k-start. -/
lemma next_tile {y : ℤ → Bool} {e : Ed k} (hy : y ∈ Xs) (h : y ∈ Ty e) :
    zsh (len e) y ∈ At (gk 1 2 k e.2 e.1) ∧ Dz^[k] (zsh (len e) y) = zsh 1 (Dz^[k] y) := by
  obtain ⟨hS,h1,h2⟩ := h
  obtain ⟨s1,s2⟩ := St_cu hy hS 1
  have l := Ray.cu_len hy hS 1
  have n := DZ.kp_next hy hS
  have w1 : wd (Dz^[k] y) 0 1 = [Dz^[k] y 0] := by simp [wd]
  rw [Nat.cast_one,w1,h1,h2] at l
  rw [h1,h2,l] at n
  rw [l] at s1 s2
  refine ⟨⟨s1,?_⟩,s2⟩
  change _ = sh 1 2 _ _
  rw [sh_K]; exact n

lemma gk_inj (c : Bool) : Function.Injective (gk 1 2 k c) := fun s t h => by
  have := congrArg Subtype.val h
  change sh 1 2 _ _ = sh 1 2 _ _ at this
  rw [sh_K,sh_K] at this
  have e := congrArg (ginv c) this
  change ginv c (Kol.g c s.1) = ginv c (Kol.g c t.1) at e
  rw [ginv_g,ginv_g] at e
  exact Subtype.ext e

/-! ### The relation at a phase -/

lemma ty_disj {e f : Ed k} (h : e ≠ f) : ∀ y ∈ Y, y ∈ Ty e → y ∉ Ty f := by
  rintro y - ⟨-,h1,h2⟩ ⟨-,h3,h4⟩
  exact h (Prod.ext (Subtype.ext (h1.symm.trans h3)) (h2.symm.trans h4))

lemma mem_ty {y : ℤ → Bool} (h : St k y) : y ∈ Ty (⟨DZ.kp k y,DZ.length_kp k y⟩,Dz^[k] y 0) :=
  ⟨h,rfl,rfl⟩

lemma clopen_zsh {A : Set (ℤ → Bool)} (h : IsClopen A) (n : ℤ) : IsClopen (zsh n ⁻¹' A) :=
  h.preimage (continuous_pi fun z => continuous_apply (z+n))

lemma Inv.leaving (F : Inv Y M) (t : List.Vector Bool k) : F.m (At t) = ∑ a, F.m (Ty (t,a)) := by
  refine F.sum _ (fun a _ => clopen_Ty _) (clopen_At t)
    (fun a _ b _ h => ty_disj fun e => h (congrArg Prod.snd e)) fun y _ => ?_
  constructor
  · rintro ⟨h1,h2⟩; exact ⟨_,mem_univ _,h1,h2,rfl⟩
  · rintro ⟨a,-,h1,h2,-⟩; exact ⟨h1,h2⟩

lemma Inv.starts (F : Inv Y M) : F.m {y | St k y} = ∑ e : Ed k, F.m (Ty e) := by
  refine F.sum _ (fun a _ => clopen_Ty _) (clopen_St k) (fun a _ b _ h => ty_disj h) fun y _ => ?_
  exact ⟨fun h => ⟨_,mem_univ _,mem_ty h⟩,fun ⟨_,_,h⟩ => h.1⟩

/-- **Kirchhoff's relation**: as much leaves a phase as arrives. -/
theorem Inv.kirchhoff (F : Inv Y M) (hY : Y ⊆ Xs) (t : List.Vector Bool k) :
    ∑ a, F.m (Ty (t,a)) = ∑ e : Ed k, if gk 1 2 k e.2 e.1 = t then F.m (Ty e) else 0 := by
  classical
  rw [← F.leaving,← sum_filter]
  have e1 : ∀ e : Ed k, F.m (Ty e) = F.m (zsh (-(len e : ℤ)) ⁻¹' Ty e) :=
    fun e => (F.shift _ _ (clopen_Ty e)).symm
  rw [sum_congr rfl fun e _ => e1 e]
  have key : ∀ (y : ℤ → Bool) (e : Ed k), y ∈ Y → zsh (-(len e : ℤ)) y ∈ Ty e →
      y ∈ At (gk 1 2 k e.2 e.1) ∧ Dz^[k] y (-1) = e.2 := fun y e hy h => by
    obtain ⟨h1,h2⟩ := next_tile (zsh_mem_Xs (hY hy) _) h
    rw [zsh_zsh,add_neg_cancel,zsh_zero] at h1 h2
    refine ⟨h1,?_⟩
    rw [h2,zsh_apply,neg_add_cancel]; exact h.2.2
  refine F.sum _ (fun e _ => clopen_zsh (clopen_Ty e) _) (clopen_At t) ?_ fun y hy => ?_
  · intro e he f hf ne y hy h1 h2
    have e2 := (key y e hy h1).2.symm.trans (key y f hy h2).2
    have e3 := (mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm
    rw [← e2] at e3
    exact ne (Prod.ext (gk_inj _ e3) e2)
  · constructor
    · rintro ⟨h1,h2⟩
      obtain ⟨s,g1,g2,-⟩ := pred_tile (hY hy) h1
      exact ⟨(s,Dz^[k] y (-1)),mem_filter.mpr ⟨mem_univ _,g1.trans (Subtype.ext h2)⟩,g2⟩
    · rintro ⟨e,he,h⟩
      rw [← (mem_filter.mp he).2]
      exact (key y e hy h).1

/-! ### One level down -/

/-- The phase with one more letter in front. -/
def up (b : Bool) (s : List.Vector Bool k) : List.Vector Bool (k+1) := ⟨b::s.1,by simp⟩

lemma St_succ : ∀ {k : ℕ} {y : ℤ → Bool}, St (k+1) y ↔ St k y ∧ IsRS (Dz^[k] y) 0
  | 0, _ => ⟨fun h => ⟨trivial,h.1⟩,fun h => ⟨h.2,trivial⟩⟩
  | k+1, y => by
    rw [St,St_succ (k := k) (y := Dz y),← and_assoc]; rfl

lemma mem_up {y : ℤ → Bool} {b : Bool} {s : List.Vector Bool k} :
    y ∈ At (up b s) ↔ y ∈ Ty (s,b) ∧ IsRS (Dz^[k] y) 0 := by
  change St (k+1) y ∧ DZ.kp (k+1) y = b::s.1 ↔ (St k y ∧ DZ.kp k y = s.1 ∧ Dz^[k] y 0 = b) ∧ _
  rw [St_succ,kp_head,List.cons.injEq]; tauto

lemma dz_zero (y : ℤ → Bool) : Dz y 0 = decide (y 0 = y 1) := by rw [Dz,rs_zero,zero_add]

/-- The second letter of a run of length two. -/
lemma second (hY : Y ⊆ Xs) {y : ℤ → Bool} (hy : y ∈ Y) {b : Bool} {s : List.Vector Bool k}
    (h : zsh (-(len ((s,b) : Ed k) : ℤ)) y ∈ Ty (up b s,true)) :
    y ∈ Ty (gk 1 2 k b s,b) ∧ Dz^[k] y (0-1) = Dz^[k] y 0 := by
  obtain ⟨h1,h2,h3⟩ := h
  have g := (mem_up.1 ⟨h1,h2⟩).1
  obtain ⟨n1,n2⟩ := next_tile (zsh_mem_Xs (hY hy) _) g
  dsimp only at n1 n2
  rw [zsh_zsh,add_neg_cancel,zsh_zero] at n1 n2
  rw [Function.iterate_succ_apply',dz_zero] at h3
  have h4 := of_decide_eq_true h3
  have a1 : Dz^[k] y 0 = b := by rw [n2,zsh_apply,zero_add,← h4]; exact g.2.2
  refine ⟨⟨n1.1,n1.2,a1⟩,?_⟩
  rw [a1,n2,zsh_apply]; norm_num; exact g.2.2

/-- A k-start is the first or the second letter of its run at height k. -/
lemma Inv.down (F : Inv Y M) (hY : Y ⊆ Xs) (b : Bool) (s : List.Vector Bool k) :
    F.m (Ty (gk 1 2 k b s,b)) =
      ∑ a, F.m (Ty (up b (gk 1 2 k b s),a))+F.m (Ty (up b s,true)) := by
  rw [← F.leaving,← F.shift (Ty (up b s,true)) (-(len ((s,b) : Ed k) : ℤ)) (clopen_Ty _),
    ← F.add _ _ (clopen_At _) (clopen_zsh (clopen_Ty _) _)]
  · refine F.congr _ _ (clopen_Ty _) ((clopen_At _).union (clopen_zsh (clopen_Ty _) _))
      fun y hy => ⟨fun h => ?_,?_⟩
    · by_cases c : IsRS (Dz^[k] y) 0
      · exact Or.inl (mem_up.2 ⟨h,c⟩)
      right
      have c1 : Dz^[k] y (-1) = b := (not_not.1 c).trans h.2.2
      obtain ⟨t,g1,g2,g3⟩ := pred_tile (hY hy) h.1
      rw [c1] at g1 g2 g3
      obtain rfl := gk_inj b (g1.trans (Subtype.ext h.2.1))
      have N := noTri_of_mem_Xs (St.iter (hY hy) h.1) (-2)
      have R : IsRS (Dz^[k] (zsh (-(len ((t,b) : Ed k) : ℤ)) y)) 0 := by
        rw [g3]; intro e
        rw [zsh_apply,zsh_apply] at e
        norm_num at e N
        exact N e (c1.trans h.2.2.symm)
      obtain ⟨u1,u2⟩ := mem_up.2 ⟨g2,R⟩
      refine ⟨u1,u2,?_⟩
      rw [Function.iterate_succ_apply',dz_zero,g3]
      simp only [zsh_apply]; norm_num
      exact c1.trans h.2.2.symm
    · rintro (h | h)
      · exact (mem_up.1 h).1
      · exact (second hY hy h).1
  · intro y hy h1 h2
    exact (mem_up.1 h1).2 (second hY hy h2).2

/-- Every phase of height k+1 is a letter in front of a phase of height k. -/
def cut : Bool × List.Vector Bool k ≃ List.Vector Bool (k+1) where
  toFun p := up p.1 p.2
  invFun t := (t.head,t.tail)
  left_inv _ := rfl
  right_inv t := t.cons_head_tail

lemma el_up (b a : Bool) (s : List.Vector Bool k) (j : ℕ) :
    el 1 2 (j+1) ((up b s,a) : Ed (k+1)) =
      el 1 2 j (s,b)+if a then el 1 2 j (gk 1 2 k b s,b) else 0 := by
  change (Ex 1 2 [a] (b::(s.1.take j))).length =
    (Ex 1 2 [b] (s.1.take j)).length+if a then (Ex 1 2 [b] ((sh 1 2 [b] s.1).take j)).length else 0
  rw [Ex,ex_one,← sh_take]
  cases a
  · rfl
  · exact (congrArg List.length (Ex_app [b] [b] _)).trans List.length_append

lemma Inv.lower (F : Inv Y M) (hY : Y ⊆ Xs) (j : ℕ) :
    ∑ e : Ed (k+1), el 1 2 (j+1) e • F.m (Ty e) = ∑ e : Ed k, el 1 2 j e • F.m (Ty e) := by
  rw [Fintype.sum_prod_type,← cut.sum_comp,Fintype.sum_prod_type,Fintype.sum_prod_type_right]
  refine sum_congr rfl fun b _ => ?_
  have e1 : ∀ s : List.Vector Bool k,
      ∑ a, el 1 2 (j+1) ((cut (b,s),a) : Ed (k+1)) • F.m (Ty (cut (b,s),a)) =
      el 1 2 j ((s,b) : Ed k) • ∑ a, F.m (Ty (up b s,a))+
        el 1 2 j ((gk 1 2 k b s,b) : Ed k) • F.m (Ty (up b s,true)) := fun s => by
    change ∑ a, el 1 2 (j+1) ((up b s,a) : Ed (k+1)) • F.m (Ty (up b s,a)) = _
    simp only [el_up,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,zero_smul,smul_add,
      add_smul]
    abel
  have bij : Function.Bijective (gk 1 2 k b) := Finite.injective_iff_bijective.1 (gk_inj b)
  rw [sum_congr rfl fun s _ => e1 s,sum_add_distrib,
    ← bij.sum_comp fun s => el 1 2 j ((s,b) : Ed k) • ∑ a, F.m (Ty (up b s,a)),
    ← bij.sum_comp fun s => el 1 2 j ((s,b) : Ed k) • F.m (Ty (s,b)),← sum_add_distrib]
  exact sum_congr rfl fun s _ => by rw [F.down hY b s,smul_add]
/-- **Formula (5)**: the lengths of the k-tiles, counted in h-starts. -/
theorem Inv.tiles (F : Inv Y M) (hY : Y ⊆ Xs) (h : ℕ) : ∀ j,
    ∑ e : Ed (h+j), el 1 2 j e • F.m (Ty e) = F.m {y | St h y}
  | 0 => by
    rw [F.starts]
    exact sum_congr rfl fun e _ => by simp [el,Ex]
  | j+1 => by
    rw [← F.tiles hY h j]
    exact F.lower hY j

end Kol.Bc
#print axioms Kol.Bc.Inv.kirchhoff
#print axioms Kol.Bc.Inv.tiles
