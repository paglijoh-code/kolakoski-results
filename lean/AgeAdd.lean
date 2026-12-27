import AgeBound

namespace Kol.Ages
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
variable {a b d e i j n m x y z : ℕ}
variable {h g u v : ℕ}

structure Place (a d i y : ℕ) : Prop where
  lo : L a i ≤ y
  hi : y+d ≤ R a d i
  word : seg a (a+d) = seg y (y+d)
  bits : ∀ n, phs n a = phs n y

def HasAge (a d i : ℕ) := ∃ y, Place a d i y
def Unique (a d : ℕ) := ∀ ⦃i x y⦄, Place a d i x → Place a d i y → x = y
def delta (a x i : ℕ) := P^[i] x - P^[i] a

lemma base (a d : ℕ) : Place a d 0 a := ⟨le_rfl,le_rfl,rfl,fun _ => rfl⟩
lemma LL (ha : 3 ≤ a) (i : ℕ) : a+i ≤ L a i := grows (by omega) i
lemma LR (a d i : ℕ) : L a i ≤ R a d i := iter_order (by omega) i
lemma center (a d i : ℕ) : L a i ≤ P^[i] a ∧ P^[i] a ≤ R a d i := by
  induction i with
  | zero => exact ⟨le_rfl,Nat.le_add_right _ _⟩
  | succ i ih =>
    rw [Ls,Rs,Function.iterate_succ_apply']
    have l := P_mono ih.1
    have r := P_mono ih.2
    unfold left right
    omega

lemma translatePoint (s : Whole a b d) (l : a ≤ x) (r : x ≤ b) :
    P (x+d) = P x+(P (a+d)-P a) := by
  have p := P_eq_add l
  have q := P_eq_add (show a+d ≤ x+d by omega)
  rw [← ((s 0).inner le_rfl l r).eq] at q
  have := P_mono (show a ≤ a+d by omega)
  omega

structure Move (a d h x i : ℕ) : Prop where
  lo : L a (i+h) ≤ L a i + delta a x i
  hi : R a d i + delta a x i ≤ R a d (i+h)
  all : Whole (L a i) (R a d i) (delta a x i)

lemma deltaStep (ax : a ≤ x) (s : Whole (L a i) (R a d i) (delta a x i)) :
    delta a x (i+1) = P (L a i+delta a x i)-P (L a i) := by
  have q := translatePoint s (center a d i).1 (center a d i).2
  rw [show P^[i] a + delta a x i = P^[i] x from Nat.add_sub_of_le (P_iter_mono i ax)] at q
  unfold delta at q ⊢
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply',q]
  omega

theorem moves (ha : 3 ≤ a) (hh : 0 < h) (p : Place a d h x) (i : ℕ) :
    Move a d h x i := by
  have ax : a < x := by have := LL ha h; have := p.lo; omega
  induction i with
  | zero =>
    have e : a+delta a x 0 = x := Nat.add_sub_of_le ax.le
    have f : a+d+delta a x 0 = x+d := by omega
    refine ⟨?_,?_,fun n => ⟨by unfold delta; simp; omega,?_,?_⟩⟩
    · rw [Nat.zero_add]; change L a h ≤ a+delta a x 0; rw [e]; exact p.lo
    · rw [Nat.zero_add]; change a+d+delta a x 0 ≤ _
      rw [f]; exact p.hi
    · change seg a (a+d) = seg (a+delta a x 0) (a+d+delta a x 0)
      rw [e,f,p.word]
    · change phs n a = phs n (a+delta a x 0)
      rw [e,p.bits n]
  | succ i ih =>
    have li := LL ha i
    have lh := LL ha (i+h)
    have pl := le_P (L a i)
    have l := P_mono ih.lo
    have r := P_mono ih.hi
    have z := deltaStep ax.le ih.all
    have q := translatePoint ih.all (LR a d i) le_rfl
    have w := P_mono (show L a i ≤ L a i+delta a x i by omega)
    refine ⟨?_,?_,?_⟩
    · rw [show i+1+h = i+h+1 by omega,Ls,Ls]; unfold left; omega
    · rw [show i+1+h = i+h+1 by omega,Rs,Rs]; unfold right; omega
    · intro n
      obtain ⟨u,s,_,eq,_⟩ := one (by omega) (LR a d i) (ih.all (n+1))
      unfold right at eq
      rw [Ls,Rs,show delta a x (i+1) = u by omega]
      exact s

theorem point (ha : 3 ≤ a) (hh : 0 < h) (p : Place a d h x)
    (lo : L a i ≤ y) (hi : y ≤ R a d i) (n : ℕ) :
    P^[n] (y+delta a x i) = P^[n] y + delta a x (i+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have inside (k : ℕ) : L a (i+k) ≤ P^[k] y ∧ P^[k] y ≤ R a d (i+k) := by
      induction k with
      | zero => exact ⟨lo,hi⟩
      | succ k ik =>
        rw [← Nat.add_assoc,Ls,Rs,Function.iterate_succ_apply']
        have l := P_mono ik.1
        have r := P_mono ik.2
        unfold left right; omega
    have t := (moves ha hh p (i+n)).all
    have ax := (Nat.le_add_right a h).trans ((LL ha h).trans p.lo)
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,← Nat.add_assoc,
      deltaStep ax t,translatePoint t (inside n).1 (inside n).2]

lemma plus (ha : 3 ≤ a) (hh : 0 < h) (p : Place a d h x) (q : Place a d i y) :
    Place a d (i+h) (y+delta a x i) := by
  have t := moves ha hh p i
  have z := fun n => (t.all n).inner q.lo (Nat.le_add_right y d) q.hi
  have l := t.lo
  have r := t.hi
  have u := q.lo
  have v := q.hi
  refine ⟨by omega,by omega,?_,fun n => (q.bits n).trans (z n).bits⟩
  rw [show y+delta a x i+d = y+d+delta a x i by omega,q.word,(z 0).eq]

theorem additive (ha : 3 ≤ a) (s : HasAge a d i) (t : HasAge a d h) : HasAge a d (i+h) := by
  by_cases hh : 0 < h
  · obtain ⟨x,p⟩ := t
    obtain ⟨y,q⟩ := s
    exact ⟨_,plus ha hh p q⟩
  rwa [show h = 0 by omega,Nat.add_zero]

#print axioms additive
#print axioms point
end Kol.Ages
