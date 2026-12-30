import BandTrans
import AgeGcd
import BreakMove

/-! Reversed copies of bands: padding, decoding and marks of a reflected word
(results/returns/sparse-reversal, "Moving a placement"). -/
namespace Kol.Band
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
variable {a b c d e i j k m n p q s t u v x y z A B U V D : ℕ} {o : Bool} {W : List Bool}

/-- A placement moves through `i` pads and back. -/
lemma climb (hx : 3 ≤ x) (xy : x ≤ y) (hu : 3 ≤ u) (uv : u ≤ v) :
    Match o (n+i) x y u v ↔
      Match o n (left^[i] x) (right^[i] y) (left^[i] u) (right^[i] v) := by
  induction i generalizing n with
  | zero => exact Iff.rfl
  | succ i ih =>
    have := grows hx i
    have := grows hu i
    simp only [Function.iterate_succ_apply']
    rw [show n+(i+1) = n+1+i by omega,ih]
    exact ⟨fun p => p.pad (by omega) (iter_order xy _) (by omega) (iter_order uv _),
      fun p => recover p (by omega) (iter_order xy _) (by omega) (iter_order uv _)⟩

lemma as_pad (hx : 1 ≤ x) (xy : x ≤ y) :
    seg (left x) (right y) = Breaks.pad x.bodd (seg x y) := by
  rw [padded_word hx xy,Breaks.pad,length_seg,← Nat.bodd_add,Nat.add_sub_of_le xy]

lemma unpad_rev (hx : 1 ≤ x) (xy : x ≤ y) (w : seg c e = (seg (left x) (right y)).reverse) :
    ∃ u v, 1 ≤ u ∧ u ≤ v ∧ left u = c ∧ right v = e ∧ seg u v = (seg x y).reverse := by
  rw [as_pad hx xy,Breaks.rev_pad] at w
  have len := congrArg List.length w
  rw [length_seg,Breaks.pad] at len
  simp only [List.length_append,List.length_singleton] at len
  obtain ⟨f,rfl⟩ : ∃ f, e = f+1 := ⟨e-1,by omega⟩
  obtain ⟨u,h1,h2,h3⟩ := Breaks.decode (by omega) w
  have u1 : 1 ≤ u := by
    by_contra! h
    rw [show u = 0 by omega,P_zero] at h1
    omega
  have l : left u = c := by unfold left; omega
  have w' := as_pad u1 (Nat.le_add_right u (seg x y).reverse.length)
  rw [h2,h3,← w,l] at w'
  have len' := congrArg List.length w'
  rw [length_seg,length_seg] at len'
  have := P_mono (Nat.le_add_right u (seg x y).reverse.length)
  have r1 : right (u+(seg x y).reverse.length) = P (u+(seg x y).reverse.length)+1 := rfl
  exact ⟨u,_,u1,Nat.le_add_right _ _,l,by omega,h3⟩

lemma unpads_rev (hx : 3 ≤ x) (xy : x ≤ y) (ce : c ≤ e) :
    seg c e = (seg (left^[i] x) (right^[i] y)).reverse →
    ∃ u v, u ≤ v ∧ left^[i] u = c ∧ right^[i] v = e ∧ seg u v = (seg x y).reverse := by
  induction i generalizing c e with
  | zero => exact fun w => ⟨c,e,ce,rfl,rfl,w⟩
  | succ i ih =>
    intro w
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at w
    have := grows hx i
    obtain ⟨u,v,_,uv,l,r,w'⟩ := unpad_rev (by omega) (iter_order xy i) w
    obtain ⟨u',v',h1,h2,h3,h4⟩ := ih uv w'
    exact ⟨u',v',h1,by rw [Function.iterate_succ_apply',h2,l],
      by rw [Function.iterate_succ_apply',h3,r],h4⟩

lemma leL4 (hx : 4 ≤ x) (h : left^[n] x ≤ left^[n] y) : x ≤ y := by
  by_contra! c
  have h1 := strictL (show 3 ≤ x-1 by omega) (show x-1 < x by omega) n
  have h2 : left^[n] y ≤ left^[n] (x-1) := lm.iterate n (by omega)
  omega

/-- A reverse placement of the seed at `u`, matching `p` mark bits. -/
def Rev (a d p u : ℕ) := Match true p a (a+d) u (u+d)

lemma rev_iff : Rev a d p u ↔ seg u (u+d) = (seg a (a+d)).reverse ∧
    phs p (u+d) = (phs p a).map Bool.not :=
  ⟨fun h => ⟨h.word,h.hist⟩,fun h => ⟨h.1,h.2⟩⟩

/-- A reverse placement inside band `k`. -/
structure InR (a d p k u : ℕ) : Prop where
  lo : L a k ≤ u
  hi : u+d ≤ R a d k
  rev : Rev a d p u

lemma InR.down (h : InR a d q k u) (le : p ≤ q) : InR a d p k u :=
  ⟨h.lo,h.hi,truncate h.rev le⟩

lemma InR.up (ha : 3 ≤ a) (h : InR a d (q+i) k u) :
    Match true q (L a i) (R a d i) (left^[i] u) (right^[i] (u+d)) ∧
      L a (i+k) ≤ left^[i] u ∧ right^[i] (u+d) ≤ R a d (i+k) := by
  have := LL ha k
  have := h.lo
  refine ⟨(climb ha (Nat.le_add_right a d) (by omega) (Nat.le_add_right u d)).mp h.rev,?_,?_⟩
  · rw [Ladd]; exact lm.iterate i h.lo
  · rw [Radd]; exact rm.iterate i h.hi

lemma rev_len (h : Match true q A B U V) : V-U = B-A := by
  have := congrArg List.length h.word
  simpa [orient,length_seg] using this

/-- The reversed band `i` occurs inside band `n`. -/
def Rel (a d i n : ℕ) := In a d n (wd a d i).reverse

lemma InR.rel (ha : 3 ≤ a) (h : InR a d i k u) : Rel a d i (i+k) := by
  rw [← Nat.zero_add i] at h
  obtain ⟨h1,h2,h3⟩ := h.up ha
  have := rev_len h1
  have o := iter_order (Nat.le_add_right u d) i
  have e : left^[i] u+(wd a d i).reverse.length = right^[i] (u+d) := by
    rw [List.length_reverse,wd,length_seg]
    omega
  exact ⟨_,h2,by rw [e]; exact h3,by rw [e]; exact h1.word⟩

/-- Decoding a reversed band. -/
lemma rev_at (ha : 4 ≤ a) (l : L a n ≤ c) (r : c+(R a d i-L a i) ≤ R a d n)
    (w : seg c (c+(R a d i-L a i)) = (wd a d i).reverse) :
    ∃ k u, n = i+k ∧ left^[i] u = c ∧ InR a d i k u := by
  have o := LR a d i
  have le : i ≤ n := by
    by_contra! h
    have := widthLt (d := d) (show 3 ≤ a by omega) h
    omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨u,v,uv,h1,h2,h3⟩ := unpads_rev (by omega) (Nat.le_add_right a d)
    (Nat.le_add_right c _) w
  have len := congrArg List.length h3
  rw [List.length_reverse,length_seg,length_seg] at len
  obtain rfl : v = u+d := by omega
  have lk := LL (show 3 ≤ a by omega) k
  have lo : L a k ≤ u := leL4 (n := i) (by omega) (by rw [← Ladd,h1]; exact l)
  refine ⟨k,u,rfl,h1,lo,leR (n := i) (by rw [← Radd,h2]; exact r),?_⟩
  rw [← Nat.zero_add i]
  refine (climb (by omega) (Nat.le_add_right a d) (by omega) uv).mpr ⟨?_,rfl⟩
  rw [h1,h2]
  exact w

lemma Rel.decode (ha : 4 ≤ a) (h : Rel a d i n) : ∃ k u, n = i+k ∧ InR a d i k u := by
  obtain ⟨c,l,r,w⟩ := h
  rw [List.length_reverse,wd,length_seg] at r w
  obtain ⟨k,u,e,_,h⟩ := rev_at ha l r w
  exact ⟨k,u,e,h⟩

/-- Part of a reflected word. -/
lemma mirror_part (w : seg U V = (seg A B).reverse) (uv : U ≤ V) (l : A ≤ x) (xy : x ≤ y)
    (r : y ≤ B) : seg (U+B-y) (U+B-x) = (seg x y).reverse := by
  have len := congrArg List.length w
  rw [List.length_reverse,length_seg,length_seg] at len
  obtain ⟨c,e,_,_,_,h,h'⟩ := Breaks.shift_piece (s := true) w uv l xy r
  simp only [ite_true] at h'
  rw [show U+B-y = c by omega,show U+B-x = e by omega]
  exact h

/-- Complementary marks spread along a reflected word, in both directions. -/
lemma mirror_marks (w : seg U V = (seg A B).reverse) (uv : U ≤ V) (l : A ≤ x) (r : x ≤ B)
    (n : ℕ) : phs n V = Seeds.flip (phs n A) ↔ phs n (U+B-x) = Seeds.flip (phs n x) := by
  have len := congrArg List.length w
  rw [List.length_reverse,length_seg,length_seg] at len
  induction x, l using Nat.le_induction with
  | base => rw [show U+B-A = V by omega]
  | succ x l ih =>
    refine (ih (by omega)).trans ?_
    have h := mirror_part w uv l (Nat.le_succ x) r
    have e : U+B-x = U+B-(x+1)+1 := by omega
    rw [e,seg_single,seg_single] at h
    rw [e]
    exact reflect_step (List.cons.inj h).1.symm

#print axioms rev_at
#print axioms mirror_marks
end Kol.Band
