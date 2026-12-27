import NearRoute

/-! The short moves from a neighbour of a hit to one of cuts 2 through 7. -/
namespace Kol.Near
open Kol.ReturnGaps Kol.Seeds

def Listed (r x : ℕ) := x = r-2 ∨ x = r-1 ∨ x = r+1 ∨ (x = r+2 ∧ k r = false)

variable {r x y u v : ℕ}

lemma back_word (a : x ≤ y) (b : u ≤ v) (t : seg x y = seg u v) (h : EqCol y v) :
    EqCol x u := by
  intro n
  have e := h n
  rw [← Bf_seg n a,← Bf_seg n b,t] at e
  simpa only [Binvf_Bf] using congrArg (Binvf (seg u v)) e

lemma front_word (a : x ≤ y) (b : u ≤ v) (t : seg x y = seg u v) (h : EqCol x u) :
    EqCol y v := by
  intro n
  rw [← Bf_seg n a,← Bf_seg n b,t,h n]

lemma skip_first (h : x < y) :
    seg (right x) (P y) = (E x.bodd (seg x y)).tail := by
  rw [E_seg h.le,seg_cons (RO.P_lt_iff.mpr h)]
  rfl

lemma skip_last (h : x < y) :
    seg (P x) (left y) = (E x.bodd (seg x y)).dropLast := by
  have l := RO.P_lt_iff.mpr h
  have t : seg (P x) (P y) = seg (P x) (P y-1) ++ [k (P y-1)] := by
    rw [← seg_snoc (by omega),Nat.sub_add_cancel (by omega)]
  rw [E_seg h.le,t,List.dropLast_concat]
  rfl

lemma two_back (hr : 5 ≤ r) (e : EqCol r 3) :
    ∃ j f a, j ≤ 2 ∧ Good j f ∧ 2 ≤ a ∧ a ≤ 7 ∧ EqCol (f (r-2)) a := by
  have p : EqCol (P r) 5 := mid.same (by omega) (by decide : 2 ≤ 3) e
  have q : EqCol (P (P r)) 7 := mid.same (by have := le_P r; omega) (by decide : 2 ≤ 5) p
  have odd : r.bodd = true := first (e 1)
  have odd' : (P r).bodd = true := first (p 1)
  have b : (r-2).bodd = true := by
    rw [← Nat.sub_add_cancel (by omega : 2 ≤ r)] at odd
    simpa [Nat.bodd_succ] using odd
  have l : right (r-2) ≤ P r := RO.P_lt_iff.mpr (by omega)
  have a := skip_first (show r-2 < r by omega)
  have t : seg (r-2) r = [k (r-2),k (r-1)] := by
    rw [seg_cons (by omega),show r-2+1 = r-1 by omega,seg_cons (by omega),
      Nat.sub_add_cancel (by omega),seg_self]
  rw [t,b] at a
  cases h : k (r-2) <;> cases j : k (r-1) <;> rw [h,j] at a
  · exact ⟨1,right,4,by decide,high,by decide,by decide,back_word (v := 5) l (by decide) a p⟩
  · exact ⟨1,right,3,by decide,high,by decide,by decide,back_word (v := 5) l (by decide) a p⟩
  · change seg (right (r-2)) (P r) = [true,false] at a
    have len := congrArg List.length a
    rw [length_seg,show [true,false].length = 2 by rfl] at len
    have f : (right (r-2)).bodd = true := by
      rw [show P r = right (r-2)+2 by omega] at odd'
      simpa [Nat.bodd_succ] using odd'
    have z := skip_first (show right (r-2) < P r by omega)
    rw [a,f] at z
    exact ⟨2,right ∘ right,5,by decide,high.comp high,by decide,by decide,
      back_word (v := 7) (y := P (P r)) (RO.P_lt_iff.mpr (show right (r-2) < P r by omega)) (by decide) z q⟩
  · exact ⟨1,right,2,by decide,high,by decide,by decide,back_word (v := 5) l (by decide) a p⟩

theorem short (hr : 5 ≤ r) (e : EqCol r 3) (h : Listed r x) :
    ∃ j f a, j ≤ 2 ∧ Good j f ∧ 2 ≤ a ∧ a ≤ 7 ∧ EqCol (f x) a := by
  have p : EqCol (P r) 5 := mid.same (by omega) (by decide : 2 ≤ 3) e
  rcases h with rfl|rfl|rfl|⟨rfl,k1⟩
  · exact two_back hr e
  · have z := P_succ (r-1)
    rw [Nat.sub_add_cancel (by omega)] at z
    cases c : k (r-1) <;> rw [c] at z
    · refine ⟨1,right,5,by decide,high,by decide,by decide,?_⟩
      rwa [show right (r-1) = P r from z.symm]
    · refine ⟨1,right,4,by decide,high,by decide,by decide,?_⟩
      rw [show right (r-1) = left r by unfold left right; change P r = _ + 2 at z; omega]
      exact low.same (by omega) (by decide : 2 ≤ 3) e
  · have z := P_succ r
    cases c : k r <;> rw [c] at z
    · refine ⟨1,left,5,by decide,low,by decide,by decide,?_⟩
      rwa [show left (r+1) = P r by unfold left; change P (r+1) = _ + 1 at z; omega]
    · refine ⟨1,left,6,by decide,low,by decide,by decide,?_⟩
      rw [show left (r+1) = right r by unfold left right; change P (r+1) = _ + 2 at z; omega]
      exact high.same (by omega) (by decide : 2 ≤ 3) e
  · have odd : r.bodd = true := first (e 1)
    have a := skip_last (show r < r+2 by omega)
    rw [seg_cons (show r < r+2 by omega),seg_single,k1,odd] at a
    have l : P r ≤ left (r+2) := by
      have := RO.P_lt_iff.mpr (show r < r+2 by omega)
      unfold left; omega
    cases c : k (r+1) <;> rw [c] at a
    · exact ⟨1,left,6,by decide,low,by decide,by decide,front_word (u := 5) l (by decide) a p⟩
    · exact ⟨1,left,7,by decide,low,by decide,by decide,front_word (u := 5) l (by decide) a p⟩

#print axioms short
end Kol.Near
