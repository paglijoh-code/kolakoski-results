import PalWord
import ForcedBits

/-! parity-palindromes, §1: what the finite checks say about smooth words. -/
namespace Kol.PP
open List DB

lemma scan_spec : ∀ (a : Bool) (w : List Bool), (∀ n ∈ rl (a :: w), n ≤ 2) →
    scan a w = some ((dl (rl (a :: w))).map (· == 2))
  | a, [], _ => by cases a <;> decide
  | a, [b], _ => by cases a <;> cases b <;> decide
  | a, b :: c :: t, h => by
    have pos := rl_head c t
    obtain ⟨n,r,e,n1⟩ := pos
    have i1 := scan_spec b (c :: t)
    have i2 := scan_spec c t
    have dlc (m : ℕ) (z : List ℕ) (hz : z ≠ []) : dl (m :: z) = m :: dl z := by
      simpa using dl_append (p := [m]) hz
    cases a <;> cases b <;> cases c <;>
      simp only [rl_cons _ (_ :: _), head?_cons, Option.some.injEq, reduceCtorEq, ite_true,
        ite_false, e, bump, mem_cons, forall_eq_or_imp] at h i1 i2 ⊢ <;>
      first
        | (exfalso; omega)
        | (rw [scan, i2 h.2]; simp [dlc])
        | (rw [scan, i1 h.2]; simp [dlc])

lemma dh_scan {a : Bool} {w : List Bool} (h : ∀ n ∈ rl (a :: w), n ≤ 2) :
    dh ((dl (rl (a :: w))).map (· == 2)) = Dw (a :: w) := by
  obtain ⟨n,r,e,n1⟩ := rl_head a w
  have n2 := h n (by rw [e]; simp)
  unfold Dw
  rw [e]
  by_cases hr : r = []
  · subst hr
    obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
    · decide
    · decide
  · have d := dl_append (p := [n]) hr
    rw [singleton_append,singleton_append] at d
    obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
    · rw [d]; simp [dh,d1]
    · rw [show d1 (2 :: r) = 2 :: r by simp [d1],d]; simp [dh]

theorem ok_of (n : ℕ) : ∀ {w : List Bool}, Smooth w → ok n w = true := by
  induction n with
  | zero => intro w _; rfl
  | succ n ih =>
    intro w h
    cases w with
    | nil => rfl
    | cons a w =>
      have h0 := h 0
      rw [Function.iterate_zero_apply] at h0
      rw [ok,scan_spec a w h0]
      dsimp only
      rw [dh_scan h0]
      exact ih fun k => by have := h (k+1); rwa [Function.iterate_succ_apply] at this

theorem extR_spec {K : Wd → Wd → Bool} : ∀ (n : ℕ) {x y : Wd} (m : Wd), m.length = n →
    Smooth (x++m) → Smooth (y++m) → extR n x y K = true → K (x++m) (y++m) = true
  | 0,x,y,m,l,_,_,h => by
    obtain rfl := length_eq_zero_iff.1 l
    simpa [extR] using h
  | n+1,x,y,[],l,_,_,_ => by simp at l
  | n+1,x,y,c::m,l,hx,hy,h => by
    have ex : x++c::m = (x++[c])++m := by simp
    have ey : y++c::m = (y++[c])++m := by simp
    rw [ex] at hx ⊢; rw [ey] at hy ⊢
    refine extR_spec n m (by simpa using l) hx hy ?_
    have ox := ok_of 8 (smooth_infix ⟨[],m,by simp⟩ hx : Smooth (x++[c]))
    have oy := ok_of 8 (smooth_infix ⟨[],m,by simp⟩ hy : Smooth (y++[c]))
    rw [extR] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    cases c
    · exact h.1.resolve_left (by rw [ox,oy]; simp)
    · exact h.2.resolve_left (by rw [ox,oy]; simp)

theorem extL_spec {K : Wd → Wd → Bool} : ∀ (n : ℕ) {x y : Wd} (m : Wd), m.length = n →
    Smooth (m.reverse++x) → Smooth (m.reverse++y) → extL n x y K = true →
      K (m.reverse++x) (m.reverse++y) = true
  | 0,x,y,m,l,_,_,h => by
    obtain rfl := length_eq_zero_iff.1 l
    simpa [extL] using h
  | n+1,x,y,[],l,_,_,_ => by simp at l
  | n+1,x,y,c::m,l,hx,hy,h => by
    have ex : (c::m).reverse++x = m.reverse++(c::x) := by simp
    have ey : (c::m).reverse++y = m.reverse++(c::y) := by simp
    rw [ex] at hx ⊢; rw [ey] at hy ⊢
    refine extL_spec n m (by simpa using l) hx hy ?_
    have ox := ok_of 8 (smooth_infix ⟨m.reverse,[],by simp⟩ hx : Smooth (c::x))
    have oy := ok_of 8 (smooth_infix ⟨m.reverse,[],by simp⟩ hy : Smooth (c::y))
    rw [extL] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    cases c
    · exact h.1.resolve_left (by rw [ox,oy]; simp)
    · exact h.2.resolve_left (by rw [ox,oy]; simp)

lemma second_spec {x y r : Wd} {t : Wd × Wd} (ht : t ∈ TS) (r5 : r.length = 5)
    (hx : Smooth (x++t.1++r)) (hy : Smooth (y++t.2++r)) : second x y = false := by
  by_contra h
  rw [Bool.not_eq_false,second,all_eq_true] at h
  have h := h t ht
  have ox := ok_of 8 (smooth_infix ⟨[],r,by simp⟩ hx : Smooth (x++t.1))
  have oy := ok_of 8 (smooth_infix ⟨[],r,by simp⟩ hy : Smooth (y++t.2))
  rw [ox,oy] at h
  simp only [Bool.not_true, Bool.false_or] at h
  exact absurd (extR_spec 5 r r5 hx hy h) (by simp)

lemma go_spec {r : Wd} {t : Wd × Wd} (ht : t ∈ TS) (r5 : r.length = 5) : ∀ (n : ℕ) {x y : Wd}
    (m : Wd), m.length < n → Smooth (x++m++t.1++r) → Smooth (y++m++t.2++r) → go n x y = false
  | 0,_,_,_,l,_,_ => by omega
  | n+1,x,y,[],_,hx,hy => by
    rw [append_nil] at hx hy
    rw [go,second_spec ht r5 hx hy,Bool.false_and]
  | n+1,x,y,c::m,l,hx,hy => by
    have ex : x++c::m = (x++[c])++m := by simp
    have ey : y++c::m = (y++[c])++m := by simp
    rw [ex] at hx; rw [ey] at hy
    have g := go_spec ht r5 n m (by simpa using l) hx hy
    by_contra h
    rw [Bool.not_eq_false,go,Bool.and_eq_true] at h
    have := extR_spec 1 [c] rfl (smooth_infix ⟨[],m++t.1++r,by simp⟩ hx)
      (smooth_infix ⟨[],m++t.2++r,by simp⟩ hy) h.2
    rw [g] at this; exact absurd this (by simp)

/-- Two changes with 5 to 10 common letters between them do not occur. -/
theorem excl_spec {l m r : Wd} {s t : Wd × Wd} (hs : s ∈ TS) (ht : t ∈ TS) (l5 : l.length = 5)
    (m5 : 5 ≤ m.length) (m10 : m.length ≤ 10) (r5 : r.length = 5)
    (hx : Smooth (l++s.1++m++t.1++r)) (hy : Smooth (l++s.2++m++t.2++r)) : False := by
  have h := excl_true
  rw [excl,all_eq_true] at h
  have h := extL_spec 5 (x := s.1) (y := s.2) l.reverse (by simpa using l5)
    (by rw [reverse_reverse]; exact smooth_infix ⟨[],m++t.1++r,by simp⟩ hx)
    (by rw [reverse_reverse]; exact smooth_infix ⟨[],m++t.2++r,by simp⟩ hy) (h s hs)
  rw [reverse_reverse] at h
  obtain ⟨m1,m2,rfl,l1⟩ : ∃ m1 m2, m = m1++m2 ∧ m1.length = 5 :=
    ⟨m.take 5,m.drop 5,(take_append_drop 5 m).symm,by simp; omega⟩
  rw [length_append] at m10
  have h := extR_spec 5 m1 l1 (smooth_infix ⟨[],m2++t.1++r,by simp⟩ hx)
    (smooth_infix ⟨[],m2++t.2++r,by simp⟩ hy) h
  rw [go_spec ht r5 6 m2 (by omega) (by simpa using hx) (by simpa using hy)] at h
  exact absurd h (by simp)

#print axioms excl_spec
end Kol.PP
