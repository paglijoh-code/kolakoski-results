import FiveTurn
import EndTwo
import MaxList

/-! ordinary-strip-tests: later copies across two, three or four expansions
(results/returns/ordinary-strip-tests). -/
namespace Kol.StripTest
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.EndsTest
open Kol.Pairs
variable {a b c x y z r t n m N L j : ℕ}

/-- For arbitrarily large cuts x the word from x to P^m(x)+L has a later copy. -/
def Test (m L : ℕ) := ∀ N, ∃ x ≥ N, Hit 0 x (P^[m] x+L)
/-- The same with the smaller end λ^m(x). -/
def TestL (m : ℕ) := ∀ N, ∃ x ≥ N, Hit 0 x (left^[m] x)

lemma left_monotone : Monotone left := fun _ _ h => Kol.Place.left_mono h
lemma right_monotone : Monotone right := fun _ _ h => Kol.Place.right_mono h

/-- Removing levels until the parent has width zero or one. -/
theorem descend (n : ℕ) : ∀ x z r, z-x ≤ n → 2 ≤ x → x ≤ z → Hit r x z →
    ∃ j a b, 2 ≤ a ∧ (b = a ∨ b = a+1) ∧ Hit (r+j) a b ∧ left^[j] a ≤ x ∧ z ≤ right^[j] b := by
  induction n with
  | zero =>
    intro x z r w x2 xz h
    exact ⟨0,x,z,x2,by omega,h,le_rfl,le_rfl⟩
  | succ n ih =>
    intro x z r w x2 xz h
    by_cases s : z ≤ x+1
    · exact ⟨0,x,z,x2,by omega,h,le_rfl,le_rfl⟩
    obtain ⟨u,v,d⟩ := decoded_ex (x := x) (z := z) (by omega)
    obtain ⟨uv,e⟩ := reduce (r := r) (by omega) (by omega) d
    have hf := d.first
    have hn := d.next
    have hl := d.last
    have pn := P_next u
    have u2 : 2 ≤ u := by
      by_contra! g
      have := P_mono (show u+1 ≤ 2 by omega)
      rw [show P 2 = 3 by decide] at this
      omega
    have wd : v-u ≤ n := by
      by_cases g : v ≤ u
      · omega
      have := d.prev (v-1) (by omega)
      have := SQ.P_add_ge (show u ≤ v-1 by omega)
      omega
    obtain ⟨j,a,b,a2,ab,q,l,l'⟩ := ih u v (r+1) wd u2 uv (e.mp h)
    refine ⟨j+1,a,b,a2,ab,by rwa [show r+(j+1) = r+1+j by omega],?_,?_⟩
    · rw [Function.iterate_succ_apply']
      have := P_mono l
      unfold left at *
      omega
    · rw [Function.iterate_succ_apply']
      have := P_mono l'
      unfold right at *
      omega

lemma left_two (a2 : 2 ≤ a) (j : ℕ) : 2 ≤ left^[j] a := by
  have := (left_monotone.iterate j) a2
  rwa [Function.iterate_fixed (show left 2 = 2 by decide)] at this

lemma width (a2 : 2 ≤ a) (ab : a ≤ b) (h : b ≤ a+1) (j : ℕ) : right^[j] b+2 ≤ left^[j] a+3*2^j := by
  induction j with
  | zero => rw [pow_zero]; simp only [Function.iterate_zero_apply]; omega
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ]
    have := P_sub_le (pads_le ab j)
    have := le_P (left^[j] a)
    have := left_two a2 j
    have := Nat.one_le_two_pow (n := j)
    have : right (right^[j] b) = P (right^[j] b)+1 := rfl
    have : left (left^[j] a) = P (left^[j] a)-1 := rfl
    omega

/-- A gap of width six never closes. -/
lemma gone (h : right^[t] x+6 ≤ left^[t] y) (l : t ≤ j) : right^[j] x+6 ≤ left^[j] y := by
  induction j, l using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have := P_growth (show right^[j] x ≤ left^[j] y by omega)
    change P (right^[j] x)+1+6 ≤ P (left^[j] y)-1
    omega

/-- The copies force parents of unbounded depth that reach their own image. -/
theorem parents (hm : 1 ≤ m) (h : TestL m) (J : ℕ) : ∃ j ≥ J, ∃ a b, 2 ≤ a ∧ (b = a ∨ b = a+1) ∧
    Hit j a b ∧ left^[j] (left^[m] a) ≤ right^[j] b := by
  obtain ⟨x,l,hx⟩ := h (9*2^J+9)
  have g := P_growth (Nat.zero_le x)
  rw [show P 0 = 0 by decide] at g
  have far := left_iter_ge (show 3 ≤ left x by unfold left; omega) (m-1)
  rw [← Function.iterate_succ_apply,Nat.succ_eq_add_one,Nat.sub_add_cancel hm] at far
  have e : left x = P x-1 := rfl
  obtain ⟨j,a,b,a2,ab,q,lo,hi⟩ := descend _ x (left^[m] x) 0 le_rfl (by omega) (by omega) hx
  refine ⟨j,?_,a,b,a2,ab,by rwa [Nat.zero_add] at q,?_⟩
  · by_contra! s
    have w := width a2 (show a ≤ b by omega) (by omega) j
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) s.le
    omega
  · rw [← Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply]
    exact ((left_monotone.iterate m) lo).trans hi

lemma left_shift (h : 1 ≤ a) (l : a ≤ c) : left a+(c-a) ≤ left c := by
  have := SQ.P_add_ge l
  have := le_P a
  unfold left
  omega

lemma absurd_gap (h : right^[t] y+6 ≤ left^[t] z) (l : t ≤ j) (by' : b ≤ y) (cz : z ≤ c)
    (g : left^[j] c ≤ right^[j] b) : False := by
  have := gone h l
  have := (right_monotone.iterate j) by'
  have := (left_monotone.iterate j) cz
  omega

lemma absurd_far (h : b+6 ≤ c) (g : left^[j] c ≤ right^[j] b) : False :=
  absurd_gap (t := 0) h (Nat.zero_le j) le_rfl le_rfl g

lemma pad_hit (h : Hit (r+1) a b) (a1 : 1 ≤ a) (ab : a ≤ b) : Hit r (left a) (right b) :=
  (hit_pad a1 ab).mpr h

/-- Two expansions reach only parents whose pads cover cut 5. -/
theorem two_supply (h : TestL 2) : Supply 5 5 := by
  rw [← hit_supply le_rfl]
  intro r
  obtain ⟨j,hj,a,b,a2,ab,q,g⟩ := parents (by omega) h (r+6)
  have a5 : a ≤ 5 := by
    by_contra! s
    change left^[j] (left (left a)) ≤ _ at g
    rcases (show a = 6 ∨ a = 7 ∨ 8 ≤ a by omega) with rfl | rfl | s
    · exact absurd_gap (t := 6) (y := 7) (z := 11) (by decide +kernel) (by omega) (by omega)
        (by decide +kernel) g
    · exact absurd_gap (t := 1) (y := 8) (z := 13) (by decide +kernel) (by omega) (by omega)
        (by decide +kernel) g
    · have e := left_shift (by omega) s
      rw [show left 8 = 11 by decide +kernel] at e
      have f := left_shift (by omega) (show 11 ≤ left a by omega)
      rw [show left 11 = 16 by decide +kernel] at f
      exact absurd_far (by omega) g
  have q := q.weaken (show r+2 ≤ j by omega)
  have q2 : a ≤ b := by omega
  interval_cases a
  · have p := pad_hit (pad_hit q (by omega) q2) (by decide) (by
      have := right_monotone q2; exact le_trans (by decide) this)
    refine p.sub (by decide) le_rfl ?_
    exact le_trans (by decide) (right_monotone (right_monotone q2))
  · have p := pad_hit (q.weaken (show r+1 ≤ r+2 by omega)) (by omega) q2
    exact p.sub (by decide) le_rfl (le_trans (by decide) (right_monotone q2))
  · have p := pad_hit (q.weaken (show r+1 ≤ r+2 by omega)) (by omega) q2
    exact p.sub (by decide) le_rfl (le_trans (by decide) (right_monotone q2))
  · exact (q.weaken (by omega)).sub le_rfl le_rfl q2

theorem three_supply (h : TestL 3) : Supply 4 5 := by
  rw [← hit_supply (by omega)]
  intro r
  obtain ⟨j,hj,a,b,a2,ab,q,g⟩ := parents (by omega) h (r+6)
  change left^[j] (left (left (left a))) ≤ _ at g
  have a4 : a ≤ 4 := by
    by_contra! s
    rcases (show a = 5 ∨ 6 ≤ a by omega) with rfl | s
    · exact absurd_gap (t := 1) (y := 6) (z := 11) (by decide +kernel) (by omega) (by omega)
        (by decide +kernel) g
    · have e := left_shift (by omega) s
      rw [show left 6 = 8 by decide +kernel] at e
      have f := left_shift (by omega) (show 8 ≤ left a by omega)
      rw [show left 8 = 11 by decide +kernel] at f
      have f' := left_shift (by omega) (show 11 ≤ left (left a) by omega)
      rw [show left 11 = 16 by decide +kernel] at f'
      exact absurd_far (by omega) g
  have q := q.weaken (show r+2 ≤ j by omega)
  have q2 : a ≤ b := by omega
  interval_cases a
  · have p := pad_hit (pad_hit q (by omega) q2) (by decide) (by
      have := right_monotone q2; exact le_trans (by decide) this)
    refine p.sub (by decide) (by omega) ?_
    exact le_trans (by decide) (right_monotone (right_monotone q2))
  · have p := pad_hit (q.weaken (show r+1 ≤ r+2 by omega)) (by omega) q2
    exact p.sub (by decide) (by omega) (le_trans (by decide) (right_monotone q2))
  · rcases ab with rfl | rfl
    · exact (absurd_gap (t := 6) (y := 4) (z := 8) (by decide +kernel) (by omega) (by omega)
        (by decide +kernel) g).elim
    · exact q.weaken (by omega)

theorem four_recurrent (h : TestL 4) : TailRec := by
  have s : Supply 2 2 := by
    rw [← hit_supply le_rfl]
    intro r
    obtain ⟨j,hj,a,b,a2,ab,q,g⟩ := parents (by omega) h (r+6)
    change left^[j] (left (left (left (left a)))) ≤ _ at g
    have a4 : a ≤ 2 := by
      by_contra! s
      rcases (show a = 3 ∨ 4 ≤ a by omega) with rfl | s
      · exact absurd_gap (t := 6) (y := 4) (z := 8) (by decide +kernel) (by omega) (by omega)
          (by decide +kernel) g
      · have e := left_shift (by omega) s
        rw [show left 4 = 5 by decide +kernel] at e
        have f := left_shift (by omega) (show 5 ≤ left a by omega)
        rw [show left 5 = 6 by decide +kernel] at f
        have f' := left_shift (by omega) (show 6 ≤ left (left a) by omega)
        rw [show left 6 = 8 by decide +kernel] at f'
        have f'' := left_shift (by omega) (show 8 ≤ left (left (left a)) by omega)
        rw [show left 8 = 11 by decide +kernel] at f''
        exact absurd_far (by omega) g
    obtain rfl : a = 2 := by omega
    exact (q.weaken (by omega)).sub le_rfl le_rfl (by omega)
  intro a b a2 ab N
  obtain ⟨d,l,e⟩ := allTail (forwardTwo.mp s) a2 ab 0 N
  exact ⟨a+d,b+d,by omega,by omega,e.eq.symm⟩

lemma P_iter_left (hx : 3 ≤ x) (m : ℕ) : P^[m] x+1 ≤ left^[m] x+2^m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ]
    have g := left_iter_ge hx m
    have h := le_P (left^[m] x)
    have e : left (left^[m] x) = P (left^[m] x)-1 := rfl
    rcases le_total (left^[m] x) (P^[m] x) with l | l
    · have := P_sub_le l
      omega
    · have := P_mono l
      have := Nat.one_le_two_pow (n := m)
      omega

/-- Once the image is met, the overlap grows by two at each step. -/
lemma surplus (h : left^[t] y ≤ right^[t] x) (i : ℕ) :
    left^[t+i] y+2*i ≤ right^[t+i] x ∨ left^[t+i] y = 0 := by
  induction i with
  | zero => exact Or.inl h
  | succ i ih =>
    rw [← Nat.add_assoc,Function.iterate_succ_apply',Function.iterate_succ_apply']
    rcases ih with ih | ih
    · have := SQ.P_add_ge (show left^[t+i] y ≤ right^[t+i] x by omega)
      have e : left (left^[t+i] y) = P (left^[t+i] y)-1 := rfl
      have f : right (right^[t+i] x) = P (right^[t+i] x)+1 := rfl
      omega
    · right; rw [ih]; decide

/-- A supplied interval that meets its image gives the copies with any fixed offset. -/
theorem of_contact (s : Supply a b) (a3 : 3 ≤ a) (ab : a ≤ b)
    (h : left^[t] (left^[m] a) ≤ right^[t] b) (L : ℕ) : Test m L := by
  intro N
  have n3 := left_iter_ge a3 m
  have pos := Nat.one_le_two_pow (n := m)
  have big := left_iter_ge a3 (t+(N+L+2^m))
  have w := P_iter_left (show 3 ≤ left^[t+(N+L+2^m)] a by omega) m
  have q : Hit 0 (left^[t+(N+L+2^m)] a) (right^[t+(N+L+2^m)] b) :=
    (full_test a3 ab _ 0).mpr ((hit_supply ab).mpr s _)
  have u := surplus h (N+L+2^m)
  have p := left_iter_ge (show 3 ≤ left^[m] a by omega) (t+(N+L+2^m))
  have com (T : ℕ) : left^[m] (left^[T] a) = left^[T] (left^[m] a) := by
    rw [← Function.iterate_add_apply,← Function.iterate_add_apply,Nat.add_comm]
  rw [com] at w
  refine ⟨left^[t+(N+L+2^m)] a,by omega,q.sub le_rfl ?_ ?_⟩
  · have := (show ∀ m x, x ≤ P^[m] x from fun m x => le_P_iter m x) m (left^[t+(N+L+2^m)] a)
    omega
  · omega

lemma test_left (h : Test m L) : TestL m := by
  intro N
  obtain ⟨x,l,q⟩ := h (N+3)
  have g := left_iter_ge (show 3 ≤ x by omega) m
  refine ⟨x,by omega,q.sub le_rfl (by omega) ?_⟩
  have : ∀ m, left^[m] x ≤ P^[m] x := by
    intro m
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact (Nat.sub_le _ _).trans (P_mono ih)
  have := this m
  omega

/-- Two expansions: the test holds exactly when the empty cut 5 has supply. -/
theorem two (L : ℕ) : (Test 2 L ↔ Supply 5 5) ∧ (TestL 2 ↔ Supply 5 5) := by
  have f (s : Supply 5 5) (L) : Test 2 L :=
    of_contact (t := 4) s (by omega) le_rfl (by decide +kernel) L
  exact ⟨⟨fun h => two_supply (test_left h),fun s => f s L⟩,
    two_supply,fun s => test_left (f s 0)⟩

/-- Three expansions: the test holds exactly when [4,5] has supply. -/
theorem three (L : ℕ) : (Test 3 L ↔ Supply 4 5) ∧ (TestL 3 ↔ Supply 4 5) := by
  have f (s : Supply 4 5) (L) : Test 3 L :=
    of_contact (t := 4) s (by omega) (by omega) (by decide +kernel) L
  exact ⟨⟨fun h => three_supply (test_left h),fun s => f s L⟩,
    three_supply,fun s => test_left (f s 0)⟩

/-- Four expansions: the test holds exactly when the tail from site 3 is recurrent. -/
theorem four (L : ℕ) : (Test 4 L ↔ TailRec) ∧ (TestL 4 ↔ TailRec) := by
  have f (s : TailRec) (L) : Test 4 L := by
    intro N
    have l := le_P_iter 4 (N+2)
    exact ⟨N+2,by omega,(hit_supply (by omega)).mpr
      (Strong.forward (Five.tail_strong s (by omega) (by omega))) 0⟩
  exact ⟨⟨fun h => four_recurrent (test_left h),fun s => f s L⟩,
    four_recurrent,fun s => test_left (f s 0)⟩

#print axioms two
#print axioms three
#print axioms four
end Kol.StripTest
