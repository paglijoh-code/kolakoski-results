import SeedShrink

/-! A gap of six cannot close. Check the smaller exceptional starts directly. -/
namespace Kol.Seeds
open Kol.ReturnGaps Kol.ReturnPads Kol.RO Kol.PR
variable {x y a b : ℕ}

def Apart (x y : ℕ) := ∀ i : ℕ, right^[i] y < left^[i] x

lemma gap_six (h : y+6 ≤ x) : Apart x y := by
  suffices ∀ i : ℕ, right^[i] y + 6 ≤ left^[i] x from fun i => by have := this i; omega
  intro i
  induction i with
  | zero => exact h
  | succ i ih =>
    have p := P_add3 (right^[i] y)
    have q := P_add3 (right^[i] y+3)
    change P (right^[i] y+3) + 4 ≤ P (right^[i] y+6) at q
    have z := P_mono ih
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    change P (right^[i] y)+1+6 ≤ P (left^[i] x)-1
    omega

def testGap : ℕ → ℕ → ℕ → Bool
  | 0,x,y => decide (y+6 ≤ x)
  | n+1,x,y => decide (y < x) && testGap n (left x) (right y)

lemma check_gap {n : ℕ} (h : testGap n x y = true) : Apart x y := by
  induction n generalizing x y with
  | zero => exact gap_six (by simpa [testGap] using h)
  | succ n ih =>
    simp only [testGap,Bool.and_eq_true,decide_eq_true_eq] at h
    intro i
    cases i with
    | zero => exact h.1
    | succ i => exact ih h.2 i

set_option maxRecDepth 4000 in
theorem rows : Apart (left 10) 10 ∧ Apart (left 11) 11 ∧ Apart (left 12) 13 ∧
    Apart (left 13) 14 ∧ Apart (left 14) 15 := by
  refine ⟨check_gap (n := 7) ?_,check_gap (n := 4) ?_,check_gap (n := 3) ?_,
    check_gap (n := 1) ?_,check_gap (n := 3) ?_⟩ <;> decide +kernel

lemma far (h : 15 ≤ a) : Apart (left a) (a+1) := by
  have t := sub_le_P_sub 15 (a-15)
  rw [Nat.add_sub_of_le h,show P 15 = 23 by decide] at t
  apply gap_six
  unfold left
  have := P_mono h
  rw [show P 15 = 23 by decide] at this
  omega

lemma excluded (ha : 10 ≤ a) (ab : a ≤ b) (hw : b ≤ a+1)
    (other : ¬ (a = 10 ∧ b = 11 ∨ a = 11 ∧ b = 12)) : Apart (left a) b := by
  have aux (h : Apart (left a) (a+1)) : Apart (left a) b :=
    fun i => lt_of_le_of_lt (rm.iterate i hw) (h i)
  by_cases big : 15 ≤ a
  · exact aux (far big)
  have bound : a ≤ 14 := by omega
  interval_cases a
  · rw [show b = 10 by omega]; exact rows.1
  · rw [show b = 11 by omega]; exact rows.2.1
  · exact aux rows.2.2.1
  · exact aux rows.2.2.2.1
  · exact aux rows.2.2.2.2

lemma reduce (h : Twice x y) (hx : 2 ≤ x) (xy : x ≤ y) :
    ∃ a b j, 2 ≤ a ∧ a ≤ b ∧ b ≤ a+1 ∧ Twice a b ∧ left^[j] a ≤ x ∧ y ≤ right^[j] b := by
  induction d : y-x using Nat.strong_induction_on generalizing x y with
  | ind d ih =>
    by_cases small : y ≤ x+1
    · exact ⟨x,y,0,hx,xy,small,h,le_rfl,le_rfl⟩
    obtain ⟨u,v,hu,uv,l,r,w,t⟩ := shrink h hx (by omega)
    obtain ⟨a,b,j,ha,ab,hw,s,lo,hi⟩ := ih (v-u) (by omega) t hu uv rfl
    refine ⟨a,b,j+1,ha,ab,hw,s,?_,?_⟩
    · rw [Function.iterate_succ_apply']; exact (lm lo).trans l
    · rw [Function.iterate_succ_apply']; exact r.trans (rm hi)

lemma short_list (h : Twice x (left x)) (hx : 2 ≤ x) :
    ∃ a b, 2 ≤ a ∧ a ≤ b ∧ Twice a b ∧
      (a ≤ 9 ∨ (a = 10 ∧ b = 11) ∨ (a = 11 ∧ b = 12)) := by
  obtain ⟨a,b,j,ha,ab,hw,s,l,r⟩ := reduce h hx (by unfold left; have := P_gt hx; omega)
  refine ⟨a,b,ha,ab,s,?_⟩
  by_contra! bad
  have z := excluded (by omega) ab hw (by omega) j
  rw [← Function.iterate_succ_apply,Function.iterate_succ_apply'] at z
  exact (not_lt_of_ge ((lm l).trans r)) z

#print axioms rows
#print axioms short_list
end Kol.Seeds
