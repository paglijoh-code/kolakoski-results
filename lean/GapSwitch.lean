import GapBits
import GapFlanks

/-! changed-flanks: switches of the paired parities, margins and the decoded test at one switch. -/
namespace Kol.Pairs
open List Function
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR
variable {a b c d x y z r q n m N M B i j u v a' b' L T : ℕ} {S : ℕ → ℕ → Prop}

/-! Margins about the changed place. -/

lemma right_gain (h : x+3 ≤ y) : right x+4 ≤ right y := by
  have := SQ.P_add3 x
  have := P_mono h
  unfold right; omega

lemma left_up (hx : 1 ≤ x) (h : x+3 ≤ y) : left x+4 ≤ left y := by
  have := SQ.P_add3 x
  have := P_mono h
  have := le_P x
  unfold left; omega

lemma sum_two (h : k x = true) : P (x+1) = P x+2 := by
  have := P_succ x
  rw [h] at this; exact this
lemma sum_one (h : k x = false) : P (x+1) = P x+1 := by
  have := P_succ x
  rw [h] at this; exact this
lemma sum_ge (x : ℕ) : P x+1 ≤ P (x+1) := by
  have := P_succ x
  have := Kol.val_pos (k x)
  omega

lemma right_twice (x : ℕ) : right (right x)+3 ≤ right (right (x+2)) := by
  have g1 := sum_ge x
  have g2 : P (x+1)+1 ≤ P (x+2) := sum_ge (x+1)
  by_cases w : right x+3 ≤ right (x+2)
  · have := right_gain w; omega
  have e0 : k x = false := by
    by_contra g
    have := sum_two (Bool.eq_true_of_not_eq_false g)
    unfold right at w; omega
  have e1 : k (x+1) = false := by
    by_contra g
    have : P (x+2) = P (x+1)+2 := sum_two (Bool.eq_true_of_not_eq_false g)
    unfold right at w; omega
  have p1 := sum_one e0
  have p2 : P (x+2) = P (x+1)+1 := sum_one e1
  have l1 : k (P x+1) = !x.bodd := by rw [← p1,k_P,Nat.bodd_succ]
  have l2 : k (P x+2) = x.bodd := by
    rw [show P x+2 = P (x+2) by omega,k_P,Nat.bodd_succ,Nat.bodd_succ,Bool.not_not]
  show P (P x+1)+1+3 ≤ P (P (x+2)+1)+1
  rw [show P (x+2)+1 = P x+3 by omega]
  have g3 : P (P x+1)+1 ≤ P (P x+2) := sum_ge (P x+1)
  have g4 : P (P x+2)+1 ≤ P (P x+3) := sum_ge (P x+2)
  rcases Bool.eq_false_or_eq_true x.bodd with o | o
  · rw [o] at l2
    have : P (P x+3) = P (P x+2)+2 := sum_two l2
    omega
  · rw [o] at l1
    have : P (P x+2) = P (P x+1)+2 := sum_two l1
    omega

theorem right_margin (h : k x = true) : ∀ j ≥ 3, right^[j] x+j ≤ right^[j] (x+1) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    show right (right (right x))+3 ≤ right (right (right (x+1)))
    rw [show right (x+1) = right x+2 by have := sum_two h; unfold right; omega]
    exact right_twice _
  | succ j hj ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    have b := SQ.P_add_ge (show right^[j] x+3 ≤ right^[j] x+j by omega)
    have c := SQ.P_add3 (right^[j] x)
    have := P_mono ih
    unfold right at *
    omega

lemma own_margin (hx : 3 ≤ x) (j : ℕ) : left^[j] x+2*j ≤ right^[j] x := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    have := SQ.P_add_ge (show left^[j] x ≤ right^[j] x by omega)
    have := left3' hx j
    have := le_P (left^[j] x)
    change P (left^[j] x)-1+2*(j+1) ≤ P (right^[j] x)+1
    omega

lemma left_twice (hx : 3 ≤ x) : left (left x)+3 ≤ left (left (x+2)) := by
  have g1 := sum_ge x
  have g2 : P (x+1)+1 ≤ P (x+2) := sum_ge (x+1)
  have px := le_P x
  have pl := le_P (P x-1)
  by_cases w : left x+3 ≤ left (x+2)
  · have := left_up (by unfold left; omega) w; omega
  have e0 : k x = false := by
    by_contra g
    have := sum_two (Bool.eq_true_of_not_eq_false g)
    unfold left at w; omega
  have e1 : k (x+1) = false := by
    by_contra g
    have : P (x+2) = P (x+1)+2 := sum_two (Bool.eq_true_of_not_eq_false g)
    unfold left at w; omega
  have p1 := sum_one e0
  have p2 : P (x+2) = P (x+1)+1 := sum_one e1
  have l1 : k (P x-1) = !x.bodd := SQ.k_pred_P (by omega)
  have l2 : k (P x) = x.bodd := k_P x
  show P (P x-1)-1+3 ≤ P (P (x+2)-1)-1
  rw [show P (x+2)-1 = P x+1 by omega]
  have g3 := sum_ge (P x-1)
  have g4 := sum_ge (P x)
  rw [Nat.sub_add_cancel (by omega)] at g3
  rcases Bool.eq_false_or_eq_true x.bodd with o | o
  · rw [o] at l2
    have := sum_two l2
    omega
  · rw [o] at l1
    have := sum_two l1
    rw [Nat.sub_add_cancel (by omega)] at this
    omega

theorem left_margin (hx : 3 ≤ x) (h : k x = true) : ∀ j ≥ 3, left^[j] x+j ≤ left^[j] (x+1) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    show left (left (left x))+3 ≤ left (left (left (x+1)))
    have := le_P x
    rw [show left (x+1) = left x+2 by have := sum_two h; unfold left; omega]
    exact left_twice (by have := left_grows hx; omega)
  | succ j hj ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    have b := SQ.P_add_ge (show left^[j] x+3 ≤ left^[j] x+j by omega)
    have c := SQ.P_add3 (left^[j] x)
    have := P_mono ih
    have := left3' hx j
    have := le_P (left^[j] x)
    unfold left at *
    omega

/-! Letters next to a carried cut. -/

lemma letter_back (h : ∀ i < j, (right^[i] x).bodd = (right^[i] y).bodd) (e : k x = k y) :
    k (right^[j] x) = k (right^[j] y) := by
  induction j with
  | zero => exact e
  | succ j ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    show k (P _+1) = k (P _+1)
    rw [after_letter,after_letter,ih fun i hi => h i (by omega),h j (Nat.lt_succ_self j)]

lemma letter_back' (hx : 3 ≤ x) (hy : 3 ≤ y)
    (h : ∀ i < j, (left^[i] x).bodd = (left^[i] y).bodd) (e : k (x-1) = k (y-1)) :
    k (left^[j] x-1) = k (left^[j] y-1) := by
  induction j with
  | zero => exact e
  | succ j ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    show k (P _-1-1) = k (P _-1-1)
    have := left3' hx j
    have := left3' hy j
    rw [Nat.sub_sub,Nat.sub_sub,before_letter (by omega),before_letter (by omega),
      ih fun i hi => h i (by omega),h j (Nat.lt_succ_self j)]

lemma bodd_mod (h : x%2 = y%2) : x.bodd = y.bodd := by rw [par_two,par_two,h]

/-- The decoded test at a 0→1 switch. The word is the j-fold pad of the two sites before b. -/
theorem test_right (hN : ∀ x ≥ N, x%2 = 1 → k (x-2) = true → k (x-1) = false → k x = true →
      right^[2] x%2 = right^[3] x%2 → Strong x (x+1))
    (b5 : 5 ≤ b) (o : b%2 = 1) (k2 : k (b-2) = true) (k1 : k (b-1) = false) (k0 : k b = false)
    (p : right^[2] b%2 = right^[3] b%2) (hj : 4 ≤ j) (hc : 3 ≤ c)
    (w : seg c (c+(right^[j] b-left^[j] (b-2))) = seg (left^[j] (b-2)) (right^[j] b))
    (y0 : y = c+(right^[j] b-left^[j] (b-2))) (late : right^[j] N < y)
    (ne : k y ≠ k (right^[j] b)) : j ≤ y ∧ Strong (y-j) (y+j) := by
  obtain ⟨e,e3,ec,h⟩ := decode_pads (r := 0) (show 3 ≤ b-2 by omega) (Nat.sub_le b 2) hc j ⟨w,rfl⟩
  rw [Nat.zero_add] at h
  have E := (pads_copy (r := 0) (show 3 ≤ b-2 by omega) (Nat.sub_le b 2) e3 j
    (by rwa [Nat.zero_add])).2
  rw [ec,← y0,show b-(b-2) = 2 by omega] at E
  have l2 := h.letter le_rfl (show b-2 < b by omega)
  have l1 := h.letter (show b-2 ≤ b-1 by omega) (show b-1 < b by omega)
  rw [Nat.sub_self,Nat.add_zero,k2] at l2
  rw [show b-1-(b-2) = 1 by omega,k1] at l1
  have B := (h.sub (Nat.sub_le b 2) le_rfl le_rfl).bits
  rw [show b-(b-2) = 2 by omega] at B
  have par : ∀ i < j, right^[i] (e+2)%2 = right^[i] b%2 := fun i hi =>
    mod_of_phs (r := 0) (bits_right (r := 0+1) (by omega) (by omega) i (truncBits (by omega) B))
  have x0 : k (e+2) = true := by
    by_contra g
    refine ne ?_
    rw [← E]
    exact letter_back (fun i hi => bodd_mod (par i hi))
      ((Bool.eq_false_of_not_eq_true g).trans k0.symm)
  have xN : N ≤ e+2 := by
    by_contra! g
    have := right_mono g.le j
    omega
  have s := hN (e+2) xN ((par 0 (by omega)).trans o) l2 l1 x0
    ((par 2 (by omega)).trans (p.trans (par 3 (by omega)).symm))
  have t := strong_pads (by omega) (Nat.le_succ _) s j
  have m1 := own_margin (show 3 ≤ e+2 by omega) j
  have m2 := right_margin x0 j (by omega)
  rw [E] at m1 m2
  exact ⟨by omega,t.sub (by omega) (by omega) m2⟩

/-- The decoded test at a 1→0 switch, read from the right. -/
theorem test_left (hN : ∀ x ≥ N, x%2 = 0 → k (x-1) = true → k x = false → k (x+1) = true →
      left^[2] x%2 = left^[3] x%2 → Strong (x-1) x)
    (N4 : 4 ≤ N) (b5 : 5 ≤ b) (o : b%2 = 0) (k2 : k (b+1) = true) (k1 : k b = false)
    (k0 : k (b-1) = false) (p : left^[2] b%2 = left^[3] b%2) (hj : 4 ≤ j)
    (w : seg y (y+(right^[j] (b+2)-left^[j] b)) = seg (left^[j] b) (right^[j] (b+2)))
    (late : right^[j] N < y) (ne : k (y-1) ≠ k (left^[j] b-1)) :
    j ≤ y ∧ Strong (y-j) (y+j) := by
  have y3 : 3 ≤ y := by have := right_ge N j; omega
  obtain ⟨e,e3,rfl,h⟩ := decode_pads (r := 0) (show 3 ≤ b by omega) (Nat.le_add_right b 2) y3 j
    ⟨w,rfl⟩
  rw [Nat.zero_add] at h
  have l1 := h.letter le_rfl (show b < b+2 by omega)
  have l2 := h.letter (Nat.le_succ b) (show b+1 < b+2 by omega)
  rw [Nat.sub_self,Nat.add_zero,k1] at l1
  rw [show b.succ-b = 1 by omega,show k b.succ = true from k2] at l2
  have B := h.bits
  have par : ∀ i < j, left^[i] e%2 = left^[i] b%2 := fun i hi =>
    mod_of_phs (r := 0) (bits_left (r := 0+1) (by omega) (by omega) i (truncBits (by omega) B))
  have x0 : k (e-1) = true := by
    by_contra g
    exact ne (letter_back' e3 (by omega) (fun i hi => bodd_mod (par i hi))
      ((Bool.eq_false_of_not_eq_true g).trans k0.symm))
  have xN : N ≤ e := by
    by_contra! g
    have := pads_le g.le j
    omega
  have s := hN e xN ((par 0 (by omega)).trans o) x0 l1 l2
    ((par 2 (by omega)).trans (p.trans (par 3 (by omega)).symm))
  have t := strong_pads (by omega) (Nat.sub_le _ _) s j
  have m1 := own_margin e3 j
  have m2 := left_margin (show 3 ≤ e-1 by omega) x0 j (by omega)
  rw [Nat.sub_add_cancel (by omega)] at m2
  exact ⟨by omega,t.sub (by omega) (by omega) (by omega)⟩

#print axioms test_right
#print axioms test_left
end Kol.Pairs
