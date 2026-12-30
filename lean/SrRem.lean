import SrCross
import SrTower
import CxSmooth
import ColBounds
import ScaleMass

/-! short-returns: the remark "why 22" of Section 3 and the length bounds (1.2)–(1.4). -/
namespace Kol.Sr
open Kol.FG Kol.Od

/-- The change of the last entry. -/
def flipLast (s : List Bool) : List Bool := s.take 3++(s.drop 3).map (!·)

/-- The lengths L₀, L₁, L₂, L₃ of 22 are 2, 4, 6, 9 for all first letters. -/
theorem lengths_22 (a b c e : Bool) : (List.range 4).map (Ln val [true,true] [a,b,c,e]) = [2,4,6,9] := by
  revert a b c e; decide

lemma four_form {s : List Bool} (h : s.length = 4) : ∃ a b c e, s = [a,b,c,e] := by
  rcases s with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨e,_ | ⟨f,s⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨a,b,c,e,rfl⟩

/-- Crossing 22 changes exactly the fourth entry of every column of height 4. -/
theorem cross_22 {s : List Bool} (h : s.length = 4) : Od.g val [true,true] s = flipLast s := by
  obtain ⟨a,b,c,e,rfl⟩ := four_form h
  revert a b c e; decide

/-- The change of the last entry commutes with every crossing. -/
theorem flip_comm (w : List Bool) {s : List Bool} (h : s.length = 4) :
    Od.g val w (flipLast s) = flipLast (Od.g val w s) := by
  obtain ⟨a,b,c,e,rfl⟩ := four_form h
  have p : ([a,b,c,e] : List Bool) = [a,b,c]++[e] := rfl
  have q : flipLast [a,b,c,e] = [a,b,c]++[!e] := rfl
  have l : (Od.g val w [a,b,c]).length = 3 := Od.length_g (v := val) _ _
  rw [q,p,g_snoc,g_snoc,flipLast,List.take_append_of_le_length l.ge,List.take_of_length_le l.le,
    List.drop_append_of_le_length l.ge,List.drop_of_length_le l.le]
  simp

lemma flip_length {s : List Bool} (h : s.length = 4) : (flipLast s).length = 4 := by
  simp [flipLast,h]
lemma flip_flip {s : List Bool} (h : s.length = 4) : flipLast (flipLast s) = s := by
  obtain ⟨a,b,c,e,rfl⟩ := four_form h
  revert a b c e; decide

/-- **Remark (why 22)**: for a word cut into runs, crossing it and crossing the word without the
runs 22 differ by the change of the fourth entry exactly when the number of runs 22 is odd. -/
theorem delete_22 (rs : List (List Bool)) : ∀ {s : List Bool}, s.length = 4 →
    Od.g val rs.flatten s = if Odd (rs.count [true,true]) then
      flipLast (Od.g val (rs.filter (· != [true,true])).flatten s)
      else Od.g val (rs.filter (· != [true,true])).flatten s := by
  induction rs with
  | nil => intro s _; simp
  | cons r rs ih =>
    intro s h
    rw [List.flatten_cons,g_append]
    by_cases e : r = [true,true]
    · subst e
      rw [cross_22 h,ih (flip_length h),flip_comm _ h,List.count_cons_self]
      have l : (Od.g val (rs.filter (· != [true,true])).flatten s).length = 4 := (Od.length_g (v := val) _ _).trans h
      have f : ([true,true]::rs).filter (· != [true,true]) = rs.filter (· != [true,true]) := by simp
      rw [f]
      by_cases o : Odd (rs.count [true,true])
      · rw [ite_eq_left o,ite_eq_right (by simpa [parity_simps] using o),flip_flip l]
      · rw [ite_eq_right o,ite_eq_left (by simpa [parity_simps] using o)]
    · have f : (r::rs).filter (· != [true,true]) = r::rs.filter (· != [true,true]) := by simp [e]
      rw [f,List.flatten_cons,g_append,List.count_cons_of_ne e,ih ((Od.length_g (v := val) _ _).trans h)]

/-- The remark for the runs of a word U. -/
theorem delete_runs_22 (U : List Bool) {s : List Bool} (h : s.length = 4) :
    Od.g val U s = if Odd ((U.splitBy (· == ·)).count [true,true]) then
      flipLast (Od.g val ((U.splitBy (· == ·)).filter (· != [true,true])).flatten s)
      else Od.g val ((U.splitBy (· == ·)).filter (· != [true,true])).flatten s := by
  have := delete_22 (U.splitBy (· == ·)) h
  rwa [List.flatten_splitBy] at this

/-- **(1.4)**, the sharper form. -/
theorem length_bound {t : List Bool} (h : t ≠ []) :
    (Lty t:ℝ)+3/2 ≤ 5/2*(5/3)^(t.length-1) := by
  induction t using List.reverseRecOn with
  | nil => exact (h rfl).elim
  | append_singleton t c ih =>
    by_cases e : t = []
    · subst e; norm_num [Lty,Wty,W,Wf]
    · have a := ih e
      have b : 3*(valsum (Wty t):ℝ) ≤ 5*(Wty t).length+2 := by
        exact_mod_cast Kol.Columns.Balance.thirds _ (smooth_Wty e)
      obtain ⟨n,hn⟩ : ∃ n, t.length = n+1 := ⟨t.length-1,by have := List.length_pos_iff.2 e; omega⟩
      rw [Lty_snoc e,List.length_append,List.length_singleton,Nat.add_sub_cancel,hn,pow_succ]
      rw [hn,Nat.add_sub_cancel] at a
      unfold Lty at a
      linarith
/-- **(1.4)**: L_n(v) ≤ 4(5/3)ⁿ. -/
theorem one_four {n : ℕ} {v : List Bool} (h : v ∈ KS n) : (Lty v:ℝ) ≤ 4*(5/3)^n := by
  have l := mem_KS.1 h
  have := length_bound (t := v) (by rintro rfl; simp at l)
  rw [l,Nat.add_sub_cancel] at this
  have : (0:ℝ) < (5/3)^n := by positivity
  linarith

/-- The sum of a function over the types with the ancestor letter c. -/
noncomputable def SC (c : Bool) (n : ℕ) (f : List Bool → ℝ) : ℝ :=
  ∑ y ∈ KS n, if y.head? = some c then f y else 0

lemma SC_succ (c : Bool) (n : ℕ) (f : List Bool → ℝ) :
    SC c (n+1) f = SC c n fun w => f (w++[false])+f (w++[true]) := by
  rw [SC,sum_KS_succ,SC]
  refine Finset.sum_congr rfl fun w hw => ?_
  have l := mem_KS.1 hw
  have e (a : Bool) : (w++[a]).head? = w.head? := by
    cases w with
    | nil => simp at l
    | cons b w => rfl
  rw [e,e]; split_ifs <;> simp

lemma SC_congr (c : Bool) (n : ℕ) {f g : List Bool → ℝ} (h : ∀ w ∈ KS n, f w = g w) : SC c n f = SC c n g :=
  Finset.sum_congr rfl fun w hw => by rw [h w hw]
lemma SC_mul (c : Bool) (n : ℕ) (a : ℝ) (f : List Bool → ℝ) : SC c n (fun w => a*f w) = a*SC c n f := by
  rw [SC,SC,Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by split_ifs <;> simp

lemma SC_val (c : Bool) (n : ℕ) : SC c n (fun w => valsum (Wty w)) = val c*3^n := by
  induction n with
  | zero =>
    have e : KS 0 = {[false],[true]} := by decide
    rw [SC,e,Finset.sum_pair (by decide)]
    cases c <;> simp [Wty,W,Wf,valsum,val]
  | succ n ih =>
    rw [SC_succ,SC_congr c n (g := fun w => 3*valsum (Wty w)) fun w hw => ?_,SC_mul,ih,pow_succ]
    · ring
    · have ne : w ≠ [] := by rintro rfl; have := mem_KS.1 hw; simp at this
      rw [FG.Wty_snoc ne,FG.Wty_snoc ne]
      exact_mod_cast Kol.Scale.two_readings (Wty w)

/-- **(1.3)**: the lengths of the n+1-cells with the ancestor letter c add up to 2c·3ⁿ. -/
theorem one_three (c : Bool) (n : ℕ) : SC c (n+1) (fun w => Lty w) = 2*val c*3^n := by
  rw [SC_succ,SC_congr c n (g := fun w => 2*valsum (Wty w)) fun w hw => ?_,SC_mul,SC_val]
  · ring
  · have ne : w ≠ [] := by rintro rfl; have := mem_KS.1 hw; simp at this
    rw [Lty_snoc ne,Lty_snoc ne]; ring

end Kol.Sr
#print axioms Kol.Sr.delete_runs_22
#print axioms Kol.Sr.one_four
#print axioms Kol.Sr.one_three
