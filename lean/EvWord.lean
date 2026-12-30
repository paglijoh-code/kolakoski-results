import FxLaw
import CcSum

/-!
# structure/even-spreading, Theorem 4: at most 11/18 of the rows have odd length

The proof works with words. `Wf w v` is the row obtained from the word w by the expansions with first
colours v. For a word w let `Dn n w` be the probability that a random row of depth n above w has even
length and even letter sum. The sums of `Dn n w` over n < N satisfy the relations of §6 with bounded
error, and a pigeonhole argument for the word 1122 gives the bound.
-/

namespace Kol.Ev
open Fx Finset

/-- The parity of the length. -/
def pb (w : List Bool) : Bool := w.length.bodd
/-- The parity of the letter sum. -/
def qb (w : List Bool) : Bool := (w.count false).bodd

lemma pb_app (u v : List Bool) : pb (u++v) = (pb u ^^ pb v) := by
  simp [pb,Nat.bodd_add]
lemma qb_app (u v : List Bool) : qb (u++v) = (qb u ^^ qb v) := by
  simp [qb,Nat.bodd_add]
lemma pb_rev (u : List Bool) : pb u.reverse = pb u := by simp [pb]
lemma qb_rev (u : List Bool) : qb u.reverse = qb u := by simp [qb]

/-- `qb` is the parity of the letter sum, with letters 1 (`false`) and 2 (`true`). -/
lemma qb_sum (w : List Bool) : qb w = (w.map val).sum.bodd := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [show a::w = [a]++w from rfl,qb_app,ih,List.map_append,List.sum_append,Nat.bodd_add]
    cases a <;> rfl

/-- The length of the next row is the letter sum. -/
lemma pb_E (c : Bool) (w : List Bool) : pb (E c w) = qb w := by
  induction w generalizing c with
  | nil => rfl
  | cons a w ih =>
    rw [E,pb_app,ih,show a::w = [a]++w from rfl,qb_app]
    congr 1
    cases a <;> simp [pb,qb,val]

/-- The two expansions have together three times the letter sum. -/
lemma qb_E (w : List Bool) : (qb (E false w) ^^ qb (E true w)) = qb w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [E,E,qb_app,qb_app,show a::w = [a]++w from rfl,qb_app,← ih]
    simp only [Bool.not_true,Bool.not_false]
    generalize qb (E false w) = r; generalize qb (E true w) = s
    revert a r s; decide

/-- 1 if the length and the letter sum are even, else 0. -/
def Pz (w : List Bool) : ℝ := if pb w = false ∧ qb w = false then 1 else 0
/-- 1 if the letter sum is odd. -/
def Qz (w : List Bool) : ℝ := if qb w then 1 else 0
/-- 1 if the length is odd. -/
def Oz (w : List Bool) : ℝ := if pb w then 1 else 0

lemma Pz_nonneg (w : List Bool) : 0 ≤ Pz w := by unfold Pz; split_ifs <;> norm_num
lemma Pz_le (w : List Bool) : Pz w ≤ 1 := by unfold Pz; split_ifs <;> norm_num
lemma Oz_nonneg (w : List Bool) : 0 ≤ Oz w := by unfold Oz; split_ifs <;> norm_num
lemma Oz_le (w : List Bool) : Oz w ≤ 1 := by unfold Oz; split_ifs <;> norm_num

/-- The mean of F over the rows of depth n above w. -/
noncomputable def Mn (F : List Bool → ℝ) (n : ℕ) (w : List Bool) : ℝ := mn n fun v => F (Wf w v)

lemma Mn_zero (F : List Bool → ℝ) (w : List Bool) : Mn F 0 w = F w := mn_zero _
lemma Mn_succ (F : List Bool → ℝ) (n : ℕ) (w : List Bool) :
    Mn F (n+1) w = (Mn F n (E false w)+Mn F n (E true w))/2 := mn_succ _ _
lemma mn_c (n : ℕ) (c : ℝ) : mn n (fun _ => c) = c := by
  induction n with
  | zero => exact mn_zero _
  | succ n ih => rw [mn_succ,ih]; ring
lemma Mn_nonneg {F : List Bool → ℝ} (h : ∀ w, 0 ≤ F w) (n : ℕ) (w : List Bool) : 0 ≤ Mn F n w := by
  have := mn_mono n (Φ := fun _ => 0) (Ψ := fun v => F (Wf w v)) fun v _ => h _
  rwa [mn_c] at this
lemma Mn_le {F : List Bool → ℝ} (h : ∀ w, F w ≤ 1) (n : ℕ) (w : List Bool) : Mn F n w ≤ 1 := by
  have := mn_mono n (Φ := fun v => F (Wf w v)) (Ψ := fun _ => 1) fun v _ => h _
  rwa [mn_c] at this

/-- (i) Reversal. -/
lemma Mn_rev (n : ℕ) (w : List Bool) : Mn Pz n w.reverse = Mn Pz n w := by
  induction n generalizing w with
  | zero => rw [Mn_zero,Mn_zero,Pz,Pz,pb_rev,qb_rev]
  | succ n ih =>
    rw [Mn_succ,Mn_succ]
    have h : ∀ c, Mn Pz n (E c w.reverse) = Mn Pz n (E (c ^^ (w.length+1).bodd) w) := fun c => by
      rw [← ih (E _ w),E_reverse]
      congr 2
      simp only [Nat.bodd_succ]
      cases c <;> cases w.length.bodd <;> rfl
    rw [h,h]
    cases (w.length+1).bodd
    · rfl
    · exact congrArg (·/2) (add_comm _ _)

/-- The image of a fair string under the action of a word is fair. -/
lemma mn_Bf (n : ℕ) (u : List Bool) (F : List Bool → ℝ) : mn n (fun v => F (Bf u v)) = mn n F := by
  induction n generalizing u F with
  | zero => rw [mn_zero,mn_zero]; rfl
  | succ n ih =>
    rw [mn_succ,mn_succ]
    have h : ∀ c, mn n (fun v => F (Bf u (c::v))) = mn n fun v => F ((c ^^ u.length.bodd)::v) :=
      fun c => ih (E c u) fun v => F ((c ^^ u.length.bodd)::v)
    rw [h,h]
    cases u.length.bodd
    · rfl
    · exact congrArg (·/2) (add_comm _ _)

lemma Wf_app (u w v : List Bool) : Wf (u++w) v = Wf u v++Wf w (Bf u v) := by
  induction v generalizing u w with
  | nil => rfl
  | cons c v ih => rw [Wf,E_append,ih]; rfl

/-- The pigeonhole step for 1122. -/
lemma pigeon (n : ℕ) :
    1 ≤ 2*Mn Pz n [false]+2*Mn Pz n [true]+Mn Pz n [false,false]+Mn Pz n [false,true]+
      Mn Pz n [true,true]+Mn Pz n [false,false,true]+Mn Pz n [false,true,true]+
      Mn Pz n [false,false,true,true] := by
  have sh : ∀ u w, Mn Pz n w = mn n fun v => Pz (Wf w (Bf u v)) := fun u w =>
    (mn_Bf n u fun v => Pz (Wf w v)).symm
  have key : ∀ v, 1 ≤ ∑ i : Fin 10, (![
      Pz (Wf [false] v),Pz (Wf [false] (Bf [false] v)),Pz (Wf [true] (Bf [false,false] v)),
      Pz (Wf [true] (Bf [false,false,true] v)),Pz (Wf [false,false] v),
      Pz (Wf [false,true] (Bf [false] v)),Pz (Wf [true,true] (Bf [false,false] v)),
      Pz (Wf [false,false,true] v),Pz (Wf [false,true,true] (Bf [false] v)),
      Pz (Wf [false,false,true,true] v)] : Fin 10 → ℝ) i := by
    intro v
    have b1 : Bf [false] (Bf [false] v) = Bf [false,false] v := (Bf_append [false] [false] v).symm
    have b2 : Bf [true] (Bf [false,false] v) = Bf [false,false,true] v :=
      (Bf_append [false,false] [true] v).symm
    have e1 : Wf [false,false] v = Wf [false] v++Wf [false] (Bf [false] v) := Wf_app [false] [false] v
    have e2 : Wf [false,true] (Bf [false] v) =
        Wf [false] (Bf [false] v)++Wf [true] (Bf [false,false] v) := by rw [← b1]; exact Wf_app [false] [true] _
    have e3 : Wf [true,true] (Bf [false,false] v) =
        Wf [true] (Bf [false,false] v)++Wf [true] (Bf [false,false,true] v) := by
      rw [← b2]; exact Wf_app [true] [true] _
    have e4 : Wf [false,false,true] v = Wf [false] v++Wf [false,true] (Bf [false] v) :=
      Wf_app [false] [false,true] v
    have e5 : Wf [false,true,true] (Bf [false] v) =
        Wf [false] (Bf [false] v)++Wf [true,true] (Bf [false,false] v) := by
      rw [← b1]; exact Wf_app [false] [true,true] _
    have e6 : Wf [false,false,true,true] v = Wf [false] v++Wf [false,true,true] (Bf [false] v) :=
      Wf_app [false] [false,true,true] v
    rw [e6,e5,e4,e3,e2,e1]
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,Pz,
      pb_app,qb_app]
    generalize pb (Wf [false] v) = a1; generalize qb (Wf [false] v) = a2
    generalize pb (Wf [false] (Bf [false] v)) = b1; generalize qb (Wf [false] (Bf [false] v)) = b2
    generalize pb (Wf [true] (Bf [false,false] v)) = c1
    generalize qb (Wf [true] (Bf [false,false] v)) = c2
    generalize pb (Wf [true] (Bf [false,false,true] v)) = d1
    generalize qb (Wf [true] (Bf [false,false,true] v)) = d2
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> cases d1 <;>
      cases d2 <;> norm_num
  have t := mn_mono n (fun v _ => key v)
  rw [mn_c,mn_sum] at t
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ] at t
  rw [← sh,← sh,← sh,← sh,← sh,← sh] at t
  have q : ∀ w, mn n (fun v => Pz (Wf w v)) = Mn Pz n w := fun _ => rfl
  simp only [q] at t
  linarith

/-- The sum over the depths below N. -/
noncomputable def Su (F : List Bool → ℝ) (N : ℕ) (w : List Bool) : ℝ := ∑ n ∈ range N, Mn F n w

/-- (ii) One expansion, for sums over the depth. -/
lemma Su_step (N : ℕ) (w : List Bool) :
    |Su Pz N w-(Su Pz N (E false w)+Su Pz N (E true w))/2| ≤ 1 := by
  have h : Su Pz N w+Mn Pz N w = (Su Pz N (E false w)+Su Pz N (E true w))/2+Mn Pz 0 w := by
    have a : Su Pz (N+1) w = Su Pz N w+Mn Pz N w := sum_range_succ _ _
    have b : Su Pz (N+1) w = ∑ n ∈ range N, Mn Pz (n+1) w+Mn Pz 0 w := sum_range_succ' _ _
    rw [← a,b]
    congr 1
    simp only [Mn_succ,Su,← sum_add_distrib,sum_div]
  rw [abs_le]
  have a := Mn_nonneg Pz_nonneg N w
  have b := Mn_le Pz_le N w
  have c := Mn_nonneg Pz_nonneg 0 w
  have d := Mn_le Pz_le 0 w
  constructor <;> linarith

/-- (iii) The three nonzero values. -/
lemma three_vals (n : ℕ) (w : List Bool) : Mn Pz (n+1) w = 1-Mn Qz n w/2-Mn Qz (n+1) w := by
  induction n generalizing w with
  | zero =>
    have e := qb_E w
    simp only [Mn_succ,Mn_zero,Pz,Qz,pb_E]
    revert e
    generalize qb (E false w) = r; generalize qb (E true w) = s; generalize qb w = t
    cases r <;> cases s <;> cases t <;> intro e <;> first | exact Bool.noConfusion e | norm_num
  | succ n ih =>
    rw [Mn_succ,ih,ih,Mn_succ Qz n w,Mn_succ Qz (n+1) w]; ring

lemma odd_next (n : ℕ) (w : List Bool) : Mn Oz (n+1) w = Mn Qz n w := by
  induction n generalizing w with
  | zero => simp only [Mn_succ,Mn_zero,Oz,Qz,pb_E]; ring
  | succ n ih => rw [Mn_succ,ih,ih,Mn_succ]

/-- **Theorem 4 with an explicit error**: the sum of the probabilities of an odd length. -/
theorem odd_sum (N : ℕ) : ∑ n ∈ range N, Mn Oz (n+1) [false] ≤ 11/18*N+4 := by
  have p : (N:ℝ) ≤ 2*Su Pz N [false]+2*Su Pz N [true]+Su Pz N [false,false]+Su Pz N [false,true]+
      Su Pz N [true,true]+Su Pz N [false,false,true]+Su Pz N [false,true,true]+
      Su Pz N [false,false,true,true] := by
    have := sum_le_sum fun n (_ : n ∈ range N) => pigeon n
    simpa [Su,sum_add_distrib,mul_sum] using this
  have rv : ∀ w, Su Pz N w.reverse = Su Pz N w := fun w => sum_congr rfl fun n _ => Mn_rev n w
  have h1 := abs_le.1 (Su_step N [false])
  have h2 := abs_le.1 (Su_step N [true])
  have h11 := abs_le.1 (Su_step N [false,false])
  have h12 := abs_le.1 (Su_step N [false,true])
  have h22 := abs_le.1 (Su_step N [true,true])
  have r12 : Su Pz N [true,false] = Su Pz N [false,true] := rv [false,true]
  have r112 : Su Pz N [true,false,false] = Su Pz N [false,false,true] := rv [false,false,true]
  have r1122 : Su Pz N [true,true,false,false] = Su Pz N [false,false,true,true] :=
    rv [false,false,true,true]
  simp only [E,val,List.replicate,List.cons_append,List.nil_append,ite_true,ite_false,
    Bool.false_eq_true,Bool.not_true,Bool.not_false,List.append_nil] at h1 h2 h11 h12 h22
  rw [r12] at h11
  rw [r112] at h12
  rw [r1122] at h22
  have v : Su Pz N [false]+Mn Pz N [false] =
      N-3/2*(∑ n ∈ range N, Mn Qz n [false])-Mn Qz N [false]+Mn Qz 0 [false]+Mn Pz 0 [false] := by
    have a : Su Pz (N+1) [false] = Su Pz N [false]+Mn Pz N [false] := sum_range_succ _ _
    have b : Su Pz (N+1) [false] = ∑ n ∈ range N, Mn Pz (n+1) [false]+Mn Pz 0 [false] :=
      sum_range_succ' _ _
    have c : ∑ n ∈ range N, Mn Qz (n+1) [false]+Mn Qz 0 [false] =
      ∑ n ∈ range N, Mn Qz n [false]+Mn Qz N [false] := by
      exact (sum_range_succ' (fun n => Mn Qz n [false]) N).symm.trans (sum_range_succ _ _)
    rw [← a,b]
    simp only [three_vals,sum_sub_distrib,← sum_div,sum_const,card_range,nsmul_eq_mul,mul_one]
    linarith
  have q0 : Mn Qz 0 [false] = 1 := by rw [Mn_zero]; simp [Qz,qb]
  have p0 : Mn Pz 0 [false] = 0 := by rw [Mn_zero]; simp [Pz,qb]
  have pN := Mn_nonneg Pz_nonneg N [false]
  have qN : 0 ≤ Mn Qz N [false] := by rw [← odd_next]; exact Mn_nonneg Oz_nonneg _ _
  have Y := (abs_nonneg (Su Pz N [true,true]))
  have Y0 : 0 ≤ Su Pz N [true,true] := sum_nonneg fun n _ => Mn_nonneg Pz_nonneg n _
  simp only [odd_next]
  rw [q0,p0] at v
  linarith

lemma Mn_odd (n : ℕ) : Mn Oz n [false] = Sr.pr n fun v => Odd (W false v).length := by
  rw [pr_mn]
  refine mn_congr n fun v _ => ?_
  have : pb (Wf [false] v) = true ↔ Odd (W false v).length := by
    show (Wf [false] v).length.bodd = true ↔ Odd (Wf [false] v).length
    rw [Nat.odd_iff,Nat.mod_two_of_bodd]
    cases (Wf [false] v).length.bodd <;> simp
  unfold Oz
  by_cases h : Odd (W false v).length
  · rw [ite_eq_left h,ite_eq_left (this.2 h)]
  · rw [ite_eq_right h,ite_eq_right fun q => h (this.1 q)]

/-- **Theorem 4.** -/
theorem theorem_four :
    Filter.limsup (fun N : ℕ => (∑ n ∈ Icc 1 N, Sr.pr n fun v => Odd (W false v).length)/N)
      Filter.atTop ≤ 11/18 := by
  have e : ∀ N : ℕ, ∑ n ∈ Icc 1 N, Sr.pr n (fun v => Odd (W false v).length) =
      ∑ n ∈ range N, Mn Oz (n+1) [false] := fun N => by
    rw [← Finset.Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range]
    exact sum_congr (by simp) fun n _ => by rw [Mn_odd,add_comm]
  have t : Filter.Tendsto (fun N : ℕ => (11/18:ℝ)+4/N) Filter.atTop (nhds (11/18)) := by
    simpa using (tendsto_const_nhds (x := (11/18:ℝ))).add (tendsto_const_div_atTop_nhds_zero_nat 4)
  rw [← t.limsup_eq]
  refine Filter.limsup_le_limsup ?_ ?_ t.isBoundedUnder_le
  · filter_upwards [Filter.eventually_gt_atTop 0] with N hN
    have : (0:ℝ) < N := by exact_mod_cast hN
    rw [e,div_le_iff₀ this,add_mul,div_mul_cancel₀ _ this.ne']
    exact odd_sum N
  · refine Filter.isCoboundedUnder_le_of_le _ (x := 0) fun N => ?_
    rw [e]
    exact div_nonneg (sum_nonneg fun n _ => Mn_nonneg Oz_nonneg _ _) (Nat.cast_nonneg _)

end Kol.Ev
#print axioms Kol.Ev.theorem_four
