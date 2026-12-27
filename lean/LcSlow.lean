import CxGrow
import FinExp
import KolakoskiCore.DZGrow
import DensityRun.Main

/-! local-comparison, §7: Theorem 8, slow growth. The input is the computer-assisted Theorem A of
density-bound for both signs. The argument works with the sums of 15 consecutive rows directly,
which avoids the flip of the last letter and the average in the note. -/
namespace Kol.Lc.Slow
open List Kol.FS
variable {x : ℕ → Bool} {B : ℤ}

/-- The i-fold expansion of the letter 2 with first letters x. -/
def row (x : ℕ → Bool) (i : ℕ) : List Bool := W true ((range i).map x)

lemma Ex_eq (n : ℕ) : ∀ v x, Ex n v x = Wf v ((range n).map x) := by
  induction n with
  | zero => intro v x; rfl
  | succ n ih =>
    intro v x
    rw [range_succ_eq_map,map_cons,map_map]; exact ih _ _

lemma Lx_row (n : ℕ) (x : ℕ → Bool) : Lx n x = (row x n).length := by
  unfold Lx ell; rw [Ex_eq]; rfl

lemma row_succ (x : ℕ → Bool) (i : ℕ) : row x (i+1) = E (x i) (row x i) := by
  unfold row W; rw [range_succ,map_append]; exact Wf_snoc _ _ _

lemma row_len (x : ℕ → Bool) (i : ℕ) :
    2*((row x (i+1)).length : ℤ) = 3*(row x i).length+d (row x i) := by
  rw [row_succ]
  have a := DZ.length_E' (x i) (row x i)
  have b := DZ.count_add (row x i)
  unfold d; omega

lemma row_mono (x : ℕ → Bool) {i j : ℕ} (h : i ≤ j) : (row x i).length ≤ (row x j).length :=
  monotone_nat_of_le_succ (f := fun i => (row x i).length) (fun i => by
    have a := DZ.length_E' (x i) (row x i)
    rw [← row_succ] at a; omega) h

lemma row_le (x : ℕ → Bool) (i : ℕ) : (row x i).length ≤ 2^i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    have a := DZ.length_E' (x i) (row x i)
    have b := DZ.count_add (row x i)
    rw [← row_succ] at a; rw [pow_succ]; omega

lemma row_ge (x : ℕ → Bool) {i : ℕ} (h : 3 ≤ i) : i ≤ (row x i).length := by
  have := DZ.tile_ge_self ((range i).map x) (by simpa using h)
  rwa [length_map,length_range] at this

lemma row_add (x : ℕ → Bool) (t j : ℕ) :
    Wf (row x t) ((range j).map fun i => x (t+i)) = row x (t+j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [range_succ,map_append]
    change Wf _ (_++[x (t+j)]) = _
    rw [Wf_snoc,ih,← row_succ]; rfl

/-- The sum of the lengths of the rows t+14 to t+28. -/
def Q (x : ℕ → Bool) (t : ℕ) : ℤ := ∑ j ∈ Finset.Ico 14 29, ((row x (t+j)).length : ℤ)
def D (x : ℕ → Bool) (t : ℕ) : ℤ := ∑ j ∈ Finset.Ico 14 29, d (row x (t+j))

/-- (7.2). -/
lemma input {σ : ℤ} (h : DB.ThmA σ B) (x : ℕ → Bool) (t : ℕ) :
    1000000*σ*D x t-50*Q x t ≤ B := by
  have := DB.lemma2 h ((range 28).map fun i => x (t+i)) (by simp) (row x t) (DZ.smooth_W _ _)
  unfold DB.cost at this
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum] at this
  have e (j : ℕ) (hj : j ∈ Finset.Ico 14 29) :
      Wf (row x t) (((range 28).map fun i => x (t+i)).take j) = row x (t+j) := by
    rw [← map_take,take_range,min_eq_left (by have := (Finset.mem_Ico.1 hj).2; omega),row_add]
  have e1 : ∑ j ∈ Finset.Ico 14 29, d (Wf (row x t) (((range 28).map fun i => x (t+i)).take j)) =
      D x t := Finset.sum_congr rfl fun j hj => congrArg d (e j hj)
  have e2 : ∑ j ∈ Finset.Ico 14 29,
      ((Wf (row x t) (((range 28).map fun i => x (t+i)).take j)).length : ℤ) = Q x t :=
    Finset.sum_congr rfl fun j hj => congrArg (fun l : List Bool => (l.length : ℤ)) (e j hj)
  rw [e1,e2] at this
  exact this

lemma Q_succ (x : ℕ → Bool) (t : ℕ) : 2*Q x (t+1) = 3*Q x t+D x t := by
  unfold Q D
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    rw [show t+1+j = t+j+1 by ring]; exact row_len x _

lemma Q_bounds (x : ℕ → Bool) (t : ℕ) :
    ((row x (t+14)).length : ℤ) ≤ Q x t ∧ Q x t ≤ 15*(row x (t+28)).length := by
  constructor
  · exact Finset.single_le_sum (f := fun j => ((row x (t+j)).length : ℤ))
      (fun j _ => Int.natCast_nonneg _) (Finset.mem_Ico.2 (by norm_num : 14 ≤ 14 ∧ 14 < 29))
  · have := Finset.sum_le_card_nsmul (Finset.Ico 14 29) (fun j => ((row x (t+j)).length : ℤ))
      ((row x (t+28)).length : ℤ) fun j hj => by
        have := (Finset.mem_Ico.1 hj).2
        exact_mod_cast row_mono x (by omega)
    simpa [Q] using this

lemma exp_up : (1+1/60000 : ℝ) ≤ Real.exp 0.000017 := by
  have := Real.add_one_le_exp (0.000017 : ℝ); norm_num at this ⊢; linarith
lemma exp_dn : Real.exp (-0.000017) ≤ (1-1/60000 : ℝ) := by
  have a := Real.add_one_le_exp (0.000017 : ℝ)
  rw [Real.exp_neg]
  refine (inv_anti₀ (by norm_num) a).trans (by norm_num)

/-- **Theorem 8** from the two density bounds. -/
theorem slow_of (h1 : DB.ThmA 1 B) (h2 : DB.ThmA (-1) B) : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x : ℕ → Bool),
    C⁻¹*Real.exp (-0.000017*n) ≤ (Lx n x : ℝ)/(3/2)^n ∧
      (Lx n x : ℝ)/(3/2)^n ≤ C*Real.exp (0.000017*n) := by
  have B0 : (0 : ℝ) ≤ B := by exact_mod_cast DB.ThmA_nonneg h1
  set s : ℝ := B/2000000 with hs
  have s0 : 0 ≤ s := by positivity
  set β : ℝ := 3/2*(1+1/60000) with hβ
  set α : ℝ := 3/2*(1-1/60000) with hα
  have b1 : 1 < β := by rw [hβ]; norm_num
  have a1 : 1 < α := by rw [hα]; norm_num
  have step (x : ℕ → Bool) (t : ℕ) : α*Q x t-s ≤ (Q x (t+1) : ℝ) ∧ (Q x (t+1) : ℝ) ≤ β*Q x t+s := by
    have e : 2*(Q x (t+1) : ℝ) = 3*Q x t+D x t := by exact_mod_cast Q_succ x t
    have i1 : 1000000*1*(D x t : ℝ)-50*Q x t ≤ B := by exact_mod_cast input h1 x t
    have i2 : 1000000*(-1)*(D x t : ℝ)-50*Q x t ≤ B := by exact_mod_cast input h2 x t
    rw [hs,hα,hβ]
    constructor <;> linarith
  set κ := s/(α-1) with hκ
  have κ0 : 0 ≤ κ := div_nonneg s0 (by linarith)
  have τ0 : 0 ≤ s/(β-1) := div_nonneg s0 (by linarith)
  obtain ⟨t0,ht0⟩ := exists_nat_ge (κ+1)
  set U : ℝ := 15*2^28+s/(β-1) with hU
  set V : ℝ := 15*α^(t0+28) with hV
  have U0 : 0 < U := by positivity
  have V0 : 0 < V := by positivity
  have up (n : ℕ) (x : ℕ → Bool) : (Lx n x : ℝ) ≤ (U+2^14)*β^n := by
    have p : (1 : ℝ) ≤ β^n := one_le_pow₀ b1.le
    rw [Lx_row]
    rcases le_total n 14 with q | q
    · have a : ((row x n).length : ℝ) ≤ 2^14 := by
        exact_mod_cast (row_le x n).trans (Nat.pow_le_pow_right (by norm_num) q)
      nlinarith
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' q
      have u := CX.seq_upper (x := fun t => (Q x t : ℝ)) (t := s) b1 (fun t => (step x t).2) t
      have q0 : (Q x 0 : ℝ) ≤ 15*2^28 := by
        have a := (Q_bounds x 0).2
        have b := row_le x (0+28)
        have : Q x 0 ≤ 15*2^28 := by
          refine a.trans ?_
          have : ((row x (0+28)).length : ℤ) ≤ 2^28 := by exact_mod_cast b
          linarith
        exact_mod_cast this
      have l : ((row x (t+14)).length : ℝ) ≤ Q x t := by exact_mod_cast (Q_bounds x t).1
      have m : β^t ≤ β^(t+14) := pow_le_pow_right₀ b1.le (by omega)
      have w := mul_le_mul_of_nonneg_left (show (Q x 0 : ℝ)+s/(β-1) ≤ U by rw [hU]; linarith)
        (show 0 ≤ β^t by positivity)
      have w' := mul_le_mul_of_nonneg_right m U0.le
      have w'' : 0 ≤ 2^14*β^(t+14) := by positivity
      refine (((l.trans (le_add_of_nonneg_right τ0)).trans u).trans (w.trans w')).trans ?_
      rw [add_mul,mul_comm _ U]; exact le_add_of_nonneg_right w''
  have dn (n : ℕ) (x : ℕ → Bool) : α^n ≤ V*Lx n x := by
    rw [Lx_row]
    have one : (1 : ℝ) ≤ (row x n).length := by exact_mod_cast row_mono x (Nat.zero_le n)
    rcases le_total n (t0+28) with q | q
    · have := pow_le_pow_right₀ a1.le q
      have z : 0 ≤ α^(t0+28) := by positivity
      have := mul_le_mul_of_nonneg_left one V0.le
      rw [hV] at this ⊢; linarith
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le q
      have u := CX.seq_lower (x := fun m => (Q x (t0+m) : ℝ)) (t := s) a1
        (fun m => (step x (t0+m)).1) m
      change _*((Q x t0 : ℝ)-_) ≤ _ at u
      rw [← hκ] at u
      have q0 : (t0 : ℝ) ≤ Q x t0 := by
        have a := (Q_bounds x t0).1
        have b := row_ge x (show 3 ≤ t0+14 by omega)
        have : (t0 : ℤ) ≤ Q x t0 := by omega
        exact_mod_cast this
      have w := mul_le_mul_of_nonneg_left (show 1 ≤ (Q x t0 : ℝ)-κ by linarith)
        (show 0 ≤ α^m by positivity)
      have l : (Q x (t0+m) : ℝ) ≤ 15*(row x (t0+m+28)).length := by
        exact_mod_cast (Q_bounds x (t0+m)).2
      rw [show t0+m+28 = t0+28+m by ring] at l
      have := mul_le_mul_of_nonneg_left (show α^m ≤ 15*(row x (t0+28+m)).length by linarith)
        (show 0 ≤ α^(t0+28) by positivity)
      rw [pow_add α (t0+28) m,hV]; linarith
  refine ⟨U+2^14+V,by positivity,fun n x => ⟨?_,?_⟩⟩
  · rw [le_div_iff₀ (by positivity),inv_mul_eq_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have e : Real.exp (-0.000017*n)*(3/2)^n ≤ α^n := by
      rw [mul_comm (-0.000017 : ℝ),Real.exp_nat_mul,← mul_pow,hα,mul_comm (3/2 : ℝ)]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right exp_dn (by norm_num)) _
    have := dn n x
    have z : 0 ≤ (U+2^14)*(Lx n x : ℝ) := by positivity
    refine (e.trans this).trans ?_
    rw [mul_comm (Lx n x : ℝ),add_mul]; exact le_add_of_nonneg_left z
  · rw [div_le_iff₀ (by positivity)]
    have e : β^n ≤ Real.exp (0.000017*n)*(3/2)^n := by
      rw [mul_comm (0.000017 : ℝ),Real.exp_nat_mul,← mul_pow,hβ,mul_comm (3/2 : ℝ)]
      exact pow_le_pow_left₀ (by norm_num)
        (mul_le_mul_of_nonneg_right exp_up (by norm_num)) _
    have a := mul_le_mul_of_nonneg_left e (show 0 ≤ U+2^14 by positivity)
    have z : 0 ≤ V*(Real.exp (0.000017*n)*(3/2)^n) := by positivity
    refine ((up n x).trans a).trans ?_
    rw [mul_assoc,add_mul _ V]; exact le_add_of_nonneg_right z

/-- **Theorem 8.** -/
theorem theorem_eight : ∃ C : ℝ, 0 < C ∧ (∀ (n : ℕ) (x : ℕ → Bool),
    C⁻¹*Real.exp (-0.000017*n) ≤ (Lx n x : ℝ)/(3/2)^n ∧
      (Lx n x : ℝ)/(3/2)^n ≤ C*Real.exp (0.000017*n)) ∧
    ∀ (n : ℕ) (x y : ℕ → Bool), (Lx n x : ℝ) ≤ C^2*Real.exp (0.000034*n)*Lx n y := by
  obtain ⟨C,C0,h⟩ := slow_of DS.thmA_pos DS.thmA_neg
  refine ⟨C,C0,h,fun n x y => ?_⟩
  have a := (h n x).2
  have b := (h n y).1
  rw [div_le_iff₀ (by positivity)] at a
  rw [le_div_iff₀ (by positivity),inv_mul_eq_div,div_mul_eq_mul_div,div_le_iff₀ C0] at b
  have e : Real.exp (0.000034*n)*Real.exp (-0.000017*n) = Real.exp (0.000017*n) := by
    rw [← Real.exp_add]; congr 1; ring
  have := mul_le_mul_of_nonneg_left b (show 0 ≤ C*Real.exp (0.000034*n) by positivity)
  have e' : C*Real.exp (0.000034*n)*(Real.exp (-0.000017*n)*(3/2)^n) =
      C*Real.exp (0.000017*n)*(3/2)^n := by rw [← e]; ring
  rw [e'] at this
  linarith

end Kol.Lc.Slow
#print axioms Kol.Lc.Slow.slow_of
#print axioms Kol.Lc.Slow.theorem_eight
