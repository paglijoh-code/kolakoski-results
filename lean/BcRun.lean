import BcOneB
import SmoothFinal

/-!
# structure/balanced-columns, Theorem 1(b) with the second constant

The density bound 1.50005·n + 1385 for the sum of a block of n letters (`Kol.Serial.block_run`, which
trusts the compiler) gives ℓ_j ≤ 2770·1.50005^j, and with it the constant 1/log(1+log 1.50005), which
is more than 1.504.
-/

namespace Kol.Bc
open Finset Filter Topology MeasureTheory
open Kol.Strips Kol.DZ Kol.TT Kol.TZ Kol.OM

variable {μ : Measure (ℤ → Bool)}

lemma len_run (j x : ℕ) : ((P^[j] (x+1)-P^[j] x : ℕ) : ℝ)+2769 ≤ 2770*1.50005^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have m := P_iter_mono j (Nat.le_succ x)
    rw [Nat.succ_eq_add_one] at m
    have e := P_eq_add m
    rw [e,Nat.add_sub_cancel_left]
    have g := (abs_le.1 (Serial.block_run m)).2
    have d1 : (d (seg (P^[j] x) (P^[j] (x+1))) : ℝ) =
        2*valsum (seg (P^[j] x) (P^[j] (x+1)))-3*(P^[j] (x+1)-P^[j] x : ℕ) := by
      have a := BD.d_eq (seg (P^[j] x) (P^[j] (x+1)))
      have b := valsum_eq (seg (P^[j] x) (P^[j] (x+1)))
      rw [length_seg] at a b
      rw [a,b]; push_cast; ring
    rw [d1] at g
    rw [pow_succ]
    rw [Nat.cast_sub m] at ih g
    linarith

/-- The constant 1/log(1+log 1.50005). -/
noncomputable def cD : ℝ := 1/Real.logb 2 (1+Real.logb 2 1.50005)

set_option exponentiation.threshold 40000 in
lemma cD_gt : 1.504 < cD := by
  have a : Real.logb 2 1.50005 < (5851 : ℕ)/(10000 : ℕ) :=
    logb_lt (by norm_num) (by norm_num) (by norm_num)
  have a0 : 0 < Real.logb 2 1.50005 := Real.logb_pos (by norm_num) (by norm_num)
  have b : Real.logb 2 1.5851 < (125 : ℕ)/(188 : ℕ) := logb_lt (by norm_num) (by norm_num) (by norm_num)
  have c := Real.logb_le_logb_of_le (b := 2) (by norm_num) (show 0 < 1+Real.logb 2 1.50005 by linarith)
    (show 1+Real.logb 2 1.50005 ≤ 1.5851 by push_cast at a; linarith)
  rw [cD,lt_div_iff₀ (Real.logb_pos (by norm_num) (by linarith))]
  push_cast at b; linarith

/-- **Theorem 1(b), the second constant.** -/
theorem one_b_run [IsProbabilityMeasure μ] (inv : MeasurePreserving (zsh 1) μ μ)
    (supp : μ Zsᶜ = 0) (hs : ∀ h, μ.real {y | St h y} = (2/3 : ℝ)^h) {c : ℝ} (hc : c < cD) :
    ∀ᶠ k : ℕ in atTop, c*Real.logb 2 k ≤ (count (k+1) : ℝ)-count k :=
  one_b_rate inv supp hs (B := 2770) (by norm_num) (by norm_num)
    (fun j x => by linarith [len_run j x]) hc

theorem one_b_run_sum [IsProbabilityMeasure μ] (inv : MeasurePreserving (zsh 1) μ μ)
    (supp : μ Zsᶜ = 0) (hs : ∀ h, μ.real {y | St h y} = (2/3 : ℝ)^h) {c : ℝ} (hc : c < cD) :
    ∀ᶠ n : ℕ in atTop, c*(n*Real.logb 2 n) ≤ (count n : ℝ) :=
  to_sum (rate_pos (by norm_num)) (fun _ => one_b_run inv supp hs) hc

end Kol.Bc
#print axioms Kol.Bc.cD_gt
#print axioms Kol.Bc.one_b_run
#print axioms Kol.Bc.one_b_run_sum
