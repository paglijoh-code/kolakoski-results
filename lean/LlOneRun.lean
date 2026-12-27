import LlOne
import FinFreqRun
import CxRows
import DensityRun.Main

/-! limit-laws, Corollary 5 with the exponent 0.9997 and Proposition 6 with 0.9999 (native density
certificates). -/
namespace Kol.Ll
open List Set MeasureTheory Filter Topology Kol.TT Kol.TZ Kol.FG Kol.DZ
open Kol.OM (MinSub CondII)
open Kol.FS (Ms flip emb)

/-- **Corollary 5** as stated. -/
theorem five_run {φ : ℝ} (fin : Finite (Ms FC.Yh)) (law : FS.Law φ 0.9997)
    (h : (∃ A : Ms FC.Yh, flip A.1 = A.1) →
      ∃ A : Ms FC.Yh, (∃ i, flip (D^[i] A).1 = (D^[i] A).1) ∧ (Er (emb A)).Finite) :
    PL.Morphic PL.kap ∨ ∀ w, DB.Smooth w → ∃ a, seg a (a+w.length) = w := by
  obtain ⟨C,b⟩ := FS.band_run
  exact corollary_five fin (by norm_num) (by norm_num) (by norm_num) (by norm_num) FS.rate_run b
    law h

/-- The growth of blocks from complexity-exponent, Theorem 6(b). -/
lemma long_run : Long ((3-501/10^7)/2) := by
  obtain ⟨t,t0,H⟩ := CX.rows_step DS.thmA_pos DS.thmA_neg
  obtain ⟨C,C1,G⟩ := CX.grow_of_rows (by norm_num) (by norm_num) t0 H
  refine ⟨1/C,by positivity,3,fun s e l n => ?_⟩
  have g := (G s e n (by omega)).2 l
  have x : (1 : ℝ) ≤ (e : ℝ)-s := by
    have : (s : ℝ)+3 ≤ e := by exact_mod_cast l
    linarith
  rw [one_div,inv_mul_le_iff₀ (by linarith)]
  exact (le_mul_of_one_le_right (by positivity) x).trans g

lemma rate_half_run : (3/2 : ℝ)^(0.9999 : ℝ) < (3-501/10^7)/2 := by
  have a := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (3/2)/((3-501/10^7)/2) by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)] at a
  have b := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3/2 by norm_num)
  rw [Real.rpow_def_of_pos (by norm_num),← Real.lt_log_iff_exp_lt (by norm_num)]
  norm_num at a b ⊢
  linarith

/-- **Proposition 6(a)** as stated, with "no parity lock" for "not morphic". -/
theorem six_a_run (fin : Finite (Ms FC.Yh)) (law : FS.Law (1/2) 0.9999) :
    ¬ CondII ∧ (∀ A : Ms FC.Yh, ∃ i, flip (D^[i] A).1 = (D^[i] A).1) ∧
    ((FC.Yh = Xs ∧ MinSub Xs) ∨ (3 ≤ Nat.card (Ms FC.Yh) ∧ ∀ A : Ms FC.Yh,
      (∀ n > 0, D^[n] A = A → 3 ≤ n ∧ 1 ≤ FS.free A n ∧ 2*FS.free A n < n) ∧ ¬ LR A.1)) :=
  six_a fin (by norm_num) (by norm_num) rate_half_run long_run law

/-- **Proposition 6(b)** as stated. -/
theorem six_b_run (fin : Finite (Ms FC.Yh)) (law : FS.Law (1/2) 0.9999) (A : Ms FC.Yh)
    (h : (Er (emb A)).Finite) : FC.Yh = Xs ∧ MinSub Xs ∧ ∀ μ, μ ∈ DZ.Law Xs ↔ μ = nu :=
  six_b fin (by norm_num) (by norm_num) rate_half_run long_run law A h

end Kol.Ll
#print axioms Kol.Ll.five_run
#print axioms Kol.Ll.six_a_run
#print axioms Kol.Ll.six_b_run
