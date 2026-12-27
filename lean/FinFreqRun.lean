import FinFreq
import ParityGap
import BlockDiscRun

/-! finitely-many-subsystems, Theorem 2 with the exponent 0.9997 (native density certificates). -/
namespace Kol.FS
open List Set TT TZ OM FG DZ
variable {φ : ℝ}

lemma band_run : ∃ C, Band 1.499925 1.500075 C := by
  obtain ⟨C,h⟩ := Kol.BDK.every_block
  refine ⟨C/2,fun u v l => ?_⟩
  have a := h u v l
  have e := Kol.Pairs.sum_diff l
  rw [abs_le] at a
  constructor <;> linarith [a.1,a.2]

lemma rate_run : (1.500075 : ℝ)^(0.9997 : ℝ) < 1.499925 := by
  have l := Kol.Pairs.log_ratio (t := 0.000075) (e := 0.0003) (by norm_num) (by norm_num)
    (by norm_num)
  rw [show (3/2-0.000075 : ℝ) = 1.499925 by norm_num,
    show (3/2+0.000075 : ℝ) = 1.500075 by norm_num,
    lt_div_iff₀ (Real.log_pos (by norm_num))] at l
  rw [Real.rpow_def_of_pos (by norm_num),← Real.lt_log_iff_exp_lt (by norm_num)]
  linarith

/-- Theorem 2 as stated. -/
theorem theorem_two (fin : Finite (Ms FC.Yh)) (law : Law φ 0.9997) :
    (∀ (A B : Ms FC.Yh) (v : List Bool), v ∈ Lg A.1 → v ∉ Lg B.1 → ¬ ∃ ψ, Freq v ψ) ∧
    ((∀ v, ∃ ψ, Freq v ψ) → (∃! _A : Ms FC.Yh, True) ∧
      (PL.Morphic PL.kap ∨ ∀ w, DB.Smooth w → ∃ a, seg a (a+w.length) = w)) := by
  obtain ⟨C,b⟩ := band_run
  exact ⟨fun A B _ => no_frequency fin (by norm_num) (by norm_num) (by norm_num) rate_run b law
    A B,one_member fin (by norm_num) (by norm_num) (by norm_num) rate_run b law⟩

end Kol.FS
#print axioms Kol.FS.theorem_two
