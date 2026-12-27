import LlMain
import FinFreqRun

/-! limit-laws, Theorem 1 with the computed numbers of (1.4) (native density certificates). -/
namespace Kol.Ll
open MeasureTheory
variable {μ : Measure (ℤ → Bool)}

theorem one_a_run (hμ : μ ∈ PL) (A : FS.Ms FC.Yh) (ne : NR A) : μ.real A.1 < 0.33337 := by
  obtain ⟨C,h⟩ := FS.band_run
  exact (one_a h (by norm_num) hμ A ne).trans_lt (by norm_num)

theorem one_b_run (hμ : μ ∈ RA) (A : FS.Ms FC.Yh) (ne : NR A) : μ.real A.1 ≤ 1/20000 := by
  obtain ⟨C,h⟩ := FS.band_run
  exact (one_b h (by norm_num) hμ A ne).trans (by norm_num)

end Kol.Ll
#print axioms Kol.Ll.one_a_run
#print axioms Kol.Ll.one_b_run
