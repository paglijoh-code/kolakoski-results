import LlTwin
import FinFreqRun

/-! limit-laws, Theorem 10 with the frequency band from the computation (`native_decide`). -/
namespace Kol.Ll
open Kol.FL (Law)
open MeasureTheory

theorem theorem_ten_run {μ : Law} [IsFiniteMeasure μ] (hμ : μ ∈ RA) {w : List Bool}
    (hw : DB.Smooth w) (ho : ¬ ∃ a, seg a (a+w.length) = w) :
    eC μ ≤ Rf (1.499925/1.500075)*eS μ ∧ Rf (1.499925/1.500075) < 0.5003 := by
  obtain ⟨C,h⟩ := FS.band_run
  exact ⟨theorem_ten hμ (rate_of_band h (by norm_num) (by norm_num)) (law_band h) (by norm_num)
    (by norm_num) hw ho,by rw [Rf]; norm_num⟩

end Kol.Ll
#print axioms Kol.Ll.theorem_ten_run
