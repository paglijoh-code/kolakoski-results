import TdEnt
import SmoothFinal

/-!
# `structure/two-decays`, §9: the remark with the computed density bound

`entropy_run`: every r > 0.000134 is enough. The bound on the density is proved with `native_decide`.
-/
namespace Kol.Td
open Kol Filter Topology Finset
variable {r : ℝ}

/-- The growth of P within 0.00005 of 3/2, up to a constant. -/
lemma fine_band : Kol.FS.Band (1.49995) (1.50005) 1385 := by
  intro u v h
  have a := abs_le.1 (Serial.block_run h)
  have e := Tr.dd_seg h
  have p := Tr.P_dd u
  have q := Tr.P_dd v
  constructor <;> linarith [a.1,a.2]

lemma log_small : 2*Real.log (1.50005/1.49995) < 0.000134 := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1.50005/1.49995 by norm_num)
  have : 2*((1.50005/1.49995:ℝ)-1) < 0.000134 := by norm_num
  linarith

/-- If p_t ≤ C'e^{-rt} for infinitely many t and some r ≥ 0.000134, then H(n,N) - log n is unbounded. -/
theorem entropy_run (hr : 0.000134 ≤ r) {C' : ℝ} (hp : ∃ᶠ t : ℕ in atTop, pt t ≤ C'*Real.exp (-r*t)) (A : ℝ) :
    ∃ n N : ℕ, 1 ≤ n ∧ n ≤ N ∧ A ≤ We.Hw Kol.k n N-Real.log n :=
  entropy fine_band (by norm_num) (by norm_num) (by norm_num) (log_small.trans_le hr) hp A

end Kol.Td
