import SmoothFinal
import FLSearch

/-! free-levels, Theorem A(c): the depth-26 density search is complete. -/
namespace Kol.FL
open Kol.TT Kol.TZ Kol.FG Set MeasureTheory

theorem theorem_c_run (hn : ¬ Ergodic (zsh 1) nu) : bal ≤ 4000027/10000000 :=
  theorem_c Serial.live hn

end Kol.FL
#print axioms Kol.FL.theorem_c_run
