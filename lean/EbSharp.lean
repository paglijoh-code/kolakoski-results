import EbStrict
import FLSearch
import SmoothFinal

/-! equal-types-phases, Theorem 10(c), the computer-assisted bound: it uses the complete
density search (`native_decide`) through the frequency bound of free-levels. -/
namespace Kol.Eb
open Kol.TT Kol.TZ Kol.FG Kol.FL MeasureTheory

theorem ten_c_run (hn : ¬ Ergodic (zsh 1) nu) : beta 2 nu < 0.41667 := by
  refine (ten_c_general hn (e := 1.49995) (by norm_num) (kp_good.mono fun ω g => ?_)).trans (by norm_num)
  have := (abs_le.1 (search_freq Serial.live g)).1
  unfold mb; norm_num at *; linarith

end Kol.Eb
