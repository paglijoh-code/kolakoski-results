import SmoothDedicated

namespace Kol.Serial
theorem p202 : dual 26 202 = true := by native_decide
theorem c202 : chunk26 202 ≠ 0 := (dual_sound 202 p202).1
theorem c203 : chunk26 203 ≠ 0 := (dual_sound 202 p202).2
#print axioms c202
#print axioms c203
end Kol.Serial
