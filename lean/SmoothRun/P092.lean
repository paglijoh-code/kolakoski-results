import SmoothDedicated

namespace Kol.Serial
theorem p092 : dual 26 92 = true := by native_decide
theorem c092 : chunk26 92 ≠ 0 := (dual_sound 92 p092).1
theorem c093 : chunk26 93 ≠ 0 := (dual_sound 92 p092).2
#print axioms c092
#print axioms c093
end Kol.Serial
