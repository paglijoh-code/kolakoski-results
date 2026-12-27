import SmoothDedicated

namespace Kol.Serial
theorem p134 : dual 26 134 = true := by native_decide
theorem c134 : chunk26 134 ≠ 0 := (dual_sound 134 p134).1
theorem c135 : chunk26 135 ≠ 0 := (dual_sound 134 p134).2
#print axioms c134
#print axioms c135
end Kol.Serial
