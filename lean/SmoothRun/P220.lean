import SmoothDedicated

namespace Kol.Serial
theorem p220 : dual 26 220 = true := by native_decide
theorem c220 : chunk26 220 ≠ 0 := (dual_sound 220 p220).1
theorem c221 : chunk26 221 ≠ 0 := (dual_sound 220 p220).2
#print axioms c220
#print axioms c221
end Kol.Serial
