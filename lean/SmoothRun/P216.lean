import SmoothDedicated

namespace Kol.Serial
theorem p216 : dual 26 216 = true := by native_decide
theorem c216 : chunk26 216 ≠ 0 := (dual_sound 216 p216).1
theorem c217 : chunk26 217 ≠ 0 := (dual_sound 216 p216).2
#print axioms c216
#print axioms c217
end Kol.Serial
