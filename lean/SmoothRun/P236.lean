import SmoothDedicated

namespace Kol.Serial
theorem p236 : dual 26 236 = true := by native_decide
theorem c236 : chunk26 236 ≠ 0 := (dual_sound 236 p236).1
theorem c237 : chunk26 237 ≠ 0 := (dual_sound 236 p236).2
#print axioms c236
#print axioms c237
end Kol.Serial
