import SmoothDedicated

namespace Kol.Serial
theorem p254 : dual 26 254 = true := by native_decide
theorem c254 : chunk26 254 ≠ 0 := (dual_sound 254 p254).1
theorem c255 : chunk26 255 ≠ 0 := (dual_sound 254 p254).2
#print axioms c254
#print axioms c255
end Kol.Serial
