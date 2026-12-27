import SmoothDedicated

namespace Kol.Serial
theorem p048 : dual 26 48 = true := by native_decide
theorem c048 : chunk26 48 ≠ 0 := (dual_sound 48 p048).1
theorem c049 : chunk26 49 ≠ 0 := (dual_sound 48 p048).2
#print axioms c048
#print axioms c049
end Kol.Serial
