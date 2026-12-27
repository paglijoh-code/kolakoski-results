import SmoothDedicated

namespace Kol.Serial
theorem p062 : dual 26 62 = true := by native_decide
theorem c062 : chunk26 62 ≠ 0 := (dual_sound 62 p062).1
theorem c063 : chunk26 63 ≠ 0 := (dual_sound 62 p062).2
#print axioms c062
#print axioms c063
end Kol.Serial
