import SmoothDedicated

namespace Kol.Serial
theorem p036 : dual 26 36 = true := by native_decide
theorem c036 : chunk26 36 ≠ 0 := (dual_sound 36 p036).1
theorem c037 : chunk26 37 ≠ 0 := (dual_sound 36 p036).2
#print axioms c036
#print axioms c037
end Kol.Serial
