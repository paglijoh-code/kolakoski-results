import SmoothDedicated

namespace Kol.Serial
theorem p042 : dual 26 42 = true := by native_decide
theorem c042 : chunk26 42 ≠ 0 := (dual_sound 42 p042).1
theorem c043 : chunk26 43 ≠ 0 := (dual_sound 42 p042).2
#print axioms c042
#print axioms c043
end Kol.Serial
