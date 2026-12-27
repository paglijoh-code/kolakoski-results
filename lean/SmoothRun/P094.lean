import SmoothDedicated

namespace Kol.Serial
theorem p094 : dual 26 94 = true := by native_decide
theorem c094 : chunk26 94 ≠ 0 := (dual_sound 94 p094).1
theorem c095 : chunk26 95 ≠ 0 := (dual_sound 94 p094).2
#print axioms c094
#print axioms c095
end Kol.Serial
