import SmoothDedicated

namespace Kol.Serial
theorem p184 : dual 26 184 = true := by native_decide
theorem c184 : chunk26 184 ≠ 0 := (dual_sound 184 p184).1
theorem c185 : chunk26 185 ≠ 0 := (dual_sound 184 p184).2
#print axioms c184
#print axioms c185
end Kol.Serial
