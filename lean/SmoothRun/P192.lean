import SmoothDedicated

namespace Kol.Serial
theorem p192 : dual 26 192 = true := by native_decide
theorem c192 : chunk26 192 ≠ 0 := (dual_sound 192 p192).1
theorem c193 : chunk26 193 ≠ 0 := (dual_sound 192 p192).2
#print axioms c192
#print axioms c193
end Kol.Serial
