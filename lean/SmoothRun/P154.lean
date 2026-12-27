import SmoothDedicated

namespace Kol.Serial
theorem p154 : dual 26 154 = true := by native_decide
theorem c154 : chunk26 154 ≠ 0 := (dual_sound 154 p154).1
theorem c155 : chunk26 155 ≠ 0 := (dual_sound 154 p154).2
#print axioms c154
#print axioms c155
end Kol.Serial
