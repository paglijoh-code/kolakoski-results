import SmoothDedicated

namespace Kol.Serial
theorem p116 : dual 26 116 = true := by native_decide
theorem c116 : chunk26 116 ≠ 0 := (dual_sound 116 p116).1
theorem c117 : chunk26 117 ≠ 0 := (dual_sound 116 p116).2
#print axioms c116
#print axioms c117
end Kol.Serial
