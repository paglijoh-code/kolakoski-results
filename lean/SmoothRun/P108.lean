import SmoothDedicated

namespace Kol.Serial
theorem p108 : dual 26 108 = true := by native_decide
theorem c108 : chunk26 108 ≠ 0 := (dual_sound 108 p108).1
theorem c109 : chunk26 109 ≠ 0 := (dual_sound 108 p108).2
#print axioms c108
#print axioms c109
end Kol.Serial
