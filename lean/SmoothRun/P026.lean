import SmoothDedicated

namespace Kol.Serial
theorem p026 : dual 26 26 = true := by native_decide
theorem c026 : chunk26 26 ≠ 0 := (dual_sound 26 p026).1
theorem c027 : chunk26 27 ≠ 0 := (dual_sound 26 p026).2
#print axioms c026
#print axioms c027
end Kol.Serial
