import SmoothDedicated

namespace Kol.Serial
theorem p030 : dual 26 30 = true := by native_decide
theorem c030 : chunk26 30 ≠ 0 := (dual_sound 30 p030).1
theorem c031 : chunk26 31 ≠ 0 := (dual_sound 30 p030).2
#print axioms c030
#print axioms c031
end Kol.Serial
