import SmoothDedicated

namespace Kol.Serial
theorem p050 : dual 26 50 = true := by native_decide
theorem c050 : chunk26 50 ≠ 0 := (dual_sound 50 p050).1
theorem c051 : chunk26 51 ≠ 0 := (dual_sound 50 p050).2
#print axioms c050
#print axioms c051
end Kol.Serial
