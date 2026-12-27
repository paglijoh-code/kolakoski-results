import SmoothDedicated

namespace Kol.Serial
theorem p090 : dual 26 90 = true := by native_decide
theorem c090 : chunk26 90 ≠ 0 := (dual_sound 90 p090).1
theorem c091 : chunk26 91 ≠ 0 := (dual_sound 90 p090).2
#print axioms c090
#print axioms c091
end Kol.Serial
