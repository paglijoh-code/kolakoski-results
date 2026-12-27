import SmoothDedicated

namespace Kol.Serial
theorem p230 : dual 26 230 = true := by native_decide
theorem c230 : chunk26 230 ≠ 0 := (dual_sound 230 p230).1
theorem c231 : chunk26 231 ≠ 0 := (dual_sound 230 p230).2
#print axioms c230
#print axioms c231
end Kol.Serial
