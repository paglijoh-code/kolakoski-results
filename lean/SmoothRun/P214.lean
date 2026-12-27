import SmoothDedicated

namespace Kol.Serial
theorem p214 : dual 26 214 = true := by native_decide
theorem c214 : chunk26 214 ≠ 0 := (dual_sound 214 p214).1
theorem c215 : chunk26 215 ≠ 0 := (dual_sound 214 p214).2
#print axioms c214
#print axioms c215
end Kol.Serial
