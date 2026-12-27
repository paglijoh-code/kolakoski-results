import SmoothDedicated

namespace Kol.Serial
theorem p206 : dual 26 206 = true := by native_decide
theorem c206 : chunk26 206 ≠ 0 := (dual_sound 206 p206).1
theorem c207 : chunk26 207 ≠ 0 := (dual_sound 206 p206).2
#print axioms c206
#print axioms c207
end Kol.Serial
