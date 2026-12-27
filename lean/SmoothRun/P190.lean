import SmoothDedicated

namespace Kol.Serial
theorem p190 : dual 26 190 = true := by native_decide
theorem c190 : chunk26 190 ≠ 0 := (dual_sound 190 p190).1
theorem c191 : chunk26 191 ≠ 0 := (dual_sound 190 p190).2
#print axioms c190
#print axioms c191
end Kol.Serial
