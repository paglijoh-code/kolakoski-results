import SmoothDedicated

namespace Kol.Serial
theorem p218 : dual 26 218 = true := by native_decide
theorem c218 : chunk26 218 ≠ 0 := (dual_sound 218 p218).1
theorem c219 : chunk26 219 ≠ 0 := (dual_sound 218 p218).2
#print axioms c218
#print axioms c219
end Kol.Serial
