import SmoothDedicated

namespace Kol.Serial
theorem p078 : dual 26 78 = true := by native_decide
theorem c078 : chunk26 78 ≠ 0 := (dual_sound 78 p078).1
theorem c079 : chunk26 79 ≠ 0 := (dual_sound 78 p078).2
#print axioms c078
#print axioms c079
end Kol.Serial
