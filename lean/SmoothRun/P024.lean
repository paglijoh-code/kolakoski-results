import SmoothDedicated

namespace Kol.Serial
theorem p024 : dual 26 24 = true := by native_decide
theorem c024 : chunk26 24 ≠ 0 := (dual_sound 24 p024).1
theorem c025 : chunk26 25 ≠ 0 := (dual_sound 24 p024).2
#print axioms c024
#print axioms c025
end Kol.Serial
