import SmoothDedicated

namespace Kol.Serial
theorem p200 : dual 26 200 = true := by native_decide
theorem c200 : chunk26 200 ≠ 0 := (dual_sound 200 p200).1
theorem c201 : chunk26 201 ≠ 0 := (dual_sound 200 p200).2
#print axioms c200
#print axioms c201
end Kol.Serial
