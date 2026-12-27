import SmoothDedicated

namespace Kol.Serial
theorem p162 : dual 26 162 = true := by native_decide
theorem c162 : chunk26 162 ≠ 0 := (dual_sound 162 p162).1
theorem c163 : chunk26 163 ≠ 0 := (dual_sound 162 p162).2
#print axioms c162
#print axioms c163
end Kol.Serial
