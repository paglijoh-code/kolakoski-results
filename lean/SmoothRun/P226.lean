import SmoothDedicated

namespace Kol.Serial
theorem p226 : dual 26 226 = true := by native_decide
theorem c226 : chunk26 226 ≠ 0 := (dual_sound 226 p226).1
theorem c227 : chunk26 227 ≠ 0 := (dual_sound 226 p226).2
#print axioms c226
#print axioms c227
end Kol.Serial
