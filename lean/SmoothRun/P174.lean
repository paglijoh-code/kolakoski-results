import SmoothDedicated

namespace Kol.Serial
theorem p174 : dual 26 174 = true := by native_decide
theorem c174 : chunk26 174 ≠ 0 := (dual_sound 174 p174).1
theorem c175 : chunk26 175 ≠ 0 := (dual_sound 174 p174).2
#print axioms c174
#print axioms c175
end Kol.Serial
