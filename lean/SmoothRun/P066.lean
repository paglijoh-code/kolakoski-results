import SmoothDedicated

namespace Kol.Serial
theorem p066 : dual 26 66 = true := by native_decide
theorem c066 : chunk26 66 ≠ 0 := (dual_sound 66 p066).1
theorem c067 : chunk26 67 ≠ 0 := (dual_sound 66 p066).2
#print axioms c066
#print axioms c067
end Kol.Serial
