import SmoothPair

namespace Kol.Serial
theorem p002 : passedPair 26 2 = true := by native_decide
theorem c002 : chunk26 2 ≠ 0 := (pair_sound 2 p002).1
theorem c003 : chunk26 3 ≠ 0 := (pair_sound 2 p002).2
#print axioms c002
#print axioms c003
end Kol.Serial
