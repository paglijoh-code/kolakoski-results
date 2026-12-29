import PpmNative

/-! Two direct computations: no suffix of the six letters before the starting cut has positive
cost. The cut is 6 for `σ = +1` and 8 for `σ = -1`. -/

namespace Kol.Ppm
theorem seed_pos : seedRun 26 25000 false [] [false, true, true, false, false, true] = true := by
  native_decide
theorem seed_neg :
    seedRun 26 25000 true [false, true] [true, false, false, true, false, true] = true := by
  native_decide
#print axioms seed_pos
#print axioms seed_neg
end Kol.Ppm
