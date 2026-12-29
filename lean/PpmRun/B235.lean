import PpmNative

namespace Kol.Ppm
theorem b235 : search 26 25000 true 4096 492830720 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b235
end Kol.Ppm
