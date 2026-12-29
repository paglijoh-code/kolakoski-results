import PpmNative

namespace Kol.Ppm
theorem b017 : search 26 25000 true 4096 35651584 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b017
end Kol.Ppm
