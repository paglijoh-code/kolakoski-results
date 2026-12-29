import PpmNative

namespace Kol.Ppm
theorem b115 : search 26 25000 true 4096 241172480 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b115
end Kol.Ppm
