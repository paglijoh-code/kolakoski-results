import PpmNative

namespace Kol.Ppm
theorem b206 : search 26 25000 true 4096 432013312 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b206
end Kol.Ppm
