import PpmNative

namespace Kol.Ppm
theorem b154 : search 26 25000 true 4096 322961408 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b154
end Kol.Ppm
