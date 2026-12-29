import PpmNative

namespace Kol.Ppm
theorem b224 : search 26 25000 true 4096 469762048 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b224
end Kol.Ppm
