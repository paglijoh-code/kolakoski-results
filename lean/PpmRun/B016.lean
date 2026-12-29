import PpmNative

namespace Kol.Ppm
theorem b016 : search 26 25000 true 4096 33554432 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b016
end Kol.Ppm
