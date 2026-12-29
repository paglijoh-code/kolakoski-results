import PpmNative

namespace Kol.Ppm
theorem b036 : search 26 25000 true 4096 75497472 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b036
end Kol.Ppm
