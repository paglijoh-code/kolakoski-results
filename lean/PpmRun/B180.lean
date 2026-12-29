import PpmNative

namespace Kol.Ppm
theorem b180 : search 26 25000 true 4096 377487360 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b180
end Kol.Ppm
