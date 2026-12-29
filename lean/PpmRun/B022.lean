import PpmNative

namespace Kol.Ppm
theorem b022 : search 26 25000 true 4096 46137344 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b022
end Kol.Ppm
