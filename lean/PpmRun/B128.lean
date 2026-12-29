import PpmNative

namespace Kol.Ppm
theorem b128 : search 26 25000 true 4096 268435456 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b128
end Kol.Ppm
