import PpmNative

namespace Kol.Ppm
theorem b179 : search 26 25000 true 4096 375390208 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b179
end Kol.Ppm
