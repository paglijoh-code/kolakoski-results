import PpmNative

namespace Kol.Ppm
theorem b232 : search 26 25000 true 4096 486539264 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b232
end Kol.Ppm
