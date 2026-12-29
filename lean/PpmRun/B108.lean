import PpmNative

namespace Kol.Ppm
theorem b108 : search 26 25000 true 4096 226492416 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b108
end Kol.Ppm
