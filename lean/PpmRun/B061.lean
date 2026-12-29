import PpmNative

namespace Kol.Ppm
theorem b061 : search 26 25000 true 4096 127926272 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b061
end Kol.Ppm
