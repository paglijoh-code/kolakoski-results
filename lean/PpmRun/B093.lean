import PpmNative

namespace Kol.Ppm
theorem b093 : search 26 25000 true 4096 195035136 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b093
end Kol.Ppm
