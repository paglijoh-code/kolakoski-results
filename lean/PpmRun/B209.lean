import PpmNative

namespace Kol.Ppm
theorem b209 : search 26 25000 true 4096 438304768 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b209
end Kol.Ppm
