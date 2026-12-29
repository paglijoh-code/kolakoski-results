import PpmNative

namespace Kol.Ppm
theorem b162 : search 26 25000 true 4096 339738624 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b162
end Kol.Ppm
