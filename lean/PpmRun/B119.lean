import PpmNative

namespace Kol.Ppm
theorem b119 : search 26 25000 true 4096 249561088 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b119
end Kol.Ppm
