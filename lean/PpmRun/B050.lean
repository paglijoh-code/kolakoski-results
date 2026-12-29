import PpmNative

namespace Kol.Ppm
theorem b050 : search 26 25000 true 4096 104857600 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b050
end Kol.Ppm
