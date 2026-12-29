import PpmNative

namespace Kol.Ppm
theorem b033 : search 26 25000 true 4096 69206016 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b033
end Kol.Ppm
