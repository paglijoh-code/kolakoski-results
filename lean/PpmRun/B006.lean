import PpmNative

namespace Kol.Ppm
theorem b006 : search 26 25000 true 4096 12582912 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b006
end Kol.Ppm
