import PpmNative

namespace Kol.Ppm
theorem b000 : search 26 25000 true 4096 0 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b000
end Kol.Ppm
