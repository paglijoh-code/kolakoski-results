import PpmNative

namespace Kol.Ppm
theorem b185 : search 26 25000 true 4096 387973120 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b185
end Kol.Ppm
