import PpmNative

namespace Kol.Ppm
theorem b046 : search 26 25000 true 4096 96468992 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b046
end Kol.Ppm
