import PpmNative

namespace Kol.Ppm
theorem b124 : search 26 25000 true 4096 260046848 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b124
end Kol.Ppm
