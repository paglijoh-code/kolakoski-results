import PpmNative

namespace Kol.Ppm
theorem b113 : search 26 25000 true 4096 236978176 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b113
end Kol.Ppm
