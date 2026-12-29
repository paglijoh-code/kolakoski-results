import PpmNative

namespace Kol.Ppm
theorem b114 : search 26 25000 true 4096 239075328 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b114
end Kol.Ppm
