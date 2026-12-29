import PpmNative

namespace Kol.Ppm
theorem b220 : search 26 25000 true 4096 461373440 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b220
end Kol.Ppm
