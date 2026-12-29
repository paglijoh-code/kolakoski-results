import PpmNative

namespace Kol.Ppm
theorem b139 : search 26 25000 true 4096 291504128 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b139
end Kol.Ppm
