import PpmNative

namespace Kol.Ppm
theorem b157 : search 26 25000 true 4096 329252864 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b157
end Kol.Ppm
