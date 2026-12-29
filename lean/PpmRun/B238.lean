import PpmNative

namespace Kol.Ppm
theorem b238 : search 26 25000 true 4096 499122176 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b238
end Kol.Ppm
