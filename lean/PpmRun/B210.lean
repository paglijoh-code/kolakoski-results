import PpmNative

namespace Kol.Ppm
theorem b210 : search 26 25000 true 4096 440401920 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b210
end Kol.Ppm
