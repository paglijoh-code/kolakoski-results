import PpmNative

namespace Kol.Ppm
theorem a210 : search 26 25000 false 4096 440401920 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a210
end Kol.Ppm
