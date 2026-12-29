import PpmNative

namespace Kol.Ppm
theorem b217 : search 26 25000 true 4096 455081984 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b217
end Kol.Ppm
