import PpmNative

namespace Kol.Ppm
theorem b231 : search 26 25000 true 4096 484442112 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms b231
end Kol.Ppm
