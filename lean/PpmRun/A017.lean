import PpmNative

namespace Kol.Ppm
theorem a017 : search 26 25000 false 4096 35651584 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a017
end Kol.Ppm
