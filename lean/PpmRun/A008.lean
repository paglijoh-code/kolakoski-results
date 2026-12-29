import PpmNative

namespace Kol.Ppm
theorem a008 : search 26 25000 false 4096 16777216 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a008
end Kol.Ppm
