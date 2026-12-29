import PpmNative

namespace Kol.Ppm
theorem a028 : search 26 25000 false 4096 58720256 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a028
end Kol.Ppm
