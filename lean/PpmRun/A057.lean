import PpmNative

namespace Kol.Ppm
theorem a057 : search 26 25000 false 4096 119537664 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a057
end Kol.Ppm
