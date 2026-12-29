import PpmNative

namespace Kol.Ppm
theorem a137 : search 26 25000 false 4096 287309824 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a137
end Kol.Ppm
