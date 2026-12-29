import PpmNative

namespace Kol.Ppm
theorem a012 : search 26 25000 false 4096 25165824 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a012
end Kol.Ppm
