import PpmNative

namespace Kol.Ppm
theorem a006 : search 26 25000 false 4096 12582912 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a006
end Kol.Ppm
