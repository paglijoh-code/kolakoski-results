import PpmNative

namespace Kol.Ppm
theorem a049 : search 26 25000 false 4096 102760448 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a049
end Kol.Ppm
