import PpmNative

namespace Kol.Ppm
theorem a015 : search 26 25000 false 4096 31457280 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a015
end Kol.Ppm
