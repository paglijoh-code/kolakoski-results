import PpmNative

namespace Kol.Ppm
theorem a060 : search 26 25000 false 4096 125829120 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a060
end Kol.Ppm
