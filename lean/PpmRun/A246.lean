import PpmNative

namespace Kol.Ppm
theorem a246 : search 26 25000 false 4096 515899392 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a246
end Kol.Ppm
