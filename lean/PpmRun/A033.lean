import PpmNative

namespace Kol.Ppm
theorem a033 : search 26 25000 false 4096 69206016 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a033
end Kol.Ppm
