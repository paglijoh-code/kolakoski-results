import PpmNative

namespace Kol.Ppm
theorem a054 : search 26 25000 false 4096 113246208 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a054
end Kol.Ppm
