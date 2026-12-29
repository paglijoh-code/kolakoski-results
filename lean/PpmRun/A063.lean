import PpmNative

namespace Kol.Ppm
theorem a063 : search 26 25000 false 4096 132120576 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a063
end Kol.Ppm
