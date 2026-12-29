import PpmNative

namespace Kol.Ppm
theorem a034 : search 26 25000 false 4096 71303168 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a034
end Kol.Ppm
