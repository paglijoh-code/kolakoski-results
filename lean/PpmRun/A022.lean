import PpmNative

namespace Kol.Ppm
theorem a022 : search 26 25000 false 4096 46137344 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a022
end Kol.Ppm
