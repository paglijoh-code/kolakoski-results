import PpmNative

namespace Kol.Ppm
theorem a020 : search 26 25000 false 4096 41943040 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a020
end Kol.Ppm
