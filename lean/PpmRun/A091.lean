import PpmNative

namespace Kol.Ppm
theorem a091 : search 26 25000 false 4096 190840832 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a091
end Kol.Ppm
