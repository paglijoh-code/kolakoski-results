import PpmNative

namespace Kol.Ppm
theorem a050 : search 26 25000 false 4096 104857600 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a050
end Kol.Ppm
