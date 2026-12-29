import PpmNative

namespace Kol.Ppm
theorem a041 : search 26 25000 false 4096 85983232 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a041
end Kol.Ppm
