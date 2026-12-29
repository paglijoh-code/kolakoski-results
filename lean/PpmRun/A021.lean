import PpmNative

namespace Kol.Ppm
theorem a021 : search 26 25000 false 4096 44040192 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a021
end Kol.Ppm
