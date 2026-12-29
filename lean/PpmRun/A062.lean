import PpmNative

namespace Kol.Ppm
theorem a062 : search 26 25000 false 4096 130023424 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a062
end Kol.Ppm
