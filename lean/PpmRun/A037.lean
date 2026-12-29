import PpmNative

namespace Kol.Ppm
theorem a037 : search 26 25000 false 4096 77594624 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a037
end Kol.Ppm
