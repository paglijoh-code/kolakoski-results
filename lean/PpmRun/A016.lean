import PpmNative

namespace Kol.Ppm
theorem a016 : search 26 25000 false 4096 33554432 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a016
end Kol.Ppm
