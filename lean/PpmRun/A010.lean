import PpmNative

namespace Kol.Ppm
theorem a010 : search 26 25000 false 4096 20971520 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a010
end Kol.Ppm
