import PpmNative

namespace Kol.Ppm
theorem a005 : search 26 25000 false 4096 10485760 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a005
end Kol.Ppm
